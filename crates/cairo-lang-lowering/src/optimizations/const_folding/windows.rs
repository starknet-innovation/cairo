//! A complete prefix of an immutable array succeeds iff a single multi-pop succeeds.
//! The old failure is reused only when *every* miss forwards to that same block
//! without arguments or intervening work. No array owner or cursor escapes.
use cairo_lang_defs::ids::ModuleItemId;
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::extern_function::ExternFunctionSemantic;
use cairo_lang_semantic::items::functions::{FunctionsSemantic, GenericFunctionId};
use cairo_lang_semantic::items::generics::GenericParam;
use cairo_lang_semantic::items::imp::{ConcreteImplLongId, ImplLongId, ImplSemantic};
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_semantic::{
    GenericArgumentId, MatchArmSelector, Mutability, TypeId, TypeLongId, corelib,
};
use cairo_lang_utils::Intern;
use num_traits::ToPrimitive;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::UseLocation;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::optimizations::OptimizationTarget;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    Block, BlockEnd, BlockId, Lowered, MatchExternInfo, MatchInfo, Statement, StatementCall,
    StatementStructDestructure, StatementUnbox, VarUsage, Variable, VariableId,
};

// Bound match work, aggregate width and instruction offsets independently
// of source size. Two words would replace only a single range check.
const MIN: usize = 3;
const MAX: usize = 16;
const MAX_WORDS: usize = 64;

struct Bulk<'db> {
    pop: FunctionId<'db>,
    forward: FunctionId<'db>,
    group: TypeId<'db>,
    snapshot_box: TypeId<'db>,
}

/// Resolve the standard fixed-size array witness. Decline unknown corelib
/// declarations instead of fabricating a function with an incompatible ABI.
fn bulk<'db>(
    db: &'db dyn Database,
    elem: TypeId<'db>,
    size: usize,
    source: TypeId<'db>,
    get: FunctionId<'db>,
) -> Option<Bulk<'db>> {
    let array = ModuleHelper::core(db).submodule("array");
    let item = |name| db.module_item_by_name(array.id, SmolStrId::from(db, name)).ok().flatten();
    let ModuleItemId::Impl(impl_def_id) = item("FixedSizedArrayInfoImpl")? else { return None };
    let ModuleItemId::ExternFunction(op) = item("array_snapshot_multi_pop_front")? else {
        return None;
    };
    if !matches!(
        db.impl_def_generic_params(impl_def_id).ok()?,
        [GenericParam::Type(_), GenericParam::Const(_)]
    ) || !matches!(
        db.extern_function_declaration_generic_params(op).ok()?,
        [GenericParam::Type(_), GenericParam::Impl(_)]
    ) {
        return None;
    }
    let count = ConstValue::Int(size.into(), corelib::get_usize_ty(db)).intern(db);
    let group = TypeLongId::FixedSizeArray { type_id: elem, size: count }.intern(db);
    let generic_args = vec![GenericArgumentId::Type(elem), GenericArgumentId::Constant(count)];
    let id = ConcreteImplLongId { impl_def_id, generic_args }.intern(db);
    let pop = GenericFunctionId::Extern(op).concretize(
        db,
        vec![
            GenericArgumentId::Type(group),
            GenericArgumentId::Impl(ImplLongId::Concrete(id).intern(db)),
        ],
    );
    let snapshot_box = TypeLongId::Snapshot(corelib::core_box_ty(db, group)).intern(db);
    let sig = db.concrete_function_signature(pop).ok()?;
    let [arg] = sig.params.as_slice() else { return None };
    let (get_op, get_args) = get.get_extern(db)?;
    let read = GenericFunctionId::Extern(get_op).concretize(db, get_args);
    if arg.ty != source
        || arg.mutability != Mutability::Reference
        || sig.panicable
        || sig.return_type != corelib::core_option_ty(db, snapshot_box)
        || sig.implicits != db.concrete_function_signature(read).ok()?.implicits
    {
        return None;
    }
    let forward = priv_const_folding_info(db)
        .box_forward_snapshot
        .concretize(db, vec![GenericArgumentId::Type(group)])
        .lowered(db);
    Some(Bulk { pop: pop.lowered(db), forward, group, snapshot_box })
}

struct Plan<'db> {
    start: BlockId,
    target: BlockId,
    bulk: Bulk<'db>,
    outputs: Vec<VariableId>,
    unboxes: Vec<usize>,
}

fn branch<'a, 'db>(b: &'a Block<'db>) -> Option<&'a MatchExternInfo<'db>> {
    let BlockEnd::Match { info: MatchInfo::Extern(info) } = &b.end else { return None };
    Some(info)
}

fn rejection(block: &Block<'_>) -> Option<BlockId> {
    let BlockEnd::Goto(target, args) = &block.end else { return None };
    (block.statements.is_empty() && args.is_empty()).then_some(*target)
}

fn plan<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    start: BlockId,
    facts: &mut Option<(Vec<usize>, UseSites)>,
) -> Option<Plan<'db>> {
    let pop = branch(&lowered.blocks[start])?;
    let [source] = pop.inputs.as_slice() else { return None };
    let [yes, no] = pop.arms.as_slice() else { return None };
    let &[rest, first] = yes.var_ids.as_slice() else { return None };
    let &[same] = no.var_ids.as_slice() else { return None };
    let lib = priv_const_folding_info(db);
    let (op, args) = pop.function.get_extern(db)?;
    let &[GenericArgumentId::Type(ty)] = args.as_slice() else { return None };
    if op != lib.array_snapshot_pop_front {
        return None;
    }
    let failure = rejection(&lowered.blocks[no.block_id])?;
    let mut target = yes.block_id;
    let (incoming, uses) = facts
        .get_or_insert_with(|| (compute_predecessor_counts(lowered), UseSites::analyze(lowered)));
    if uses.use_count(rest) != 0 || uses.use_count(same) != 0 || incoming[target.0] != 1 {
        return None;
    }
    let mut boxes = vec![first];
    let mut get = None;
    while boxes.len() < MAX {
        let site = &lowered.blocks[target];
        let [Statement::Const(k)] = site.statements.as_slice() else { break };
        let call = branch(site)?;
        let [array, index] = call.inputs.as_slice() else { return None };
        let [ok, err] = call.arms.as_slice() else { return None };
        let &[value] = ok.var_ids.as_slice() else { return None };
        let (kind, parameters) = call.function.get_extern(db)?;
        if kind != lib.array_get
            || parameters != args
            || array.var_id != source.var_id
            || k.boxed
            || index.var_id != k.output
            || lowered.variables[k.output].ty != lib.u32
            || k.value.to_int(db)?.to_usize()? != boxes.len()
            || uses.use_count(k.output) != 1
            || !err.var_ids.is_empty()
            || rejection(&lowered.blocks[err.block_id])? != failure
            || incoming[ok.block_id.0] != 1
        {
            return None;
        }
        get = Some(call.function);
        boxes.push(value);
        target = ok.block_id;
    }
    if boxes.len() < MIN || !(1..=MAX_WORDS / boxes.len()).contains(&db.type_size(ty)) {
        return None;
    }
    // Every box must be opened only on the complete success path. Bind
    // the original element snapshots directly, never an owning value.
    let mut outputs = Vec::with_capacity(boxes.len());
    let mut unboxes = Vec::with_capacity(boxes.len());
    let body = &lowered.blocks[target].statements;
    let elem = TypeLongId::Snapshot(ty).intern(db);
    for boxed in boxes {
        let mut locs = uses.use_locs(boxed);
        let (UseLocation::Statement((id, pos)), 1) = locs.next()? else { return None };
        if id != target || locs.next().is_some() {
            return None;
        }
        let Statement::Unbox(unbox) = &body[pos] else { return None };
        if unbox.input.var_id != boxed || lowered.variables[unbox.output].ty != elem {
            return None;
        }
        outputs.push(unbox.output);
        unboxes.push(pos);
    }
    unboxes.sort_unstable();
    if body[..=*unboxes.last()?]
        .iter()
        .any(|s| !matches!(s, Statement::Unbox(_) | Statement::Desnap(_)))
    {
        return None;
    }
    let bulk = bulk(db, ty, outputs.len(), lowered.variables[source.var_id].ty, get?)?;
    Some(Plan { start, target, bulk, outputs, unboxes })
}

fn apply<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>, p: Plan<'db>) {
    let BlockEnd::Match { info: MatchInfo::Extern(op) } = &mut lowered.blocks[p.start].end else {
        unreachable!()
    };
    let location = op.location;
    let mut alloc = |ty| lowered.variables.alloc(Variable::with_default_context(db, ty, location));
    let input = |var_id| VarUsage { var_id, location };
    let boxed = alloc(p.bulk.snapshot_box);
    let snapshot = TypeLongId::Snapshot(p.bulk.group).intern(db);
    let forwarded = alloc(corelib::core_box_ty(db, snapshot));
    let group = alloc(snapshot);
    op.function = p.bulk.pop;
    op.arms[0].block_id = p.target;
    op.arms[0].var_ids[1] = boxed;
    op.arms[0].arm_selector =
        MatchArmSelector::VariantId(corelib::option_some_variant(db, p.bulk.snapshot_box));
    op.arms[1].arm_selector =
        MatchArmSelector::VariantId(corelib::option_none_variant(db, p.bulk.snapshot_box));
    let body = &mut lowered.blocks[p.target].statements;
    let mut erase = p.unboxes.into_iter().peekable();
    let mut i = 0;
    body.retain(|_| {
        let keep = erase.next_if_eq(&i).is_none();
        i += 1;
        keep
    });
    body.splice(
        ..0,
        [
            Statement::Call(StatementCall {
                function: p.bulk.forward,
                inputs: vec![input(boxed)],
                outputs: vec![forwarded],
                with_coupon: false,
                is_specialization_base_call: false,
                location,
            }),
            Statement::Unbox(StatementUnbox { input: input(forwarded), output: group }),
            Statement::StructDestructure(StatementStructDestructure {
                input: input(group),
                outputs: p.outputs,
            }),
        ],
    );
}

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let target = OptimizationTarget::get(db);
    if !target.multi_pop || !target.box_snapshot || lowered.blocks.len() < MIN + 2 {
        return;
    }
    let mut facts = None;
    let mut edits = Vec::new();
    for (id, _) in lowered.blocks.iter() {
        if let Some(p) = plan(db, lowered, id, &mut facts) {
            edits.push(p)
        }
    }
    if edits.is_empty() {
        return;
    }
    for p in edits {
        apply(db, lowered, p)
    }
    reorganize_blocks(lowered);
}
