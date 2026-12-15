//! A fixed projection on an immutable array succeeds iff a prefix through
//! its largest index exists. Bind the requested fields by index, independently
//! of read order, and discard the gaps as unused immutable snapshots.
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
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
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
    StatementStructDestructure, StatementUnbox, VarRemapping, VarUsage, Variable, VariableId,
};

// Bound match work, aggregate width and instruction offsets independently
// of source size. Require three distinct reads unless also forwarding a tail.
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
pub(super) fn typed_pop<'db>(
    db: &'db dyn Database,
    elem: TypeId<'db>,
    size: usize,
    source: TypeId<'db>,
) -> Option<(FunctionId<'db>, TypeId<'db>, TypeId<'db>)> {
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
    if arg.ty != source
        || arg.mutability != Mutability::Reference
        || sig.panicable
        || sig.return_type != corelib::core_option_ty(db, snapshot_box)
    {
        return None;
    }
    Some((pop.lowered(db), group, snapshot_box))
}

fn bulk<'db>(
    db: &'db dyn Database,
    elem: TypeId<'db>,
    size: usize,
    source: TypeId<'db>,
    get: FunctionId<'db>,
) -> Option<Bulk<'db>> {
    let (pop, group, snapshot_box) = typed_pop(db, elem, size, source)?;
    let sig = |op: FunctionId<'db>| {
        let (op, args) = op.get_extern(db)?;
        db.concrete_function_signature(GenericFunctionId::Extern(op).concretize(db, args)).ok()
    };
    if sig(pop)?.implicits != sig(get)?.implicits {
        return None;
    }
    let forward = priv_const_folding_info(db)
        .box_forward_snapshot
        .concretize(db, vec![GenericArgumentId::Type(group)])
        .lowered(db);
    Some(Bulk { pop, forward, group, snapshot_box })
}

struct Plan<'db> {
    start: BlockId,
    target: BlockId,
    bulk: Bulk<'db>,
    outputs: Vec<Option<VariableId>>,
    elem: TypeId<'db>,
    unboxes: Vec<usize>,
    tail: Option<Tail>,
}

fn branch<'a, 'db>(b: &'a Block<'db>) -> Option<&'a MatchExternInfo<'db>> {
    let BlockEnd::Match { info: MatchInfo::Extern(info) } = &b.end else { return None };
    Some(info)
}

fn rejection(block: &Block<'_>) -> Option<BlockId> {
    let BlockEnd::Goto(target, args) = &block.end else { return None };
    (block.statements.is_empty() && args.is_empty()).then_some(*target)
}

struct Read {
    index: usize,
    value: VariableId,
    array: VariableId,
    success: BlockId,
    failure: BlockId,
}

/// Index zero is normally canonicalized to a unit pop. Its remaining
/// cursor must be dead on both paths. For a get, the index must be a
/// private constant in the same block. Only the root may have other work.
fn read<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    site: BlockId,
    first: bool,
    facts: &mut Option<(Vec<usize>, UseSites)>,
) -> Option<Read> {
    let block = &lowered.blocks[site];
    let call = branch(block)?;
    let [yes, no] = call.arms.as_slice() else { return None };
    let (op, _) = call.function.get_extern(db)?;
    let lib = priv_const_folding_info(db);
    if op != lib.array_get && op != lib.array_snapshot_pop_front {
        return None;
    }
    let failure = rejection(&lowered.blocks[no.block_id])?;
    let (incoming, uses) = facts
        .get_or_insert_with(|| (compute_predecessor_counts(lowered), UseSites::analyze(lowered)));
    if incoming[yes.block_id.0] != 1 {
        return None;
    }
    let (index, array, value) = if op == lib.array_get {
        let [array, index] = call.inputs.as_slice() else { return None };
        let &[value] = yes.var_ids.as_slice() else { return None };
        // Reordering can put the initial index constant before the
        // span is unpacked. No other root operation is moved or erased.
        let k = block.statements.iter().rev().find_map(|stmt| match stmt {
            Statement::Const(k) if index.var_id == k.output => Some(k),
            _ => None,
        })?;
        if (!first && block.statements.len() != 1)
            || !no.var_ids.is_empty()
            || k.boxed
            || lowered.variables[k.output].ty != lib.u32
            || uses.use_count(k.output) != 1
        {
            return None;
        }
        (k.value.to_int(db)?.to_usize()?, array.var_id, value)
    } else {
        let [array] = call.inputs.as_slice() else { return None };
        let &[rest, value] = yes.var_ids.as_slice() else { return None };
        let &[same] = no.var_ids.as_slice() else { return None };
        if (!first && !block.statements.is_empty())
            || uses.use_count(rest) != 0
            || uses.use_count(same) != 0
        {
            return None;
        }
        (0, array.var_id, value)
    };
    (index < MAX).then_some(Read { index, array, value, success: yes.block_id, failure })
}

struct Tail {
    slice: BlockId,
    resume: BlockId,
    output: VariableId,
}

/// Match source.slice(size, source.len() - size) on the successful
/// projection path. Do not remove the original checked subtraction.
/// The length of an arbitrary snapshot need not fit in 32 bits, and
/// its overflow branch and hint behavior must stay intact. On success,
/// the difference and size sum to the original length, so the slice
/// cannot fail and is exactly the residual cursor of the multi-pop.
fn tail<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    target: BlockId,
    source: VariableId,
    size: usize,
    incoming: &[usize],
) -> Option<Tail> {
    let lib = priv_const_folding_info(db);
    let test = &lowered.blocks[target];
    let [Statement::Call(len), Statement::Const(k)] = test.statements.as_slice() else {
        return None;
    };
    let guard = branch(test)?;
    let [n, cut] = guard.inputs.as_slice() else { return None };
    let [ok, _] = guard.arms.as_slice() else { return None };
    let &[diff] = ok.var_ids.as_slice() else { return None };
    let [measured] = len.inputs.as_slice() else { return None };
    let (op, args) = len.function.get_extern(db)?;
    if op != lib.array_len
        || measured.var_id != source
        || len.outputs.as_slice() != [n.var_id]
        || lowered.variables[n.var_id].ty != lib.u32
        || len.with_coupon
        || len.is_specialization_base_call
        || k.boxed
        || k.output != cut.var_id
        || lowered.variables[k.output].ty != lib.u32
        || k.value.to_int(db)?.to_usize()? != size
        || !lib.usub_fns.contains(&guard.function.get_extern(db)?.0)
        || lowered.variables[diff].ty != lib.u32
        || incoming[ok.block_id.0] != 1
    {
        return None;
    }
    let block = &lowered.blocks[ok.block_id];
    let slice = branch(block)?;
    let [array, start, count] = slice.inputs.as_slice() else { return None };
    let [yes, no] = slice.arms.as_slice() else { return None };
    let &[output] = yes.var_ids.as_slice() else { return None };
    let (op, types) = slice.function.get_extern(db)?;
    if op != lib.array_slice
        || types != args
        || !block.statements.is_empty()
        || array.var_id != source
        || start.var_id != k.output
        || count.var_id != diff
        || lowered.variables[output].ty != lowered.variables[source].ty
        || !no.var_ids.is_empty()
        || incoming[yes.block_id.0] != 1
    {
        return None;
    }
    Some(Tail { slice: ok.block_id, resume: yes.block_id, output })
}

fn plan<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    start: BlockId,
    facts: &mut Option<(Vec<usize>, UseSites)>,
) -> Option<Plan<'db>> {
    let first = read(db, lowered, start, true, facts)?;
    let f = branch(&lowered.blocks[start])?.function;
    let (op, args) = f.get_extern(db)?;
    let &[GenericArgumentId::Type(ty)] = args.as_slice() else { return None };
    let get_id = priv_const_folding_info(db).array_get;
    let mut get = (op == get_id).then_some(f);
    let mut target = first.success;
    let mut boxes = vec![(first.index, first.value)];
    while boxes.len() < MAX {
        let Some(next) = read(db, lowered, target, false, facts) else { break };
        let f = branch(&lowered.blocks[target])?.function;
        let (op, parameters) = f.get_extern(db)?;
        if next.array != first.array
            || parameters != args
            || next.failure != first.failure
            || boxes.iter().any(|(i, _)| *i == next.index)
        {
            return None;
        }
        if op == get_id {
            get = Some(f);
        }
        boxes.push((next.index, next.value));
        target = next.success;
    }
    let size = boxes.iter().map(|(i, _)| *i).max()? + 1;
    if get.is_none() || !(1..=MAX_WORDS / size).contains(&db.type_size(ty)) {
        return None;
    }
    let (incoming, uses) = facts.as_ref()?;
    let tail = tail(db, lowered, target, first.array, size, incoming);
    if boxes.len() < MIN && tail.is_none() {
        return None;
    }
    let resume = tail.as_ref().map_or(target, |t| t.resume);
    // Every box must be opened only on the complete success path. Bind
    // the original element snapshots directly, never an owning value.
    let mut outputs = vec![None; size];
    let mut unboxes = Vec::with_capacity(boxes.len());
    let body = &lowered.blocks[resume].statements;
    let elem = TypeLongId::Snapshot(ty).intern(db);
    for (i, boxed) in boxes {
        let mut locs = uses.use_locs(boxed);
        let (UseLocation::Statement((id, pos)), 1) = locs.next()? else { return None };
        if id != resume || locs.next().is_some() {
            return None;
        }
        let Statement::Unbox(unbox) = &body[pos] else { return None };
        if unbox.input.var_id != boxed || lowered.variables[unbox.output].ty != elem {
            return None;
        }
        outputs[i] = Some(unbox.output);
        unboxes.push(pos);
    }
    unboxes.sort_unstable();
    if body[..=*unboxes.last()?]
        .iter()
        .any(|s| !matches!(s, Statement::Unbox(_) | Statement::Desnap(_)))
    {
        return None;
    }
    let bulk = bulk(db, ty, outputs.len(), lowered.variables[first.array].ty, get?)?;
    Some(Plan { start, target, bulk, outputs, elem, unboxes, tail })
}

fn apply<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>, p: Plan<'db>) {
    let start = &mut lowered.blocks[p.start];
    let BlockEnd::Match { info: MatchInfo::Extern(op) } = &mut start.end else { unreachable!() };
    let location = op.location;
    let array = lowered.variables[op.inputs[0].var_id].ty;
    let elem = p.elem;
    let mut alloc = |ty| lowered.variables.alloc(Variable::with_default_context(db, ty, location));
    let input = |var_id| VarUsage { var_id, location };
    let boxed = alloc(p.bulk.snapshot_box);
    let snapshot = TypeLongId::Snapshot(p.bulk.group).intern(db);
    let forwarded = alloc(corelib::core_box_ty(db, snapshot));
    let group = alloc(snapshot);
    let outputs = p.outputs.into_iter().map(|field| field.unwrap_or_else(|| alloc(elem))).collect();
    if op.inputs.len() == 2 {
        let index = op.inputs[1].var_id;
        start.statements.retain(|stmt| !matches!(stmt, Statement::Const(k) if k.output == index));
        op.inputs.truncate(1);
        op.arms[0].var_ids.insert(0, alloc(array));
        op.arms[1].var_ids.push(alloc(array));
    }
    op.function = p.bulk.pop;
    op.arms[0].block_id = p.target;
    op.arms[0].var_ids[1] = boxed;
    op.arms[0].arm_selector =
        MatchArmSelector::VariantId(corelib::option_some_variant(db, p.bulk.snapshot_box));
    op.arms[1].arm_selector =
        MatchArmSelector::VariantId(corelib::option_none_variant(db, p.bulk.snapshot_box));
    let resume = if let Some(tail) = p.tail {
        let rest = input(op.arms[0].var_ids[0]);
        lowered.blocks[tail.slice].end = BlockEnd::Goto(
            tail.resume,
            VarRemapping { remapping: FromIterator::from_iter([(tail.output, rest)]) },
        );
        tail.resume
    } else {
        p.target
    };
    let body = &mut lowered.blocks[resume].statements;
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
                outputs,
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
    // Every suffix can be a candidate. Overlapping projections have
    // the same success block, since interior blocks contain no unboxes.
    // Keep the longest candidate per block regardless of traversal order.
    let mut edits = OrderedHashMap::<BlockId, Plan<'db>>::default();
    for (id, _) in lowered.blocks.iter() {
        if let Some(p) = plan(db, lowered, id, &mut facts)
            && edits.get(&p.target).is_none_or(|old| old.unboxes.len() < p.unboxes.len())
        {
            edits.insert(p.target, p);
        }
    }
    if edits.is_empty() {
        return;
    }
    for (_, p) in edits {
        apply(db, lowered, p)
    }
    reorganize_blocks(lowered);
}
