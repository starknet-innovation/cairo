//! Replace s.slice(1, s.len() - 1) by the rest of an immutable front pop.
//! Starting at zero instead means removing the last element. The original
//! trim tests only for zero, so neither case assumes a u32 upper bound on
//! arbitrary snapshots. Retain the exact subtraction failure continuation.
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeId, TypeLongId, corelib};
use cairo_lang_utils::Intern;
use num_traits::ToPrimitive;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::DefLocation;
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::optimizations::OptimizationTarget;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    Block, BlockEnd, BlockId, Lowered, MatchArm, MatchExternInfo, MatchInfo, Statement,
    VarRemapping, VarUsage, Variable, VariableId,
};

fn branch<'a, 'db>(block: &'a Block<'db>) -> Option<&'a MatchExternInfo<'db>> {
    let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { return None };
    Some(info)
}

struct Facts {
    incoming: Vec<usize>,
    prior: Vec<Option<BlockId>>,
    uses: UseSites,
    definitions: DefSites,
}

impl Facts {
    fn new(lowered: &Lowered<'_>) -> Self {
        let incoming = compute_predecessor_counts(lowered);
        let mut prior = vec![None; incoming.len()];
        for (id, block) in lowered.blocks.iter() {
            if let Some(op) = branch(block)
                && let Some(hit) = op.arms.first()
                && incoming[hit.block_id.0] == 1
            {
                prior[hit.block_id.0] = Some(id);
            }
        }
        Self {
            incoming,
            prior,
            uses: UseSites::analyze(lowered),
            definitions: DefSiteAnalysis::analyze(lowered),
        }
    }

    fn remainder<'db>(
        &self,
        lowered: &Lowered<'db>,
        id: BlockId,
        cursor: VariableId,
        op: FunctionId<'db>,
    ) -> Option<VariableId> {
        let call = branch(&lowered.blocks[self.prior[id.0]?])?;
        let [array] = call.inputs.as_slice() else { return None };
        let &[rest, _] = call.arms.first()?.var_ids.as_slice() else { return None };
        (call.function == op && array.var_id == cursor).then_some(rest)
    }
}

struct Cut<'db> {
    entry: BlockId,
    hit: BlockId,
    miss: BlockId,
    snapshot: VarUsage<'db>,
    element: TypeId<'db>,
    result: VariableId,
    pop: FunctionId<'db>,
    prior: Option<VariableId>,
    shared: Vec<Statement<'db>>,
}

fn plan<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    entry: BlockId,
    facts: &mut Option<Facts>,
    target: OptimizationTarget,
) -> Option<Cut<'db>> {
    let root = &lowered.blocks[entry];
    let guard = branch(root)?;
    let [len] = guard.inputs.as_slice() else { return None };
    let [empty, nonempty] = guard.arms.as_slice() else { return None };
    let &[positive] = nonempty.var_ids.as_slice() else { return None };
    let Statement::Call(measure) = root.statements.last()? else { return None };
    let [snapshot] = measure.inputs.as_slice() else { return None };
    let lib = priv_const_folding_info(db);
    let (length, args) = measure.function.get_extern(db)?;
    let &[GenericArgumentId::Type(element)] = args.as_slice() else { return None };
    if length != lib.array_len
        || measure.outputs.as_slice() != [len.var_id]
        || measure.with_coupon
        || measure.is_specialization_base_call
        || !empty.var_ids.is_empty()
        || lowered.variables[len.var_id].ty != lib.u32
        || guard.function.get_extern(db)?.0 != lib.bounded_int_trim_min
        || !(1..=64).contains(&db.type_size(element))
    {
        return None;
    }

    // The whole nonempty block is a bounded decrement, an upcast and
    // the original slice. The slice cannot fail on this edge.
    let body = &lowered.blocks[nonempty.block_id];
    if body.statements.len() > 4 {
        return None;
    }
    let mut ops = body.statements.iter().filter(|stmt| !matches!(stmt, Statement::Const(_)));
    let (Some(Statement::Call(sub)), Some(Statement::Call(convert)), None) =
        (ops.next(), ops.next(), ops.next())
    else {
        return None;
    };
    let slice = branch(body)?;
    let [array, start, count] = slice.inputs.as_slice() else { return None };
    let [success, failure] = slice.arms.as_slice() else { return None };
    let &[result] = success.var_ids.as_slice() else { return None };
    let [x, y] = sub.inputs.as_slice() else { return None };
    let &[difference] = sub.outputs.as_slice() else { return None };
    let [input] = convert.inputs.as_slice() else { return None };
    let (op, types) = slice.function.get_extern(db)?;
    if op != lib.array_slice
        || types != args
        || !failure.var_ids.is_empty()
        || array.var_id != snapshot.var_id
        || lowered.variables[result].ty != lowered.variables[array.var_id].ty
        || x.var_id != positive
        || sub.function.get_extern(db)?.0 != lib.bounded_int_sub
        || sub.with_coupon
        || sub.is_specialization_base_call
        || convert.with_coupon
        || convert.is_specialization_base_call
        || db.core_info().upcast_fn != GenericFunctionId::Extern(convert.function.get_extern(db)?.0)
        || input.var_id != difference
        || convert.outputs.as_slice() != [count.var_id]
        || lowered.variables[count.var_id].ty != lib.u32
    {
        return None;
    }
    let facts = facts.get_or_insert_with(|| Facts::new(lowered));
    let constant = |v: VariableId| {
        let DefLocation::Statement((block, i)) = facts.definitions[v.index()]? else { return None };
        let Statement::Const(k) = &lowered.blocks[block].statements[i] else { return None };
        if k.boxed {
            return None;
        }
        k.value.to_int(db)?.to_u32()
    };
    if constant(y.var_id)? != 1 {
        return None;
    }
    let operation = match constant(start.var_id)? {
        0 if target.cursor_pop_back => lib.array_snapshot_pop_back,
        1 if target.cursor_pop => lib.array_snapshot_pop_front,
        _ => return None,
    };
    if facts.incoming[nonempty.block_id.0] != 1
        || facts.incoming[success.block_id.0] != 1
        || [len.var_id, positive, difference, count.var_id]
            .into_iter()
            .any(|id| facts.uses.use_count(id) != 1)
    {
        return None;
    }
    // Adjacent slices can share the literal one. Carry its definition
    // onto the sole surviving success edge if it has other users.
    let mut shared = vec![];
    for stmt in &body.statements {
        if let Statement::Const(k) = stmt {
            if k.output != y.var_id && k.output != start.var_id {
                return None;
            }
            if facts.uses.use_count(k.output) > 1 {
                shared.push(stmt.clone());
            }
        }
    }
    let pop = GenericFunctionId::Extern(operation).concretize(db, args).lowered(db);
    let prior = facts.remainder(lowered, entry, snapshot.var_id, pop);
    Some(Cut {
        entry,
        hit: success.block_id,
        miss: empty.block_id,
        snapshot: *snapshot,
        element,
        result,
        pop,
        prior,
        shared,
    })
}

fn apply<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>, cut: Cut<'db>) {
    lowered.blocks[cut.hit].statements.splice(0..0, cut.shared);
    let root = &mut lowered.blocks[cut.entry];
    let BlockEnd::Match { info: MatchInfo::Extern(test) } = &mut root.end else { unreachable!() };
    let location = test.location;
    root.statements.pop();
    if let Some(rest) = cut.prior {
        let value = VarUsage { var_id: rest, location };
        root.end = BlockEnd::Goto(
            cut.hit,
            VarRemapping { remapping: FromIterator::from_iter([(cut.result, value)]) },
        );
        return;
    }
    let boxed = corelib::core_box_ty(db, TypeLongId::Snapshot(cut.element).intern(db));
    let unused = lowered.variables.alloc(Variable::with_default_context(db, boxed, location));
    let failed = lowered.variables.alloc(lowered.variables[cut.snapshot.var_id].clone());
    test.function = cut.pop;
    test.inputs[0] = cut.snapshot;
    test.arms = vec![
        MatchArm {
            arm_selector: MatchArmSelector::VariantId(corelib::option_some_variant(db, boxed)),
            block_id: cut.hit,
            var_ids: vec![cut.result, unused],
        },
        MatchArm {
            arm_selector: MatchArmSelector::VariantId(corelib::option_none_variant(db, boxed)),
            block_id: cut.miss,
            var_ids: vec![failed],
        },
    ];
}

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let target = OptimizationTarget::get(db);
    if (!target.cursor_pop && !target.cursor_pop_back) || lowered.blocks.len() < 4 {
        return;
    }
    let mut facts = None;
    let edits: Vec<_> = lowered
        .blocks
        .iter()
        .filter_map(|(id, _)| plan(db, lowered, id, &mut facts, target))
        .collect();
    if edits.is_empty() {
        return;
    }
    for cut in edits {
        apply(db, lowered, cut)
    }
    reorganize_blocks(lowered);
}
