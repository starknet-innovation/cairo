//! Validate a nested chain of primitive integer casts once. If the
//! destination intervals strictly decrease and all failures resume at
//! the same continuation, the final check implies each previous one.
//! Reconstruct surviving intermediate witnesses only by exact upcasts.
use cairo_lang_semantic::GenericArgumentId;
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use num_traits::Zero;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::ids::SemanticFunctionIdEx;
use crate::optimizations::OptimizationTarget;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, MatchExternInfo, MatchInfo, Statement, StatementCall, VarUsage,
    VariableId,
};

struct Facts {
    incoming: Vec<usize>,
    uses: UseSites,
    dom: Option<Dominators>,
}

struct Check<'a, 'db> {
    call: &'a MatchExternInfo<'db>,
    input: VarUsage<'db>,
    value: VariableId,
    resume: BlockId,
    failure: BlockId,
}

fn check<'a, 'db>(
    db: &'db dyn Database,
    lowered: &'a Lowered<'db>,
    site: BlockId,
) -> Option<Check<'a, 'db>> {
    let block = &lowered.blocks[site];
    let BlockEnd::Match { info: MatchInfo::Extern(call) } = &block.end else { return None };
    let [input] = call.inputs.as_slice() else { return None };
    let [yes, no] = call.arms.as_slice() else { return None };
    let &[value] = yes.var_ids.as_slice() else { return None };
    let miss = &lowered.blocks[no.block_id];
    let BlockEnd::Goto(failure, args) = &miss.end else { return None };
    if !miss.statements.is_empty() || !args.is_empty() {
        return None;
    }
    let lib = priv_const_folding_info(db);
    let (op, _) = call.function.get_extern(db)?;
    let split = op == lib.u128s_from_felt252;
    if (!split && lib.downcast_fns.get(&op) != Some(&false))
        || no.var_ids.len() != if split { 2 } else { 0 }
    {
        return None;
    }
    let from = lowered.variables[input.var_id].ty;
    let out = &lowered.variables[value];
    let to = out.ty;
    let narrow = lib.type_value_ranges.get(&to)?;
    if !lib.type_info.contains_key(&to)
        || narrow.max.bits() > 128
        || out.info.copyable.is_err()
        || out.info.droppable.is_err()
    {
        return None;
    }
    if from == lib.felt252 {
        // Signed felt conversions may accept p-x as -x. A generic
        // downcast from the field instead sees a nonnegative input.
        if !narrow.min.is_zero() || (split && to != lib.u128) {
            return None;
        }
    } else {
        let wide = lib.type_value_ranges.get(&from)?;
        if GenericFunctionId::Extern(op) != db.core_info().downcast_fn
            || !lib.type_info.contains_key(&from)
            || wide.max.bits() > 128
            || narrow.min < wide.min
            || narrow.max > wide.max
            || to == from
        {
            return None;
        }
    }
    Some(Check { call, input: *input, value, resume: yes.block_id, failure: *failure })
}

struct Plan<'db> {
    start: BlockId,
    length: usize,
    direct: MatchExternInfo<'db>,
    restore: Vec<Statement<'db>>,
}

fn plan<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    start: BlockId,
    facts: &mut Option<Facts>,
    target: OptimizationTarget,
) -> Option<Plan<'db>> {
    let mut last = check(db, lowered, start)?;
    let source = last.input;
    let mut prior = vec![];
    // Only strictly decreasing ranges of primitive integers can enter.
    // There are at most ten distinct intervals in any candidate.
    while lowered.blocks[last.resume].statements.is_empty() {
        let Some(next) = check(db, lowered, last.resume) else { break };
        if next.input.var_id != last.value || next.failure != last.failure {
            break;
        }
        let facts = facts.get_or_insert_with(|| Facts {
            incoming: compute_predecessor_counts(lowered),
            uses: UseSites::analyze(lowered),
            dom: None,
        });
        if facts.incoming[last.resume.0] != 1
            || last.call.arms[1].var_ids.iter().any(|v| facts.uses.use_count(*v) != 0)
        {
            return None;
        }
        prior.push((last.value, last.resume));
        last = next;
    }
    if prior.is_empty() {
        return None;
    }
    let facts = facts.as_mut()?;
    if facts.incoming[last.resume.0] != 1 {
        return None;
    }
    let ty = |v: VariableId| lowered.variables[v].ty;
    let args = |a, b| [ty(a), ty(b)].map(GenericArgumentId::Type).to_vec();
    let mut direct = last.call.clone();
    direct.inputs[0] = source;
    direct.function =
        db.core_info().downcast_fn.concretize(db, args(source.var_id, last.value)).lowered(db);
    let mut restore = vec![];
    for &(value, next) in &prior {
        if facts.uses.use_count(value) == 1 {
            continue;
        }
        // Each additional use must occur on the complete success path.
        // An earlier failure must not observe the reconstructed value.
        let dom = facts.dom.get_or_insert_with(|| Dominators::analyze(lowered));
        if !target.upcast
            || !facts
                .uses
                .use_locs(value)
                .all(|(loc, _)| loc.block() == next || dom.dominates(last.resume, loc.block()))
        {
            return None;
        }
        let location = direct.location;
        restore.push(Statement::Call(StatementCall {
            function: db.core_info().upcast_fn.concretize(db, args(last.value, value)).lowered(db),
            inputs: vec![VarUsage { var_id: last.value, location }],
            outputs: vec![value],
            with_coupon: false,
            is_specialization_base_call: false,
            location,
        }));
    }
    Some(Plan { start, length: prior.len() + 1, direct, restore })
}

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let target = OptimizationTarget::get(db);
    if !target.downcast || lowered.blocks.len() < 5 {
        return;
    }
    let mut facts = None;
    // Adjacent suffixes may match independently. Only the longest plan
    // for a common final check can change that success continuation.
    let mut edits = OrderedHashMap::<BlockId, Plan<'db>>::default();
    for (id, _) in lowered.blocks.iter() {
        if let Some(p) = plan(db, lowered, id, &mut facts, target) {
            let resume = p.direct.arms[0].block_id;
            if edits.get(&resume).is_none_or(|old| p.length > old.length) {
                edits.insert(resume, p);
            }
        }
    }
    if edits.is_empty() {
        return;
    }
    for (resume, p) in edits {
        lowered.blocks[p.start].end = BlockEnd::Match { info: MatchInfo::Extern(p.direct) };
        lowered.blocks[resume].statements.splice(0..0, p.restore);
    }
    reorganize_blocks(lowered);
}
