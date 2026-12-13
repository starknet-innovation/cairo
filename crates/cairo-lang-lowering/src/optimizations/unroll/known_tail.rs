//! Avoid spilling the whole loop state for a second match on an already
//! selected variant. The other incoming edge still tests its own value.
//!
//!   match e { A(x) => goto J(...,e), B => ... goto J(...,f) }
//!   J(state,t): pack; match t { A(y) => tail(state,y), B => done }
//!
//! On the first edge, replay pack and a small, closed copy of tail with
//! the incoming state and x. Keep every implicit argument and effect.
use salsa::Database;

use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::ConcreteFunctionWithBodyId;
use crate::optimizations::var_renamer::VarRenamer;
use crate::utils::RebuilderEx;
use crate::{BlockEnd, BlockId, Lowered, MatchArm, MatchInfo, Statement, VariableId};

struct Plan {
    edge: BlockId,
    join: BlockId,
    entry: BlockId,
    names: VarRenamer,
    locals: Vec<VariableId>,
}

fn plan<'db>(
    lowered: &Lowered<'db>,
    db: &'db dyn Database,
    base: ConcreteFunctionWithBodyId<'db>,
    tag: VariableId,
    arm: &MatchArm<'db>,
) -> Option<Plan> {
    let edge = arm.block_id;
    let &[arg] = arm.var_ids.as_slice() else { return None };
    let BlockEnd::Goto(join, args) = &lowered.blocks[edge].end else { return None };
    let shared = &lowered.blocks[*join];
    let BlockEnd::Match { info: MatchInfo::Enum(test) } = &shared.end else { return None };
    if args.len() < 4
        || args.get(&test.input.var_id)?.var_id != tag
        || shared.statements.len() > 4
        || !shared.statements.iter().all(|s| matches!(s, Statement::StructConstruct(_)))
        || lowered.variables[tag].info.copyable.is_err()
        || lowered.variables[tag].info.droppable.is_err()
        || args.iter().any(|(&dst, src)| {
            args.contains_key(&src.var_id)
                || lowered.variables[dst].ty != lowered.variables[src.var_id].ty
        })
    {
        return None;
    }
    let selected = test.arms.iter().find(|a| a.arm_selector == arm.arm_selector)?;
    let &[payload] = selected.var_ids.as_slice() else { return None };
    let entry = selected.block_id;
    let incoming = compute_predecessor_counts(lowered);
    if incoming[edge.0] != 1
        || incoming[join.0] != 2
        || incoming[entry.0] != 1
        || lowered.variables[payload].ty != lowered.variables[arg].ty
    {
        return None;
    }
    let mut blocks = vec![entry];
    // A single checked operation is common before the recursive call.
    // The copy must not have jumps to live joins or shared successors.
    match &lowered.blocks[entry].end {
        BlockEnd::Return(..) => {}
        BlockEnd::Match { info: MatchInfo::Extern(test) } if test.arms.len() == 2 => {
            for arm in &test.arms {
                if incoming[arm.block_id.0] != 1
                    || !matches!(lowered.blocks[arm.block_id].end, BlockEnd::Return(..))
                {
                    return None;
                }
                blocks.push(arm.block_id);
            }
        }
        _ => return None,
    }
    let direct_tail = |&id: &BlockId| {
        let body = &lowered.blocks[id];
        let Some(Statement::Call(call)) = body.statements.last() else { return false };
        let BlockEnd::Return(values, _) = &body.end else { return false };
        call.function.body(db).ok().flatten() == Some(base)
            && values.iter().map(|v| v.var_id).eq(call.outputs.iter().copied())
            && call
                .inputs
                .iter()
                .try_fold(10usize, |budget, arg| {
                    budget.checked_sub(db.type_size(lowered.variables[arg.var_id].ty))
                })
                .is_some()
    };
    if !blocks.iter().any(direct_tail)
        || blocks.iter().map(|&id| lowered.blocks[id].statements.len()).sum::<usize>() > 8
    {
        return None;
    }
    let uses = UseSites::analyze(lowered);
    if uses.use_count(arg) != 0 || uses.use_count(test.input.var_id) != 1 {
        return None;
    }
    let mut names = VarRenamer::default();
    names.renamed_vars.extend(args.iter().map(|(&dst, src)| (dst, src.var_id)));
    names.renamed_vars.insert(payload, arg);
    let mut locals = Vec::new();
    for b in std::iter::once(shared).chain(blocks.into_iter().map(|id| &lowered.blocks[id])) {
        for s in &b.statements {
            if matches!(s, Statement::Call(call) if call.with_coupon || call.is_specialization_base_call)
            {
                return None;
            }
            locals.extend_from_slice(s.outputs());
        }
        if let BlockEnd::Match { info: MatchInfo::Extern(test) } = &b.end {
            for arm in &test.arms {
                locals.extend_from_slice(&arm.var_ids);
            }
        }
    }
    Some(Plan { edge, join: *join, entry, names, locals })
}

pub(super) fn split<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    base: ConcreteFunctionWithBodyId<'db>,
) -> bool {
    let Some(Plan { edge, join, entry, mut names, locals }) =
        lowered.blocks.iter().find_map(|(_, block)| {
            let BlockEnd::Match { info: MatchInfo::Enum(test) } = &block.end else { return None };
            test.arms.iter().find_map(|arm| plan(lowered, db, base, test.input.var_id, arm))
        })
    else {
        return false;
    };
    for id in locals {
        let new = lowered.variables.alloc(lowered.variables[id].clone());
        names.renamed_vars.insert(id, new);
    }
    let packing = lowered.blocks[join]
        .statements
        .iter()
        .map(|s| names.rebuild_statement(s))
        .collect::<Vec<_>>();
    let mut body = names.rebuild_block(&lowered.blocks[entry]);
    if let BlockEnd::Match { info } = &mut body.end {
        for arm in info.arms_mut() {
            let copy = names.rebuild_block(&lowered.blocks[arm.block_id]);
            arm.block_id = lowered.blocks.push(copy);
        }
    }
    let first = &mut lowered.blocks[edge];
    first.statements.extend(packing);
    first.statements.extend(body.statements);
    first.end = body.end;
    true
}
