//! Remove residual checks after constant folding has forwarded a local array
//! element. Exact lengths travel only along single-definition SSA values.
//! A pop may disappear only if the residual array also becomes unused.
mod frames;
mod splits;

use num_traits::ToPrimitive;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::optimizations::OptimizationTarget;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{BlockEnd, Lowered, MatchInfo, Statement};

#[derive(Clone, Copy)]
enum Fact {
    Unknown,
    Length(u32),
    Index(u32),
}

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) -> bool {
    if lowered.blocks.len() < 3 || !OptimizationTarget::get(db).cursor_pop {
        return false;
    }
    let lib = priv_const_folding_info(db);
    let pop = |op| {
        op == lib.array_snapshot_pop_front
            || op == lib.array_snapshot_pop_back
            || op == lib.array_pop_front
    };
    let mut reads = false;
    let mut slices = false;
    for (_, block) in lowered.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        let Some((op, _)) = info.function.get_extern(db) else { continue };
        if op == lib.array_slice {
            slices = true;
            break;
        }
        reads |= op == lib.array_get || pop(op);
    }
    if !reads && !slices {
        return false;
    }
    let changed = slices && splits::fold(db, lowered);
    if changed {
        frames::fold(db, lowered);
    }
    let mut facts = vec![Fact::Unknown; lowered.variables.len()];
    let mut preds = None;
    let mut candidates = Vec::new();
    for (id, block) in lowered.blocks.iter() {
        for stmt in &block.statements {
            match stmt {
                Statement::Const(c) if !c.boxed && lowered.variables[c.output].ty == lib.u32 => {
                    if let Some(i) = c.value.to_int(db).and_then(ToPrimitive::to_u32) {
                        facts[c.output.index()] = Fact::Index(i);
                    }
                }
                Statement::Snapshot(s) => {
                    if let Fact::Length(n) = facts[s.input.var_id.index()] {
                        for out in s.outputs {
                            facts[out.index()] = Fact::Length(n);
                        }
                    }
                }
                Statement::Call(call) if !call.with_coupon && !call.is_specialization_base_call => {
                    let &[out] = call.outputs.as_slice() else { continue };
                    let length = match call.inputs.as_slice() {
                        [] if call
                            .function
                            .get_extern(db)
                            .is_some_and(|(op, _)| op == lib.array_new) =>
                        {
                            0
                        }
                        [a, _] => {
                            let Fact::Length(n) = facts[a.var_id.index()] else { continue };
                            if !call
                                .function
                                .get_extern(db)
                                .is_some_and(|(op, _)| op == lib.array_append)
                            {
                                continue;
                            }
                            let Some(next) = n.checked_add(1) else { continue };
                            next
                        }
                        _ => continue,
                    };
                    facts[out.index()] = Fact::Length(length);
                }
                _ => {}
            }
        }
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        let [hit, miss] = info.arms.as_slice() else { continue };
        let [input, rest @ ..] = info.inputs.as_slice() else { continue };
        let Some((op, _)) = info.function.get_extern(db) else { continue };
        let length = facts[input.var_id.index()];
        let (arm, residual) = match rest {
            [from, size]
                if op == lib.array_slice && hit.var_ids.len() == 1 && miss.var_ids.is_empty() =>
            {
                let Fact::Index(start) = facts[from.var_id.index()] else { continue };
                let Fact::Index(count) = facts[size.var_id.index()] else { continue };
                let Some(end) = start.checked_add(count) else { continue };
                if end == 0 || matches!(length, Fact::Length(n) if end <= n) {
                    (hit, Some(count))
                } else if matches!(length, Fact::Length(_)) {
                    (miss, None)
                } else {
                    continue;
                }
            }
            [at] if op == lib.array_get && hit.var_ids.len() == 1 && miss.var_ids.is_empty() => {
                let Fact::Length(n) = length else { continue };
                let Fact::Index(i) = facts[at.var_id.index()] else { continue };
                (if i < n { hit } else { miss }, None)
            }
            [] if pop(op) && hit.var_ids.len() == 2 && miss.var_ids.len() == 1 => {
                let Fact::Length(n) = length else { continue };
                (if n > 0 { hit } else { miss }, Some(n.saturating_sub(1)))
            }
            _ => continue,
        };
        let incoming = preds.get_or_insert_with(|| compute_predecessor_counts(lowered));
        if incoming[arm.block_id.0] != 1 || lowered.variables[input.var_id].info.droppable.is_err()
        {
            continue;
        }
        if let Some(n) = residual {
            facts[arm.var_ids[0].index()] = Fact::Length(n);
        }
        candidates.push((id, input.var_id, arm));
    }
    if candidates.is_empty() {
        return changed;
    }
    // A removed read can be the last remaining use of an earlier pop.
    // Count all other references, including joins and returned slices.
    let uses = UseSites::analyze(lowered);
    let mut erased = vec![0usize; lowered.variables.len()];
    let mut edits = Vec::new();
    for (id, input, arm) in candidates.into_iter().rev() {
        if arm.var_ids.iter().all(|&v| {
            lowered.variables[v].info.droppable.is_ok() && uses.use_count(v) == erased[v.index()]
        }) {
            erased[input.index()] += 1;
            edits.push((id, arm.block_id));
        }
    }
    if edits.is_empty() {
        return changed;
    }
    for (id, target) in edits {
        lowered.blocks[id].end = BlockEnd::Goto(target, Default::default());
    }
    reorganize_blocks(lowered);
    true
}
