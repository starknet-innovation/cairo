//! Skip a region of total integer operations for a known enum variant.
//! All paths in the region must either reach the deferred test or take
//! the same closed exit. For example, on high-limb overflow the checked
//! low-limb operation and the carry can no longer change the outcome.
use cairo_lang_semantic::MatchArmSelector;
use cairo_lang_utils::unordered_hash_set::UnorderedHashSet;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::UseLocation;
use crate::analysis::use_sites::UseSites;
use crate::{Block, BlockEnd, BlockId, Lowered, MatchInfo, Statement, VariableId};

struct Edit {
    pass: BlockId,
    skip: BlockId,
    tag: VariableId,
    test: BlockId,
    success: BlockId,
    exit: BlockId,
}

/// Every value used at this terminal block is defined locally. Its effects
/// (including the exact panic payload) still execute once on either route.
fn closed_exit(block: &Block<'_>) -> bool {
    let BlockEnd::Return(values, _) = &block.end else { return false };
    let mut local = UnorderedHashSet::<VariableId>::default();
    for stmt in &block.statements {
        if !stmt.inputs().iter().all(|arg| local.contains(&arg.var_id)) {
            return false;
        }
        local.extend(stmt.outputs().iter().copied());
    }
    values.iter().all(|v| local.contains(&v.var_id))
}

/// Prove that choosing the bypassed variant already determines the exit.
/// Only follow forward edges, with a fixed budget on the explored region.
/// No user calls, gas operations, opaque intrinsics or effects are skipped.
fn region<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    incoming: &[Vec<BlockId>],
    join: BlockId,
    test: BlockId,
    exit: BlockId,
) -> Option<Vec<BlockId>> {
    let lib = priv_const_folding_info(db);
    let mut stack = vec![join];
    let mut blocks = Vec::new();
    let mut reaches_exit = false;
    let mut budget = 64usize;
    while let Some(id) = stack.pop() {
        if blocks.contains(&id) {
            continue;
        }
        let block = &lowered.blocks[id];
        budget = budget.checked_sub(block.statements.len() + 1)?;
        blocks.push(id);
        if id == test {
            continue;
        }
        for stmt in &block.statements {
            match stmt {
                Statement::Const(c) if !c.boxed => {}
                Statement::Call(c) if !c.with_coupon && !c.is_specialization_base_call => {
                    let (f, _) = c.function.get_extern(db)?;
                    if f != lib.bounded_int_add
                        && f != lib.bounded_int_sub
                        && !lib.upcast_fns.contains(&f)
                    {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        match &block.end {
            BlockEnd::Goto(dest, args) if dest.0 > id.0 => {
                if *dest == exit {
                    if !args.is_empty() {
                        return None;
                    }
                    reaches_exit = true;
                } else {
                    stack.push(*dest);
                }
            }
            BlockEnd::Match { info: MatchInfo::Extern(info) } => {
                let (f, _) = info.function.get_extern(db)?;
                if info.arms.len() != 2
                    || !(lib.uadd_fns.contains(&f)
                        || lib.usub_fns.contains(&f)
                        || f == lib.bounded_int_trim_min
                        || f == lib.bounded_int_trim_max)
                {
                    return None;
                }
                for arm in &info.arms {
                    if arm.block_id.0 <= id.0 || arm.block_id == exit {
                        return None;
                    }
                    stack.push(arm.block_id);
                }
            }
            _ => return None,
        }
    }
    (reaches_exit
        && blocks.contains(&test)
        && blocks.iter().all(|&id| id == join || incoming[id.0].iter().all(|p| blocks.contains(p))))
    .then_some(blocks)
}

fn plan<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    incoming: &[Vec<BlockId>],
    join: BlockId,
    pred: [BlockId; 2],
    uses: &UseSites,
) -> Option<(Edit, Vec<BlockId>)> {
    let producer = |id: BlockId| {
        let block = &lowered.blocks[id];
        let BlockEnd::Goto(_, args) = &block.end else { return None };
        let Statement::EnumConstruct(c) = block.statements.last()? else { return None };
        let (&tag, _) = args.iter().find(|(_, src)| src.var_id == c.output)?;
        (uses.use_count(c.output) == 1
            && lowered.variables[c.input.var_id].info.droppable.is_ok()
            && args.values().all(|v| lowered.variables[v.var_id].info.droppable.is_ok()))
        .then_some((tag, c.variant))
    };
    let (tag, a) = producer(pred[0])?;
    let (other, b) = producer(pred[1])?;
    if tag != other || a == b || uses.use_count(tag) != 1 {
        return None;
    }
    let (UseLocation::BlockEnd(test), _) = uses.use_locs(tag).next()? else { return None };
    let block = &lowered.blocks[test];
    let BlockEnd::Match { info: MatchInfo::Enum(info) } = &block.end else { return None };
    if test.0 <= join.0
        || !block.statements.is_empty()
        || info.arms.len() != 2
        || info.input.var_id != tag
        || info.arms.iter().any(|arm| {
            incoming[arm.block_id.0].as_slice() != [test]
                || arm.var_ids.iter().any(|&v| uses.use_count(v) != 0)
        })
    {
        return None;
    }
    let target = |variant| {
        info.arms
            .iter()
            .find(|arm| arm.arm_selector == MatchArmSelector::VariantId(variant))
            .map(|arm| arm.block_id)
    };
    let arms = [target(a)?, target(b)?];
    for i in 0..2 {
        let skipped = &lowered.blocks[arms[i]];
        let BlockEnd::Goto(exit, args) = &skipped.end else { continue };
        if !skipped.statements.is_empty()
            || !args.is_empty()
            || !closed_exit(&lowered.blocks[*exit])
        {
            continue;
        }
        let Some(mut blocks) = region(db, lowered, incoming, join, test, *exit) else { continue };
        blocks.extend(pred);
        blocks.extend(arms);
        blocks.push(*exit);
        return Some((
            Edit { pass: pred[1 - i], skip: pred[i], tag, test, success: arms[1 - i], exit: *exit },
            blocks,
        ));
    }
    None
}

pub(in crate::optimizations) fn fold<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    incoming: &[Vec<BlockId>],
    uses: &mut Option<UseSites>,
) -> bool {
    let mut edits = Vec::new();
    let mut used = UnorderedHashSet::<BlockId>::default();
    for (join, block) in lowered.blocks.iter() {
        let &[a, b] = incoming[join.0].as_slice() else { continue };
        if !matches!(block.end, BlockEnd::Match { info: MatchInfo::Extern(_) })
            || !matches!(lowered.blocks[a].statements.last(), Some(Statement::EnumConstruct(_)))
        {
            continue;
        }
        if let Some((edit, blocks)) = plan(
            db,
            lowered,
            incoming,
            join,
            [a, b],
            uses.get_or_insert_with(|| UseSites::analyze(lowered)),
        ) && blocks.iter().all(|id| !used.contains(id))
        {
            used.extend(blocks);
            edits.push(edit);
        }
    }
    if edits.is_empty() {
        return false;
    }
    for e in edits {
        let pass = &mut lowered.blocks[e.pass];
        pass.statements.pop();
        let BlockEnd::Goto(_, args) = &mut pass.end else { unreachable!() };
        args.shift_remove(&e.tag);
        let skip = &mut lowered.blocks[e.skip];
        skip.statements.pop();
        skip.end = BlockEnd::Goto(e.exit, Default::default());
        lowered.blocks[e.test].end = BlockEnd::Goto(e.success, Default::default());
    }
    true
}
