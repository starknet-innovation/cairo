//! Reuse integer order certificates along a path of the lowered CFG.
//! An edge is a fact only in the subtree dominated by its unique arm.
//! Search the original graph before editing any branches.
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use cairo_lang_utils::unordered_hash_set::UnorderedHashSet;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{BlockEnd, BlockId, Lowered, MatchInfo, VariableId};

#[path = "order_coincident.rs"]
mod coincident;
#[path = "order_join.rs"]
mod join;
#[path = "order_tail.rs"]
mod tail;
#[path = "order_translate.rs"]
mod translate;
use translate::{Equations, Exact, Pair};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Relation {
    Weak,
    Strict,
}

#[derive(Default)]
struct Orders {
    // x -> (y, relation, arm) asserts x <= y or x < y on that arm.
    edges: UnorderedHashMap<VariableId, Vec<(VariableId, Relation, BlockId)>>,
    stack: Vec<(VariableId, Relation)>,
    seen: UnorderedHashSet<(VariableId, Relation)>,
    work: usize,
}

impl Orders {
    /// Find a weak or strict path. A strict edge anywhere makes the entire
    /// path strict. Hitting either work bound can only lose information.
    fn prove(
        &mut self,
        dom: &Dominators,
        at: BlockId,
        x: VariableId,
        y: VariableId,
    ) -> Option<Relation> {
        use Relation::*;
        if x == y {
            return Some(Weak);
        }
        let mut result = None;
        self.stack.clear();
        self.seen.clear();
        self.stack.push((x, Weak));
        let stop = (self.work + 64).min(4096);
        while let Some((v, path)) = self.stack.pop() {
            if !self.seen.insert((v, path)) {
                continue;
            }
            let Some(edges) = self.edges.get(&v) else { continue };
            for &(next, edge, arm) in edges.iter().rev() {
                if self.work >= stop {
                    return result;
                }
                self.work += 1;
                if !dom.dominates(arm, at) {
                    continue;
                }
                let joined = if path == Strict || edge == Strict { Strict } else { Weak };
                if next == y {
                    if joined == Strict {
                        return Some(Strict);
                    }
                    result = Some(Weak);
                } else {
                    self.stack.push((next, joined));
                }
            }
        }
        result
    }
}

/// Keep the two directions independent. A weak order established
/// along all incoming paths can meet its converse in a later block.
fn select(eq: bool, xy: Option<Relation>, yx: Option<Relation>) -> Option<usize> {
    if xy == Some(Relation::Strict) {
        return Some(usize::from(!eq));
    }
    if !eq || yx == Some(Relation::Strict) {
        return yx.map(|_| 0);
    }
    xy.and(yx).map(|_| 1)
}

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    use Relation::*;
    if db.optimizations().skip_const_folding() || lowered.blocks.len() < 3 {
        return;
    }
    let lib = priv_const_folding_info(db);
    let mut facts = Orders::default();
    let mut changes = vec![];
    let mut defs = Equations::default();
    let mut predecessors = None;
    let mut analysis = None;
    let mut joins = None;
    let mut has_joins = None;
    for (id, block) in lowered.blocks.iter() {
        if facts.work >= 4096 {
            break;
        }
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        let [a, b] = info.inputs.as_slice() else { continue };
        let Some((f, _)) = info.function.get_extern(db) else { continue };
        let eq = lib.eq_fns.contains(&f);
        let add = lib.uadd_fns.contains(&f);
        let sub = lib.usub_fns.contains(&f);
        let signed_add = lib.iadd_fns.contains(&f);
        let signed_sub = lib.isub_fns.contains(&f);
        let signed = signed_add || signed_sub;
        if info.arms.len() != (if signed { 3 } else { 2 })
            || !(eq || add || sub || signed || lib.diff_fns.contains(&f))
        {
            continue;
        }
        let (ok, err) = (&info.arms[0], &info.arms[1]);
        let (x, y) = (a.var_id, b.var_id);
        let ty = lowered.variables[x].ty;
        if [x, y].iter().any(|&v| {
            let var = &lowered.variables[v];
            var.ty != ty || var.info.copyable.is_err() || var.info.droppable.is_err()
        }) || info.arms.iter().any(|arm| {
            arm.var_ids.len() != usize::from(!eq)
                || ((add || sub || signed) && lowered.variables[arm.var_ids[0]].ty != ty)
        }) {
            continue;
        }
        let preds = predecessors.get_or_insert_with(|| compute_predecessor_counts(lowered));
        let unique = |arm: BlockId| arm.0 > id.0 && preds[arm.0] == 1;
        if (add || sub || signed) && unique(ok.block_id) {
            defs.insert(
                ok.var_ids[0],
                Exact { arm: ok.block_id, sub: sub || signed_sub, lhs: x, rhs: y },
            );
        }
        if signed {
            continue;
        }
        let mut cancelled = None;
        let pair = Pair::get(&defs, x, y);
        let merge = *has_joins.get_or_insert_with(|| preds.iter().any(|&n| n > 1));
        if !add
            && (pair.is_some()
                || x == y
                || facts.edges.contains_key(&x)
                || facts.edges.contains_key(&y)
                || (merge && !facts.edges.is_empty()))
        {
            let (dom, uses) = analysis
                .get_or_insert_with(|| (Dominators::analyze(lowered), UseSites::analyze(lowered)));
            let pair = pair.filter(|p| p.dominates(dom, id));
            cancelled = pair.and_then(Pair::cancel);
            let xy = facts.prove(dom, id, x, y);
            let yx = if xy == Some(Strict) { None } else { facts.prove(dom, id, y, x) };
            let (xy, yx) = if let Some(pair) = pair
                && select(eq, xy, yx).is_none()
            {
                let forward = pair.prove(&mut facts, dom, id).or(xy);
                let reverse = if select(eq, forward, yx).is_some() {
                    yx
                } else {
                    pair.reverse().prove(&mut facts, dom, id).or(yx)
                };
                (forward, reverse)
            } else {
                (xy, yx)
            };
            let selected = select(eq, xy, yx).or_else(|| {
                if !merge || facts.edges.is_empty() {
                    return None;
                }
                let joins = joins.get_or_insert_with(|| join::Joins::new(lowered, preds));
                let mut query = join::Query { lowered, orders: &mut facts, dom, joins };
                // If x <= y was too weak for a difference, a strict
                // joined proof may still discharge the negative arm.
                let forward = query.prove(id, x, y, 0).or(xy);
                if let Some(arm) = select(eq, forward, yx) {
                    return Some(arm);
                }
                let reverse = query.prove(id, y, x, 0).or(yx);
                select(eq, forward, reverse)
            });
            if let Some(i) = selected {
                let arm = &info.arms[i];
                // Never synthesize the value of a live difference, even
                // when its sign is already known.
                if unique(arm.block_id) && arm.var_ids.iter().all(|&v| uses.use_count(v) == 0) {
                    changes.push((id, arm.block_id));
                }
            }
        }
        let mut record = |from, to, rel, arm| {
            if unique(arm) {
                facts.edges.entry(from).or_default().push((to, rel, arm));
            }
        };
        if let Some((a, b)) = cancelled {
            if eq {
                record(a, b, Weak, err.block_id);
                record(b, a, Weak, err.block_id);
            } else {
                record(b, a, Weak, ok.block_id);
                record(a, b, Strict, err.block_id);
            }
        }
        if eq {
            record(x, y, Weak, err.block_id);
            record(y, x, Weak, err.block_id);
        } else if add {
            // Unsigned wrapped sum is strictly smaller than both inputs.
            for v in [x, y] {
                record(v, ok.var_ids[0], Weak, ok.block_id);
                record(err.var_ids[0], v, Strict, err.block_id);
            }
        } else {
            record(y, x, Weak, ok.block_id);
            record(x, y, Strict, err.block_id);
            if sub {
                // Signed diff has an unsigned result. Only relate the
                // output to the inputs for unsigned subtraction.
                record(ok.var_ids[0], x, Weak, ok.block_id);
                record(x, err.var_ids[0], Strict, err.block_id);
            }
        }
    }
    if !changes.is_empty() {
        let mut proposed = lowered.clone();
        for (block, target) in changes {
            proposed.blocks[block].end = BlockEnd::Goto(target, Default::default());
        }
        reorganize_blocks(&mut proposed);
        tail::close(db, &mut proposed);
        if validate(&proposed).is_ok() {
            *lowered = proposed;
        }
    }
    coincident::fold(db, lowered, lib);
}

#[cfg(test)]
#[path = "order_test.rs"]
mod test;
