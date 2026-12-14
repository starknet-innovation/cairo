//! Discharge a comparison separately on every edge into a join. Map
//! the operands in parallel. A strict conclusion needs a strict proof
//! on *every* path, even if the values coincide on only one of them.
use super::{Orders, Relation};
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::dominator::Dominators;
use crate::{BlockEnd, BlockId, Lowered, VariableId};

pub(super) struct Joins {
    defs: DefSites,
    incoming: Vec<Vec<BlockId>>,
    fuel: usize,
}

impl Joins {
    pub(super) fn new(lowered: &Lowered<'_>, preds: &[usize]) -> Self {
        let mut incoming = vec![vec![]; preds.len()];
        for (pred, block) in lowered.blocks.iter() {
            if let BlockEnd::Goto(target, _) = &block.end {
                incoming[target.0].push(pred);
            }
        }
        for (edges, &n) in incoming.iter_mut().zip(preds) {
            // Reject joins with missing or mixed incoming edge kinds.
            if !(2..=8).contains(&n) || edges.len() != n {
                edges.clear();
            }
        }
        Self { defs: DefSiteAnalysis::analyze(lowered), incoming, fuel: 256 }
    }
}

pub(super) struct Query<'a, 'db> {
    pub(super) lowered: &'a Lowered<'db>,
    pub(super) orders: &'a mut Orders,
    pub(super) dom: &'a Dominators,
    pub(super) joins: &'a mut Joins,
}

impl Query<'_, '_> {
    pub(super) fn arm(
        &mut self,
        at: BlockId,
        x: VariableId,
        y: VariableId,
        eq: bool,
    ) -> Option<usize> {
        let xy = self.prove(at, x, y, 0);
        if xy == Some(Relation::Strict) {
            return Some(usize::from(!eq));
        }
        let yx = self.prove(at, y, x, 0)?;
        if !eq || yx == Relation::Strict { Some(0) } else { xy.map(|_| 1) }
    }

    fn prove(
        &mut self,
        at: BlockId,
        x: VariableId,
        y: VariableId,
        depth: usize,
    ) -> Option<Relation> {
        if depth != 0
            && let Some(rel) = self.orders.prove(self.dom, at, x, y)
        {
            return Some(rel);
        }
        // The shallower definition must be available on each incoming edge.
        // Definitions of both operands might belong to this same join.
        if depth == 6 || self.joins.fuel == 0 {
            return None;
        }
        let dx = self.joins.defs[x.index()]?.block();
        let dy = self.joins.defs[y.index()]?.block();
        let join = if self.dom.dominates(dx, dy) {
            dy
        } else if self.dom.dominates(dy, dx) {
            dx
        } else {
            return None;
        };
        let n = self.joins.incoming[join.0].len();
        if n == 0 || !self.dom.dominates(join, at) {
            return None;
        }
        let mut result = Relation::Strict;
        for i in 0..n {
            self.joins.fuel = self.joins.fuel.checked_sub(1)?;
            let pred = self.joins.incoming[join.0][i];
            let BlockEnd::Goto(_, map) = &self.lowered.blocks[pred].end else { return None };
            let back = |v: VariableId, def| {
                let src = if def == join { map.get(&v)?.var_id } else { v };
                let site = self.joins.defs[src.index()]?.block();
                (self.lowered.variables[src].ty == self.lowered.variables[v].ty
                    && self.dom.dominates(site, pred))
                .then_some(src)
            };
            let (a, b) = (back(x, dx)?, back(y, dy)?);
            let edge = self.prove(pred, a, b, depth + 1).or_else(|| {
                // For min(min(a,b),c) the second arm might only establish
                // c <= min(a,b). Try the other operand as an intermediate,
                // but prove BOTH inequalities at the current predecessor.
                // Never import a fact established only on another arm.
                for j in 0..n {
                    if i == j {
                        continue;
                    }
                    let alt = self.joins.incoming[join.0][j];
                    let BlockEnd::Goto(_, other) = &self.lowered.blocks[alt].end else {
                        return None;
                    };
                    for v in [x, y] {
                        self.joins.fuel = self.joins.fuel.checked_sub(1)?;
                        let Some(mid) = other.get(&v).map(|src| src.var_id) else { continue };
                        if mid == a
                            || mid == b
                            || self.lowered.variables[mid].ty != self.lowered.variables[v].ty
                            || !self.dom.dominates(self.joins.defs[mid.index()]?.block(), pred)
                        {
                            continue;
                        }
                        let Some(left) = self.prove(pred, a, mid, depth + 1) else { continue };
                        let Some(right) = self.prove(pred, mid, b, depth + 1) else { continue };
                        return Some(if left == Relation::Strict || right == Relation::Strict {
                            Relation::Strict
                        } else {
                            Relation::Weak
                        });
                    }
                }
                None
            })?;
            if edge == Relation::Weak {
                result = Relation::Weak;
            }
        }
        Some(result)
    }
}
