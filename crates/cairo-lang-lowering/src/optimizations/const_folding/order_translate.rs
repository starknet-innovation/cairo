//! Transport order proofs across checked integer translations. Only the
//! in-range result of an operation gets a definition. No wrapping result
//! or field operation is an equation over mathematical integers.
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;

use super::{Orders, Relation};
use crate::analysis::dominator::Dominators;
use crate::{BlockId, VariableId};

#[derive(Clone, Copy)]
pub(super) struct Exact {
    pub(super) arm: BlockId,
    pub(super) sub: bool,
    pub(super) lhs: VariableId,
    pub(super) rhs: VariableId,
}

pub(super) type Equations = UnorderedHashMap<VariableId, Exact>;

#[derive(Clone, Copy)]
pub(super) struct Pair(Exact, Exact);

impl Pair {
    pub(super) fn get(defs: &Equations, x: VariableId, y: VariableId) -> Option<Self> {
        let (a, b) = (*defs.get(&x)?, *defs.get(&y)?);
        (a.sub == b.sub).then_some(Self(a, b))
    }

    pub(super) fn dominates(self, dom: &Dominators, at: BlockId) -> bool {
        dom.dominates(self.0.arm, at) && dom.dominates(self.1.arm, at)
    }

    /// (a + b) R (a + d) implies b R d. On a common minuend,
    /// (a - b) R (a - d) instead implies d R b.
    pub(super) fn cancel(self) -> Option<(VariableId, VariableId)> {
        let Self(a, b) = self;
        if a.rhs == b.rhs {
            Some((a.lhs, b.lhs))
        } else if a.lhs == b.lhs {
            Some(if a.sub { (b.rhs, a.rhs) } else { (a.rhs, b.rhs) })
        } else if !a.sub && a.lhs == b.rhs {
            Some((a.rhs, b.lhs))
        } else if !a.sub && a.rhs == b.lhs {
            Some((a.lhs, b.rhs))
        } else {
            None
        }
    }

    /// Product order is sufficient in the forward direction only. Try
    /// both assignments for addition. Do not expand the expression DAG.
    pub(super) fn prove(
        self,
        facts: &mut Orders,
        dom: &Dominators,
        at: BlockId,
    ) -> Option<Relation> {
        if let Some((x, y)) = self.cancel() {
            return facts.prove(dom, at, x, y);
        }
        let Self(a, b) = self;
        let mut combine = |c, d| {
            let left = facts.prove(dom, at, a.lhs, c)?;
            let right = if a.sub {
                facts.prove(dom, at, d, a.rhs)?
            } else {
                facts.prove(dom, at, a.rhs, d)?
            };
            Some(if left == Relation::Strict || right == Relation::Strict {
                Relation::Strict
            } else {
                Relation::Weak
            })
        };
        let first = combine(b.lhs, b.rhs);
        if a.sub || first == Some(Relation::Strict) {
            return first;
        }
        combine(b.rhs, b.lhs).or(first)
    }

    pub(super) fn reverse(self) -> Self {
        Self(self.1, self.0)
    }
}
