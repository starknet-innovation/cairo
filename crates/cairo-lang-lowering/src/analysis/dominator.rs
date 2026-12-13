//! Dominance queries for the acyclic lowered CFG.
//!
//! The dominators of a reachable block form a root-to-block path in a
//! tree. Intersecting such paths amounts to finding their lowest common
//! ancestor. Build the tree in the forward runner's actual visitation
//! order, which need not agree with arena indices.
use std::fmt;
use std::sync::OnceLock;

use cairo_lang_utils::ordered_hash_set::OrderedHashSet;
use itertools::Itertools;

use crate::analysis::core::{DataflowAnalyzer, Direction, StatementLocation};
use crate::analysis::forward::ForwardDataflowAnalysis;
use crate::{Block, BlockEnd, BlockId, Lowered};

/// A half-open interval covers exactly one dominator subtree. Zero is
/// reserved for unvisited blocks, which have no dominators.
#[derive(Clone, Copy, Default)]
struct Interval {
    start: usize,
    end: usize,
}

/// O(1) dominance queries with linear space. Only materialize explicit
/// sets on demand for clients of the original enumeration API.
pub struct Dominators {
    intervals: Vec<Interval>,
    parents: Vec<BlockId>,
    sets: OnceLock<Vec<OnceLock<OrderedHashSet<BlockId>>>>,
}

impl Dominators {
    /// Build the immediate dominator tree and assign subtree intervals.
    pub fn analyze(lowered: &Lowered<'_>) -> Self {
        let mut fwd = ForwardDataflowAnalysis::new(lowered, Builder::new(lowered.blocks.len()));
        fwd.run();
        fwd.analyzer.finish()
    }

    /// Returns whether every path to b goes through a.
    pub fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        let outer = self.intervals[a.0];
        let point = self.intervals[b.0].start;
        outer.start <= point && point < outer.end
    }

    /// Enumerate in root-to-block order, preserving existing iteration order.
    pub fn dominators_of(&self, block: BlockId) -> &OrderedHashSet<BlockId> {
        let sets =
            self.sets.get_or_init(|| (0..self.intervals.len()).map(|_| OnceLock::new()).collect());
        sets[block.0].get_or_init(|| {
            if self.intervals[block.0].start == 0 {
                return OrderedHashSet::default();
            }
            let mut path = vec![block];
            let mut current = block;
            while current != BlockId::root() {
                current = self.parents[current.0];
                path.push(current);
            }
            path.into_iter().rev().collect()
        })
    }
}

impl fmt::Debug for Dominators {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        for i in 0..self.intervals.len() {
            let doms = self.dominators_of(BlockId(i));
            if doms.is_empty() {
                list.entry(&format_args!("blk{i}: unreachable"));
            } else {
                let names = doms
                    .iter()
                    .map(|b| b.0)
                    .sorted()
                    .format_with(", ", |d, f| f(&format_args!("blk{d}")));
                list.entry(&format_args!("blk{i}: {{{names}}}"));
            }
        }
        list.finish()
    }
}

struct Builder {
    parents: Vec<BlockId>,
    depth: Vec<usize>,
    jump: Vec<BlockId>,
    order: Vec<BlockId>,
}

impl Builder {
    fn new(len: usize) -> Self {
        Self {
            parents: vec![BlockId::root(); len],
            depth: vec![0; len],
            jump: vec![BlockId::root(); len],
            order: Vec::with_capacity(len),
        }
    }

    fn attach(&mut self, block: BlockId, parent: BlockId) {
        self.order.push(block);
        if block == BlockId::root() {
            return;
        }
        self.parents[block.0] = parent;
        self.depth[block.0] = self.depth[parent.0] + 1;
        // Combine consecutive equal-length skips. Skip lengths depend
        // only on depth, so two equal-depth nodes jump equally far.
        let mid = self.jump[parent.0];
        let far = self.jump[mid.0];
        self.jump[block.0] =
            if self.depth[parent.0] - self.depth[mid.0] == self.depth[mid.0] - self.depth[far.0] {
                far
            } else {
                parent
            };
    }

    fn common(&self, mut a: BlockId, mut b: BlockId) -> BlockId {
        if self.depth[a.0] < self.depth[b.0] {
            std::mem::swap(&mut a, &mut b);
        }
        while self.depth[a.0] > self.depth[b.0] {
            let next = self.jump[a.0];
            a = if self.depth[next.0] >= self.depth[b.0] { next } else { self.parents[a.0] };
        }
        while a != b {
            // Different ancestors at the same depth are both strictly
            // below the common ancestor. Never skip a possible meeting.
            let (x, y) = (self.jump[a.0], self.jump[b.0]);
            debug_assert_eq!(self.depth[x.0], self.depth[y.0]);
            (a, b) = if x != y { (x, y) } else { (self.parents[a.0], self.parents[b.0]) };
        }
        a
    }

    fn finish(self) -> Dominators {
        let Self { parents, depth: mut next, order, .. } = self;
        let mut intervals = vec![Interval::default(); parents.len()];
        // First count each subtree, temporarily storing its size in end.
        for &id in order.iter().rev() {
            intervals[id.0].end += 1;
            if id != BlockId::root() {
                intervals[parents[id.0].0].end += intervals[id.0].end;
            }
        }
        // Reserve one point per node and divide the rest into disjoint
        // child intervals. Reuse the depth buffer for allocation cursors.
        for id in order {
            let parent = parents[id.0];
            let entry = &mut intervals[id.0];
            entry.start = if id == BlockId::root() { 1 } else { next[parent.0] };
            entry.end += entry.start;
            next[parent.0] = entry.end;
            next[id.0] = entry.start + 1;
        }
        Dominators { intervals, parents, sets: OnceLock::new() }
    }
}

impl<'db, 'a> DataflowAnalyzer<'db, 'a> for Builder {
    type Info = BlockId;
    const DIRECTION: Direction = Direction::Forward;

    fn initial_info(&mut self, id: BlockId, _: &'a BlockEnd<'db>) -> BlockId {
        id
    }

    fn merge(&mut self, _: &Lowered<'db>, _: StatementLocation, a: BlockId, b: BlockId) -> BlockId {
        self.common(a, b)
    }

    fn transfer_block(&mut self, info: &mut BlockId, id: BlockId, _: &'a Block<'db>) {
        self.attach(id, *info);
        *info = id;
    }
}

#[cfg(test)]
#[path = "dominator_test.rs"]
mod dominator_test;
