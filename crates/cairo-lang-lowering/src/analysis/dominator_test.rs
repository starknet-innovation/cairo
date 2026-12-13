//! Unit tests for dominator queries.

use cairo_lang_utils::ordered_hash_set::OrderedHashSet;

use super::Builder;
use crate::BlockId;

#[test]
fn test_dominates() {
    // Double diamond CFG dominator sets:
    //   blk0:        {blk0}
    //   blk1, blk2:  {blk0, self}     (arms)
    //   blk3:        {blk0, blk3}     (merge)
    //   blk4, blk5:  {blk3, self, blk0}     (arms)
    //   blk6:        {blk3, blk0, blk6}          (merge)
    let mut tree = Builder::new(7);
    for (v, p) in [0, 0, 0, 0, 3, 3, 3].into_iter().enumerate() {
        tree.attach(BlockId(v), BlockId(p));
    }
    let dominators = tree.finish();
    assert_eq!(
        dominators.dominators_of(BlockId(6)),
        &OrderedHashSet::from_iter([BlockId(0), BlockId(3), BlockId(6)])
    );

    // Reflexivity: every block dominates itself.
    for i in 0..dominators.intervals.len() {
        assert!(dominators.dominates(BlockId(i), BlockId(i)));
    }

    // Root dominates every block.
    for i in 0..dominators.intervals.len() {
        assert!(dominators.dominates(BlockId(0), BlockId(i)));
    }

    // Merge block dominates its arms and final merge block.
    assert!(dominators.dominates(BlockId(3), BlockId(4)));
    assert!(dominators.dominates(BlockId(3), BlockId(5)));
    assert!(dominators.dominates(BlockId(3), BlockId(6)));

    // Diamond arms do not dominate each other.
    assert!(!dominators.dominates(BlockId(1), BlockId(2)));
    assert!(!dominators.dominates(BlockId(2), BlockId(1)));

    // Arms do not dominate the merge block.
    assert!(!dominators.dominates(BlockId(1), BlockId(3)));
    assert!(!dominators.dominates(BlockId(2), BlockId(3)));

    // Merge block does not dominate the arms.
    assert!(!dominators.dominates(BlockId(3), BlockId(1)));
    assert!(!dominators.dominates(BlockId(3), BlockId(2)));
}

/// Oracle independent of the dominator algorithm. A dominates B iff B is
/// reachable and deleting A makes B unreachable. Use a nonmonotone arena
/// layout to distinguish traversal order from block indices.
#[test]
fn all_six_vertex_forward_graphs() {
    const IDS: [usize; 6] = [0, 4, 3, 1, 5, 2];
    for edges in 0..1_u32 << 15 {
        let mut incoming = [0_u32; 6];
        for (v, mask) in incoming.iter_mut().enumerate().skip(1) {
            *mask = (edges >> (v * (v - 1) / 2)) & ((1 << v) - 1);
        }
        let reachable = |removed: usize| {
            let mut seen = 0;
            for (v, mask) in incoming.iter().enumerate() {
                if v != removed && (v == 0 || mask & seen != 0) {
                    seen |= 1_u32 << v;
                }
            }
            seen
        };
        let live = reachable(6);
        let mut tree = Builder::new(6);
        tree.attach(BlockId(0), BlockId(0));
        for (v, &mask) in incoming.iter().enumerate().skip(1) {
            let prev = (0..v)
                .filter(|&i| (live & mask) >> i & 1 != 0)
                .map(|i| BlockId(IDS[i]))
                .reduce(|x, y| tree.common(x, y));
            if let Some(parent) = prev {
                assert_eq!(tree.common(parent, parent), parent);
                tree.attach(BlockId(IDS[v]), parent);
            }
        }
        let dom = tree.finish();
        let expected = std::array::from_fn::<_, 6, _>(|a| live & !reachable(a));
        for (b, &id) in IDS.iter().enumerate() {
            let set = dom.dominators_of(BlockId(id));
            let mut path = vec![];
            for (a, &other) in IDS.iter().enumerate() {
                let dominates = expected[a] >> b & 1 != 0;
                assert_eq!(
                    dom.dominates(BlockId(other), BlockId(id)),
                    dominates,
                    "{edges} {a} {b}"
                );
                if dominates {
                    path.push(BlockId(other));
                }
            }
            assert!(set.iter().copied().eq(path));
        }
    }
}

#[test]
fn deep_fork_and_skewed_joins() {
    const DEPTH: usize = 65000;
    let mut tree = Builder::new(2 * DEPTH + 1);
    tree.attach(BlockId(0), BlockId(0));
    for i in 1..=DEPTH {
        tree.attach(BlockId(i), BlockId(i - 1));
        tree.attach(BlockId(DEPTH + i), BlockId(if i == 1 { 0 } else { DEPTH + i - 1 }));
    }
    for i in 1..=DEPTH {
        assert_eq!(tree.common(BlockId(i), BlockId(DEPTH)), BlockId(i));
        assert_eq!(tree.common(BlockId(i), BlockId(2 * DEPTH)), BlockId(0));
    }
    let tree = tree.finish();
    assert!(tree.dominates(BlockId(1), BlockId(DEPTH)));
    assert!(!tree.dominates(BlockId(1), BlockId(2 * DEPTH)));
    assert!(tree.sets.get().is_none());
}
