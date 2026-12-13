use cairo_lang_test_utils::test;
use cairo_lang_utils::unordered_hash_set::UnorderedHashSet;
use pretty_assertions::assert_eq;

use super::KnownStack;

/// Creates a [KnownStack] object that contains the given vars at the top (the last variable is the
/// topmost one).
fn dummy_stack(vars: &[u64]) -> KnownStack {
    let variables_on_stack =
        vars.iter().enumerate().map(|(i, x)| (cairo_lang_sierra::ids::VarId::new(*x), i)).collect();
    KnownStack { variables_on_stack, offset: vars.len() }
}

fn assert_eq_stacks(a: &KnownStack, b: &KnownStack) {
    // Make sure both stacks have the same set of variables.
    assert_eq!(
        a.variables_on_stack.keys().collect::<UnorderedHashSet<_>>(),
        b.variables_on_stack.keys().collect::<UnorderedHashSet<_>>()
    );
    for (var, a_index) in a.variables_on_stack.iter() {
        assert_eq!(
            a.offset - *a_index,
            b.offset - b.variables_on_stack[var],
            "Wrong value found for {var}.\na: {a:?}\nb: {b:?}"
        );
    }
}

#[test]
fn merge_stacks() {
    // Same stack.
    let a = dummy_stack(&[0, 1, 2, 3]);
    let b = dummy_stack(&[0, 1, 2, 3]);
    let res = dummy_stack(&[0, 1, 2, 3]);
    assert_eq_stacks(&a.merge_with(&b), &res);
    assert_eq_stacks(&b.merge_with(&a), &res);

    // Prefix stack.
    let a = dummy_stack(&[0, 1, 2, 3]);
    let b = dummy_stack(&[2, 3]);
    let res = dummy_stack(&[2, 3]);
    assert_eq_stacks(&a.merge_with(&b), &res);
    assert_eq_stacks(&b.merge_with(&a), &res);

    // Inconsistent stacks.
    let a = dummy_stack(&[0, 1, 2]);
    let b = dummy_stack(&[0, 1, 3]);
    let res = dummy_stack(&[]);
    assert_eq_stacks(&a.merge_with(&b), &res);
    assert_eq_stacks(&b.merge_with(&a), &res);

    let a = dummy_stack(&[0, 1, 2, 3]);
    let b = dummy_stack(&[0, 1, 2]);
    let res = dummy_stack(&[]);
    assert_eq_stacks(&a.merge_with(&b), &res);
    assert_eq_stacks(&b.merge_with(&a), &res);

    // Generic.
    let a = dummy_stack(&[0, 1, 2, 3]);
    let b = dummy_stack(&[4, 2, 3]);
    let res = dummy_stack(&[2, 3]);
    assert_eq_stacks(&a.merge_with(&b), &res);
    assert_eq_stacks(&b.merge_with(&a), &res);

    // "Holes" (e.g., the first item is consistent, but the second is not).
    let a = dummy_stack(&[0, 1, 2, 3]);
    let b = dummy_stack(&[0, 4, 2, 3]);
    let res = dummy_stack(&[2, 3]);
    assert_eq_stacks(&a.merge_with(&b), &res);
    assert_eq_stacks(&b.merge_with(&a), &res);

    let a = dummy_stack(&[0, 1, 2, 3]);
    let b = dummy_stack(&[0, 1, 4, 3]);
    let res = dummy_stack(&[3]);
    assert_eq_stacks(&a.merge_with(&b), &res);
    assert_eq_stacks(&b.merge_with(&a), &res);
}

#[test]
fn finish_outputs_matches_full_scan() {
    use cairo_lang_sierra::ids::VarId;

    // Exercise sparse and dense batches, stack resets, reassignment of
    // the same ID, aliasing and removal of the highest pending index.
    let mut stack = KnownStack::default();
    let mut random = 17u64;
    for round in 0..4096 {
        if round % 127 == 0 {
            stack.clear();
        }
        let mut changed = Vec::new();
        for _ in 0..round % 13 {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
            let id = VarId::new((random >> 16) % 64);
            match random % 4 {
                0 => stack.remove_variable(&id),
                1 => stack.clone_if_on_stack(&VarId::new((random >> 32) % 64), &id),
                _ => stack.insert(id.clone(), (random >> 24) as usize % 7),
            }
            changed.push(id);
        }
        let expected = stack.variables_on_stack.values().fold(stack.offset, |n, &i| n.max(i + 1));
        stack.finish_outputs(&changed);
        assert_eq!(stack.offset, expected, "batch {round}");
    }
}

#[test]
fn pending_high_slot_can_be_overwritten() {
    use cairo_lang_sierra::ids::VarId;

    let mut stack = dummy_stack(&[0, 1, 2]);
    let x = VarId::new(3);
    let y = VarId::new(4);
    stack.insert(x.clone(), 100);
    stack.insert(y.clone(), 7);
    stack.insert_signed(x.clone(), -1);
    stack.remove_variable(&y);
    stack.finish_outputs(&[x.clone(), y, x]);
    assert_eq!(stack.offset, 3);
}
