//! Persistent views for the array facts of one constant-folding pass.
//!
//! Each SSA value records an immutable window, not a clone of every earlier
//! element. A buffer grows only at the end. A second branch appending to an
//! older prefix gets a private copy of *that window*. Keeping buffers in the
//! context avoids strong reference cycles when an element holds a snapshot
//! of the array itself.

#[derive(Clone, Copy, Debug)]
pub(super) struct Window {
    buffer: usize,
    start: usize,
    end: usize,
}

#[derive(Default)]
pub(super) struct ArrayFacts<T> {
    buffers: Vec<Vec<T>>,
}

impl<T> ArrayFacts<T> {
    pub(super) fn empty(&mut self) -> Window {
        let buffer = self.buffers.len();
        self.buffers.push(Vec::new());
        Window { buffer, start: 0, end: 0 }
    }

    pub(super) fn elements(&self, view: Window) -> &[T] {
        &self.buffers[view.buffer][view.start..view.end]
    }

    pub(super) fn append(&mut self, view: Window, value: T) -> Window
    where
        T: Clone,
    {
        if view.end == self.buffers[view.buffer].len() {
            self.buffers[view.buffer].push(value);
            Window { end: view.end + 1, ..view }
        } else {
            let elements = self.elements(view);
            let mut fork = Vec::with_capacity(elements.len() + 1);
            fork.extend_from_slice(elements);
            fork.push(value);
            let buffer = self.buffers.len();
            let end = fork.len();
            self.buffers.push(fork);
            Window { buffer, start: 0, end }
        }
    }

    pub(super) fn pop(&self, view: Window, front: bool) -> Option<(&T, Window)> {
        if front {
            let value = self.elements(view).first()?;
            Some((value, Window { start: view.start + 1, ..view }))
        } else {
            let value = self.elements(view).last()?;
            Some((value, Window { end: view.end - 1, ..view }))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ArrayFacts;

    #[test]
    fn snapshots_and_forks_match_eager_values() {
        let mut facts = ArrayFacts::default();
        let mut states = vec![(facts.empty(), vec![])];
        // Branch from every previous version. Include unknown elements and
        // nonempty offsets on both ends. Check the old windows after writing.
        for depth in 0..6 {
            for (view, expected) in states.clone() {
                for value in [None, Some(depth)] {
                    let out = facts.append(view, value);
                    let mut next = expected.clone();
                    next.push(value);
                    states.push((out, next));
                }
                for front in [true, false] {
                    let split = if front { expected.split_first() } else { expected.split_last() };
                    let result = facts.pop(view, front);
                    assert_eq!(result.is_some(), split.is_some());
                    if let (Some((actual, rest)), Some((first, tail))) = (result, split) {
                        assert_eq!(actual, first);
                        states.push((rest, tail.to_vec()));
                    }
                }
            }
            for (view, expected) in &states {
                assert_eq!(facts.elements(*view), expected);
            }
        }
    }

    #[test]
    fn straight_line_chains_store_one_slot_per_append() {
        let mut facts = ArrayFacts::default();
        let mut view = facts.empty();
        let mut prefixes = Vec::new();
        for x in 0..16_384 {
            prefixes.push(view);
            view = facts.append(view, x);
        }
        for (i, prefix) in prefixes.into_iter().enumerate() {
            assert_eq!(facts.elements(prefix).len(), i);
            let (value, tail) = facts.pop(view, true).unwrap();
            assert_eq!(*value, i);
            view = tail;
        }
        assert_eq!(facts.buffers.len(), 1);
        assert_eq!(facts.buffers[0].len(), 16_384);
        assert!(facts.elements(view).is_empty());
    }
}
