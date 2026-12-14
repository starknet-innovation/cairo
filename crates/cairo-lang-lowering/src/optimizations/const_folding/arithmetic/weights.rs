//! Compress only after every original prefix is independently known safe.
//! There are at most LIMIT updates, so all coefficient arithmetic fits i16.
//! The verifier recomputes one equation per distinct source, independently
//! of the pairing strategy. No hash table or per-variable graph is needed.
use super::{Operation, Target, Update};

pub(super) const LIMIT: usize = 16;

type Schedule = [i16; LIMIT];

fn valid<K: Eq>(terms: &[(K, i16)], weights: &Schedule, scale: bool) -> bool {
    terms.len() <= LIMIT
        && weights[terms.len()..].iter().all(|&w| w == 0)
        && terms.iter().all(|(_, w)| matches!(w, -1 | 1))
        && weights.iter().all(|w| w.unsigned_abs() <= if scale { LIMIT as u16 } else { 1 })
        && terms.iter().all(|(key, _)| {
            let mut residual = 0;
            for ((k, original), emitted) in terms.iter().zip(weights) {
                if key == k {
                    residual += original - emitted;
                }
            }
            residual == 0
        })
}

fn schedule<K: Eq>(terms: &[(K, i16)], scale: bool) -> Option<Schedule> {
    if terms.len() > LIMIT {
        return None;
    }
    let mut w = [0; LIMIT];
    for (i, (key, sign)) in terms.iter().enumerate() {
        if let Some(j) = (0..i).find(|&j| terms[j].0 == *key && w[j] == -sign) {
            w[j] = 0;
        } else {
            w[i] = *sign;
        }
    }
    if scale {
        for i in 0..terms.len() {
            if w[i] == 0 {
                continue;
            }
            let same = |j: usize| terms[j].0 == terms[i].0;
            // With only two copies, a multiply plus an addition has no advantage.
            if (i + 1..terms.len()).filter(|&j| same(j) && w[j] != 0).nth(1).is_none() {
                continue;
            }
            for j in i + 1..terms.len() {
                if same(j) {
                    w[i] += w[j];
                    w[j] = 0;
                }
            }
        }
    }
    valid(terms, &w, scale).then_some(w)
}

pub(super) fn select(updates: &[Update<'_>], target: Target) -> Option<Schedule> {
    let first = updates.first()?;
    let mut terms = [(first.source, 0); LIMIT];
    let terms = terms.get_mut(..updates.len())?;
    for (term, u) in terms.iter_mut().zip(updates) {
        *term = (
            u.source,
            match u.op {
                Operation::Add => 1,
                Operation::Sub => -1,
                _ => return None,
            },
        );
    }
    schedule(terms, target.field_product && target.const_as_immediate)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cancellation_scaling_and_mutations() {
        let terms = [(1, 1), (2, -1), (2, -1), (3, 1), (1, -1), (2, -1), (3, 1)];
        let mut w = schedule(&terms, true).unwrap();
        assert_eq!(w[..7], [0, -3, 0, 1, 0, 0, 1]);
        assert!(!valid(&terms, &w, false));
        for i in 0..LIMIT {
            w[i] += 1;
            assert!(!valid(&terms, &w, true));
            w[i] -= 1;
        }
        let w = schedule(&terms, false).unwrap();
        assert_eq!(w[..7], [0, -1, -1, 1, 0, -1, 1]);
        assert!(schedule(&[(0, 1); LIMIT + 1], true).is_none());
        assert_eq!(schedule(&[(0, -1); LIMIT], true).unwrap()[0], -16);
        assert!(!Target::from_allowed(|id| id != "felt252_mul").field_product);
    }
}
