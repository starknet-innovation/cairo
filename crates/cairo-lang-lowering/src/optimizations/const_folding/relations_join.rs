//! An individual block argument may have no useful equation. Translate
//! the entire demand along each incoming parallel assignment instead.
//! A successful check is redundant only if all edges give the same
//! in-scope, correctly typed witness. Never hoist a check onto an edge.
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;

use super::{Atom, Form, Forms, resolve};
use crate::{BlockId, Lowered, VarRemapping, VariableId};

const EDGES: usize = 8;
const WIDTH: usize = 8;

#[derive(Default)]
pub(super) struct Joins {
    owner: UnorderedHashMap<VariableId, BlockId>,
    inputs: UnorderedHashMap<BlockId, Vec<BlockId>>,
    attempts: usize,
}

impl Joins {
    pub(super) fn new(lowered: &Lowered<'_>, counts: &[usize]) -> Self {
        let mut joins = Self::default();
        if counts.iter().any(|&n| n >= 2) {
            for (from, block) in lowered.blocks.iter() {
                if (from == BlockId::root() || counts[from.0] > 0)
                    && let crate::BlockEnd::Goto(to, args) = &block.end
                {
                    joins.observe(from, *to, args, counts[to.0]);
                }
            }
        }
        joins
    }

    fn observe(&mut self, from: BlockId, to: BlockId, args: &VarRemapping<'_>, count: usize) {
        if !(2..=EDGES).contains(&count) || !(1..=WIDTH).contains(&args.len()) || from.0 >= to.0 {
            return;
        }
        let sources = self.inputs.entry(to).or_default();
        if sources.is_empty() {
            for &arg in args.keys() {
                self.owner.insert(arg, to);
            }
        }
        sources.push(from);
    }

    pub(super) fn witness(
        &mut self,
        lowered: &Lowered<'_>,
        counts: &[usize],
        forms: &Forms,
        goal: &Form,
        out: VariableId,
    ) -> Option<VariableId> {
        if self.owner.is_empty() || goal.0.len() > WIDTH || self.attempts >= 128 {
            return None;
        }
        // Only translate variables from a single join. Every other SSA
        // name in the equation is left unchanged.
        let join = goal.0.iter().find_map(|(atom, _)| match atom {
            Atom::Value(v) => self.owner.get(v).copied(),
            Atom::Product(..) => None,
        })?;
        let sources = self.inputs.get(&join)?;
        if sources.len() != counts[join.0] {
            return None;
        }
        self.attempts += 1;
        let mut candidates = Vec::new();
        for (i, &src) in sources.iter().enumerate() {
            let crate::BlockEnd::Goto(dest, args) = &lowered.blocks[src].end else { return None };
            if *dest != join || args.iter().any(|(v, input)| {
                self.owner.get(v) != Some(&join)
                    || lowered.variables[*v].ty != lowered.variables[input.var_id].ty
            }) || goal.0.iter().any(|(atom, _)| {
                matches!(atom, Atom::Value(v) if self.owner.get(v) == Some(&join) && !args.contains_key(v))
            }) {
                return None;
            }
            let value = project(forms, goal, args)?;
            if i == 0 {
                // A shared leaf must be present in the expression on
                // every edge. Alternatively the very same join can
                // carry a different witness on each incoming edge.
                if let [(Atom::Value(v), 1)] = value.0.as_slice()
                    && !args.contains_key(v)
                {
                    candidates.push(*v);
                }
                candidates.extend(args.keys().copied());
            }
            candidates.retain(|&v| {
                lowered.variables[v].ty == lowered.variables[out].ty
                    && lowered.variables[v].info.copyable.is_ok()
                    && match args.get(&v) {
                        Some(input) => resolve(forms, input.var_id) == value,
                        None => value.0.as_slice() == [(Atom::Value(v), 1)],
                    }
            });
            if candidates.is_empty() {
                return None;
            }
        }
        candidates.first().copied()
    }
}

/// Substitute once, simultaneously. The input equation of a block
/// argument contains only names defined before this parallel assignment.
fn project(forms: &Forms, goal: &Form, args: &VarRemapping<'_>) -> Option<Form> {
    let mut total = Form(vec![]);
    for &(atom, k) in &goal.0 {
        let part = match atom {
            Atom::Value(v) if let Some(input) = args.get(&v) => {
                let mut part = resolve(forms, input.var_id);
                for (_, coeff) in &mut part.0 {
                    *coeff = coeff.checked_mul(k)?;
                }
                part
            }
            Atom::Product(x, y) if args.contains_key(&x) || args.contains_key(&y) => return None,
            _ => Form(vec![(atom, k)]),
        };
        total = total.combine(&part, false)?;
    }
    Some(total)
}
