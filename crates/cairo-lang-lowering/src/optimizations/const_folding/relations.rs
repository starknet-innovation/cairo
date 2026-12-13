//! Exact integer equalities in regions of successful checked arithmetic.
//!
//! Every arm that actually produced x + y or x - y without overflow binds
//! an SSA value to that mathematical integer. A later check is redundant
//! when the same linear form has an available witness of exactly its result
//! type. The earlier checks stay in place, including intermediate failures.
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{BlockEnd, BlockId, Lowered, MatchInfo, VarRemapping, VarUsage, VariableId};

/// Canonical nonzero coefficients sorted by SSA index. Coefficient overflow
/// and term limits lose precision, never turn into modular identities.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Form(Vec<(VariableId, i64)>);

impl Form {
    fn atom(x: VariableId) -> Self {
        Self(vec![(x, 1)])
    }

    fn combine(mut self, other: &Self, subtract: bool) -> Option<Self> {
        for &(id, value) in &other.0 {
            let value = if subtract { value.checked_neg()? } else { value };
            match self.0.binary_search_by_key(&id.index(), |(v, _)| v.index()) {
                Ok(i) => {
                    let coeff = self.0[i].1.checked_add(value)?;
                    if coeff == 0 {
                        self.0.remove(i);
                    } else {
                        self.0[i].1 = coeff;
                    }
                }
                Err(i) if self.0.len() < 32 => self.0.insert(i, (id, value)),
                Err(_) => return None,
            }
        }
        Some(self)
    }
}

/// Run after CSE on a topologically ordered graph. Do not transport
/// identities through phis: the merged variable is a fresh atom. An
/// individual leaf dominates all transitive uses of its derived values.
/// A different expression with the same form requires a dominance check.
pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    if lowered.blocks.len() < 4 {
        return;
    }
    let lib = priv_const_folding_info(db);
    let mut forms = UnorderedHashMap::<VariableId, Form>::default();
    let mut available = UnorderedHashMap::<Form, Vec<(BlockId, VariableId)>>::default();
    let mut preds = None;
    let mut dominance = None;
    let mut edits = vec![];
    for (id, block) in lowered.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        let [a, b] = info.inputs.as_slice() else { continue };
        let Some(ok) = info.arms.first() else { continue };
        let [out] = ok.var_ids.as_slice() else { continue };
        let Some((func, _)) = info.function.get_extern(db) else { continue };
        // Signed functions have distinct overflow and underflow arms.
        // Only the first result is an equality over mathematical integers.
        let subtract = match info.arms.len() {
            2 if lib.uadd_fns.contains(&func) => false,
            2 if lib.usub_fns.contains(&func) => true,
            3 if lib.iadd_fns.contains(&func) => false,
            3 if lib.isub_fns.contains(&func) => true,
            _ => continue,
        };
        let ty = lowered.variables[*out].ty;
        if [a, b].iter().any(|v| lowered.variables[v.var_id].ty != ty)
            || lowered.variables[*out].info.copyable.is_err()
            || preds.get_or_insert_with(|| compute_predecessor_counts(lowered))[ok.block_id.0] != 1
        {
            continue;
        }
        let resolve = |x| forms.get(&x).cloned().unwrap_or_else(|| Form::atom(x));
        let Some(form) = resolve(a.var_id).combine(&resolve(b.var_id), subtract) else {
            continue;
        };
        let matches = available.entry(form.clone()).or_default();
        let witness = match form.0.as_slice() {
            [(leaf, 1)] => Some(*leaf),
            // Avoid building large dominator sets for a single rewrite.
            _ if !matches.is_empty() && lowered.blocks.len() <= 512 => {
                let dom = dominance.get_or_insert_with(|| Dominators::analyze(lowered));
                matches.iter().rev().find(|(block, _)| dom.dominates(*block, id)).map(|(_, v)| *v)
            }
            _ => None,
        };
        if let Some(src) = witness
            && lowered.variables[src].ty == ty
        {
            let mut args = VarRemapping::default();
            args.insert(*out, VarUsage { var_id: src, location: info.location });
            edits.push((id, BlockEnd::Goto(ok.block_id, args)));
        }
        matches.push((ok.block_id, *out));
        forms.insert(*out, form);
    }
    if !edits.is_empty() {
        for (id, end) in edits {
            lowered.blocks[id].end = end;
        }
        reorganize_blocks(lowered);
    }
}

#[cfg(test)]
#[path = "relations_test.rs"]
mod test;
