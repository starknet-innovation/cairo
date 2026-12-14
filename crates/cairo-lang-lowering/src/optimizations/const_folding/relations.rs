//! Exact integer equalities in regions of successful checked arithmetic.
//!
//! Every arm that actually produced x + y or x - y without overflow binds
//! an SSA value to that mathematical integer. A later check is redundant
//! when the same linear form has an available witness of exactly its result
//! type. The earlier checks stay in place, including intermediate failures.
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use super::arithmetic::signed;
use super::{ConstFoldingContext, ConstFoldingLibfuncInfo, priv_const_folding_info};
use crate::ids::ConcreteFunctionWithBodyId;
use crate::optimizations::reorder_statements::reorder_statements;

#[path = "relations_join.rs"]
mod join;
#[path = "residual.rs"]
mod residual;
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::optimizations::proof::{Operation, Signed, Target};
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, MatchInfo, Statement, StatementCall, VarRemapping, VarUsage,
    VariableId,
};

/// A product is only a symbolic key. A representative produced on a
/// different path is never available merely because this key matches.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Atom {
    Value(VariableId),
    Product(VariableId, VariableId),
}

impl Atom {
    fn key(self) -> (usize, Option<usize>) {
        match self {
            Self::Value(x) => (x.index(), None),
            Self::Product(x, y) => (x.index(), Some(y.index())),
        }
    }
}

/// Canonical nonzero coefficients sorted by SSA index. Coefficient overflow
/// and term limits lose precision, never turn into modular identities.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Form(Vec<(Atom, i64)>);

impl Form {
    fn atom(x: VariableId) -> Self {
        Self(vec![(Atom::Value(x), 1)])
    }

    fn combine(mut self, other: &Self, subtract: bool) -> Option<Self> {
        for &(id, value) in &other.0 {
            let value = if subtract { value.checked_neg()? } else { value };
            match self.0.binary_search_by_key(&id.key(), |(v, _)| v.key()) {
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

type Forms = UnorderedHashMap<VariableId, Form>;

fn resolve(forms: &Forms, x: VariableId) -> Form {
    forms.get(&x).cloned().unwrap_or_else(|| Form::atom(x))
}

/// Recover an equation only from exact integer operations. Use the
/// endpoints on the actual lowered type, independently checking that
/// the result is the complete arithmetic range. Reject field conversions.
fn bounded<'db>(
    db: &'db dyn Database,
    lib: &ConstFoldingLibfuncInfo<'db>,
    lowered: &Lowered<'db>,
    forms: &Forms,
    call: &StatementCall<'db>,
) -> Option<(VariableId, Form)> {
    let &[out] = call.outputs.as_slice() else { return None };
    if call.with_coupon || call.is_specialization_base_call {
        return None;
    }
    let (f, _) = call.function.get_extern(db)?;
    let range = |x: VariableId| lib.signed_interval(db, lowered.variables[x].ty);
    if let [src] = call.inputs.as_slice() {
        if lib.upcast_fns.contains(&f) && range(out)?.includes(range(src.var_id)?) {
            return Some((out, resolve(forms, src.var_id)));
        }
        return None;
    }
    let [a, b] = call.inputs.as_slice() else { return None };
    let (x, y) = (a.var_id, b.var_id);
    let op = if f == lib.bounded_int_add {
        Operation::Add
    } else if f == lib.bounded_int_sub {
        Operation::Sub
    } else if f == lib.bounded_int_mul {
        Operation::Mul
    } else {
        return None;
    };
    let full = Signed { lo: i128::MIN, hi: i128::MAX };
    if range(x)?.plan(op, range(y)?, full, Target::get(db))? != range(out)? {
        return None;
    }
    let form = match op {
        Operation::Mul => {
            let (x, y) = if x.index() <= y.index() { (x, y) } else { (y, x) };
            Form(vec![(Atom::Product(x, y), 1)])
        }
        Operation::Add | Operation::Sub => {
            resolve(forms, x).combine(&resolve(forms, y), op == Operation::Sub)?
        }
    };
    Some((out, form))
}

/// Avoid examining bounded statements for functions that cannot consume
/// the additional evidence. Limit the cost on very large graphs.
fn has_signed_checks<'db>(
    db: &'db dyn Database,
    lib: &ConstFoldingLibfuncInfo<'db>,
    lowered: &Lowered<'db>,
) -> bool {
    lowered.blocks.len() <= 512
        && lowered.blocks.iter().any(|(_, block)| {
            let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else {
                return false;
            };
            info.arms.len() == 3
                && info
                    .function
                    .get_extern(db)
                    .is_some_and(|(f, _)| lib.iadd_fns.contains(&f) || lib.isub_fns.contains(&f))
        })
}

/// Run after CSE on a topologically ordered graph. Treat a merged
/// argument as a fresh atom unless all edges certify a witness. An
/// individual leaf dominates all transitive uses of its derived values.
/// A different expression with the same form requires a dominance check.
pub(crate) fn fold<'db>(
    db: &'db dyn Database,
    function: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) {
    if lowered.blocks.len() < 4 {
        return;
    }
    let lib = priv_const_folding_info(db);
    let through_bounds = has_signed_checks(db, lib, lowered);
    let mut forms = Forms::default();
    let mut available = UnorderedHashMap::<Form, Vec<(BlockId, VariableId)>>::default();
    let mut preds = None;
    let mut dominance = None;
    let mut edits = vec![];
    let mut search = residual::Search::default();
    let mut pairs = vec![];
    let mut joins = None;
    for (id, block) in lowered.blocks.iter() {
        if through_bounds {
            for stmt in &block.statements {
                if let Statement::Call(call) = stmt
                    && let Some((out, form)) = bounded(db, lib, lowered, &forms, call)
                {
                    if lib
                        .type_value_ranges
                        .get(&lowered.variables[out].ty)
                        .is_some_and(|r| r.min.sign() == num_bigint::Sign::Minus)
                    {
                        available.entry(form.clone()).or_default().push((id, out));
                    }
                    search.observe(db, lowered, id, call, out, &form);
                    forms.insert(out, form);
                }
            }
        }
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
        let left = resolve(&forms, a.var_id);
        let right = resolve(&forms, b.var_id);
        let count = left.0.len() + right.0.len();
        let Some(form) = left.combine(&right, subtract) else { continue };
        let matches = available.entry(form.clone()).or_default();
        let witness = match form.0.as_slice() {
            [(Atom::Value(leaf), 1)] if lowered.variables[*leaf].ty == ty => Some(*leaf),
            // Avoid building large dominator sets for a single rewrite.
            _ if !matches.is_empty() && lowered.blocks.len() <= 512 => matches
                .iter()
                .rev()
                .find(|(block, v)| {
                    lowered.variables[*v].ty == ty
                        && (*block == id
                            || dominance
                                .get_or_insert_with(|| Dominators::analyze(lowered))
                                .dominates(*block, id))
                })
                .map(|(_, v)| *v),
            _ => None,
        };
        let witness = witness.or_else(|| {
            if lowered.blocks.len() > 512 {
                return None;
            }
            let counts = preds.as_deref()?;
            joins
                .get_or_insert_with(|| join::Joins::new(lowered, counts))
                .witness(lowered, counts, &forms, &form, *out)
        });
        if let Some(src) = witness {
            let mut args = VarRemapping::default();
            args.insert(*out, VarUsage { var_id: src, location: info.location });
            edits.push((id, BlockEnd::Goto(ok.block_id, args)));
        } else if through_bounds
            && info.arms.len() == 3
            && form.0.len() < count
            && let Some(pair) = search.find(db, lowered, id, *out, &form, &mut dominance)
        {
            pairs.push((id, pair));
        }
        matches.push((ok.block_id, *out));
        forms.insert(*out, form);
    }
    let synthesize = !pairs.is_empty();
    if synthesize {
        let mut ctx = ConstFoldingContext::new(db, function, &mut lowered.variables);
        for (id, pair) in pairs {
            let block = &mut lowered.blocks[id];
            let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
            if let Some(end) =
                signed::emit_pair(&mut ctx, pair.inputs, pair.op, info, &mut block.statements)
            {
                edits.push((id, end));
            }
        }
    }
    if !edits.is_empty() {
        for (id, end) in edits {
            lowered.blocks[id].end = end;
        }
        reorganize_blocks(lowered);
        if synthesize {
            reorder_statements(db, lowered);
        }
    }
}

#[cfg(test)]
#[path = "relations_test.rs"]
mod test;
