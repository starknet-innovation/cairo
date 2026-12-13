//! Backward demand analysis for straight-line, constant-divisor forests.
//! Each omitted check has a consuming division that proves its bound.
//! A later pass must preserve those dependencies or replan the region.
use cairo_lang_sierra::extensions::bounded_int::{
    BoundedIntConcreteLibfunc, BoundedIntDivRemAlgorithm,
};
use cairo_lang_sierra::extensions::casts::CastConcreteLibfunc;
use cairo_lang_sierra::extensions::const_type::ConstConcreteLibfunc;
use cairo_lang_sierra::extensions::core::CoreConcreteLibfunc as Core;
use cairo_lang_sierra::extensions::mem::MemConcreteLibfunc;
use cairo_lang_sierra::ids::VarId;
use cairo_lang_sierra::program::{BranchTarget, Program, Statement};
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_traits::ToPrimitive;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SharedLimb {
    Quotient,
    Remainder,
    Both,
}

/// Each demand bounds the *untrusted* input x of a consumer by W*k,
/// W = 2^128. Several consumers may prove different bounds for one
/// variable. Use their minimum. Every k is in [1, 2^122].
struct Demands<'a> {
    buffer: &'a VarId,
    bounds: UnorderedHashMap<&'a VarId, u128>,
}

impl<'a> Demands<'a> {
    fn insert(&mut self, value: &'a VarId, k: u128) {
        let prior = self.bounds.entry(value).or_insert(k);
        *prior = (*prior).min(k);
    }
}

// A raw check provides k=1. A downstream subtree can bound either or
// both limbs instead. In particular r + W - d < 2^250 + W < prime,
// so its retained shifted check forces r < d. Then q < W*k implies
// q*d + r < W*k*d <= 2^250. Only the quotient demand propagates into
// this product. The remainder subtree discharges an independent obligation.
// Induction from the typed roots recovers all original raw checks.
fn extend(product: u128, d: u128) -> Option<u128> {
    product.checked_mul(d).filter(|&n| n != 0 && n <= 1 << 122)
}

pub(crate) fn plan(program: &Program, info: &ProgramRegistryInfo) -> Vec<Option<SharedLimb>> {
    let mut entries = vec![false; program.statements.len()];
    for f in &program.funcs {
        if let Some(entry) = entries.get_mut(f.entry_point.0) {
            *entry = true;
        }
    }
    for statement in &program.statements {
        if let Statement::Invocation(inv) = statement {
            for branch in &inv.branches {
                if let BranchTarget::Statement(target) = branch.target
                    && let Some(entry) = entries.get_mut(target.0)
                {
                    *entry = true;
                }
            }
        }
    }
    let mut result = vec![None; entries.len()];
    let mut pending = None;
    for (i, statement) in program.statements.iter().enumerate().rev() {
        pending = step(statement, info, pending, &mut result[i]);
        if entries[i] {
            pending = None;
        }
    }
    result
}

fn step<'a>(
    statement: &'a Statement,
    info: &ProgramRegistryInfo,
    next: Option<Demands<'a>>,
    shared: &mut Option<SharedLimb>,
) -> Option<Demands<'a>> {
    let Statement::Invocation(inv) = statement else { return None };
    let [branch] = inv.branches.as_slice() else { return None };
    if branch.target != BranchTarget::Fallthrough {
        return None;
    }
    let lib = info.registry.get_libfunc(&inv.libfunc_id).ok()?;
    let results = &branch.results;
    if let Core::BoundedInt(BoundedIntConcreteLibfunc::DivRem(div)) = lib {
        let [buffer, value, _] = inv.args.as_slice() else { return None };
        let [out, q, r] = results.as_slice() else { return None };
        if div.lhs.lower.to_u128().is_none() || div.lhs.upper > (num_bigint::BigInt::from(1) << 128)
        {
            return None;
        }
        let BoundedIntDivRemAlgorithm::KnownSmallRhs(Some(d)) =
            BoundedIntDivRemAlgorithm::try_new(&div.lhs, &div.rhs)?
        else {
            return None;
        };
        let d = extend(1, d.to_u128()?)?;
        if out == q || out == r || q == r {
            return None;
        }
        let mut region = next
            .filter(|state| state.buffer == out)
            .unwrap_or_else(|| Demands { buffer, bounds: Default::default() });
        // Resolve all results before mapping to inputs. Sierra permits
        // reusing the name of a consumed argument.
        let quotient = region.bounds.remove(q).and_then(|k| extend(k, d));
        let remainder = region.bounds.remove(r).is_some();
        if region.bounds.contains_key(out)
            || inv.args.iter().any(|arg| region.bounds.contains_key(arg))
        {
            return None;
        }
        *shared = match (quotient.is_some(), remainder) {
            (true, true) => Some(SharedLimb::Both),
            (true, false) => Some(SharedLimb::Quotient),
            (false, true) => Some(SharedLimb::Remainder),
            (false, false) => None,
        };
        region.buffer = buffer;
        region.insert(value, quotient.unwrap_or(d));
        return Some(region);
    }
    let mut next = next?;
    if results.contains(next.buffer) || inv.args.contains(next.buffer) {
        return None;
    }
    match lib {
        Core::Dup(_) if results.len() == 2 => {}
        Core::Cast(CastConcreteLibfunc::Upcast(_))
        | Core::Mem(MemConcreteLibfunc::Rename(_) | MemConcreteLibfunc::StoreTemp(_))
            if results.len() == 1 => {}
        Core::Drop(_) | Core::Const(ConstConcreteLibfunc::AsImmediate(_))
            if results.iter().chain(&inv.args).all(|v| !next.bounds.contains_key(v)) =>
        {
            return Some(next);
        }
        _ => return None,
    }
    let [input] = inv.args.as_slice() else { return None };
    let bound = results.iter().filter_map(|v| next.bounds.remove(v)).min();
    if next.bounds.contains_key(input) {
        return None;
    }
    if let Some(k) = bound {
        next.insert(input, k);
    }
    Some(next)
}

#[cfg(test)]
#[path = "division_chains_test.rs"]
mod test;
