//! Backward demand analysis for straight-line, constant-divisor chains.
//! The successor constrains exactly one limb of its predecessor. No other pass
//! may remove that constraint without re-establishing the chain invariant.
use cairo_lang_sierra::extensions::bounded_int::{
    BoundedIntConcreteLibfunc, BoundedIntDivRemAlgorithm,
};
use cairo_lang_sierra::extensions::casts::CastConcreteLibfunc;
use cairo_lang_sierra::extensions::const_type::ConstConcreteLibfunc;
use cairo_lang_sierra::extensions::core::CoreConcreteLibfunc as Core;
use cairo_lang_sierra::ids::VarId;
use cairo_lang_sierra::program::{BranchTarget, Program, Statement};
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use num_traits::ToPrimitive;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SharedLimb {
    Quotient,
    Remainder,
}

/// An already checked suffix needs this dividend and range-check buffer.
/// The dividend is bounded by 2^128 times the suffix product even *before*
/// assuming it is well typed. This breaks the apparent circular dependency.
struct Demand<'a> {
    value: &'a VarId,
    buffer: &'a VarId,
    product: u128,
}

// At each step the other limb is range checked. Both limbs therefore fit
// below the suffix cap C = 2^128 * product. C + 2^128 < p ensures the shifted
// remainder check cannot wrap, hence r < d. Then q*d+r < C*d <= 2^250 < p.
// Induction from the typed root x < 2^128 recovers every omitted bound.
fn extend(product: u128, d: u128) -> Option<u128> {
    product.checked_mul(d).filter(|&n| n <= 1 << 122)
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
    next: Option<Demand<'a>>,
    shared: &mut Option<SharedLimb>,
) -> Option<Demand<'a>> {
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
        let mut product = d;
        if let Some(next) = next
            && next.buffer == out
            && (next.value == q || next.value == r)
            && let Some(total) = extend(next.product, d)
        {
            *shared =
                Some(if next.value == q { SharedLimb::Quotient } else { SharedLimb::Remainder });
            product = total;
        }
        return Some(Demand { value, buffer, product });
    }
    let mut next = next?;
    // Only cross erased operations. Resolve definitions before uses because
    // Sierra permits a result to reuse a consumed variable's name.
    if results.contains(next.buffer) || inv.args.contains(next.buffer) {
        return None;
    }
    match lib {
        Core::Dup(_) | Core::Cast(CastConcreteLibfunc::Upcast(_)) => {
            if results.contains(next.value) {
                let [input] = inv.args.as_slice() else { return None };
                next.value = input;
            }
        }
        Core::Drop(_) | Core::Const(ConstConcreteLibfunc::AsImmediate(_))
            if !results.contains(next.value) && !inv.args.contains(next.value) => {}
        _ => return None,
    }
    Some(next)
}

#[cfg(test)]
#[path = "division_chains_test.rs"]
mod test;
