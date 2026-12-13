//! Compare complete, independently compiled Sierra functions on the Cairo VM.
//! A missing cost or a tradeoff keeps the incumbent.
use cairo_lang_sierra::extensions::gas::CostTokenMap;
use cairo_lang_sierra::program::{GenericArg, Program};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;

use crate::builder::RunnableBuilder;

/// Static component maxima, not the cost of one particular execution.
#[derive(Debug, PartialEq, Eq)]
pub struct FunctionCost {
    pub tokens: CostTokenMap<i64>,
    pub ap_change: usize,
    pub words: usize,
}

impl FunctionCost {
    /// Require one closed body. Calls, coupons and gas withdrawals can hide
    /// costs beyond the function's initial wallet. Never price those at zero.
    pub fn measure(program: Program) -> Option<Self> {
        let [function] = program.funcs.as_slice() else { return None };
        let id = function.id.clone();
        let refers_to_function = |arg: &GenericArg| matches!(arg, GenericArg::UserFunc(_));
        if program.type_declarations.iter().any(|d| {
            d.long_id.generic_id.0 == "GasBuiltin"
                || d.long_id.generic_args.iter().any(refers_to_function)
        }) || program
            .libfunc_declarations
            .iter()
            .any(|d| d.long_id.generic_args.iter().any(refers_to_function))
        {
            return None;
        }
        let builder = RunnableBuilder::new(
            program,
            Some(MetadataComputationConfig { compute_runtime_costs: true, ..Default::default() }),
        )
        .ok()?;
        let metadata = builder.metadata();
        let tokens = metadata.gas_info.function_costs.get(&id)?.clone();
        let ap_change = *metadata.ap_change_info.function_ap_change.get(&id)?;
        let casm = builder.casm_program();
        let words = casm
            .instructions
            .iter()
            .try_fold(casm.consts_info.total_segments_size, |total, inst| {
                total.checked_add(inst.body.op_size())
            })?;
        Some(Self { tokens, ap_change, words })
    }

    /// Compare the union of token keys. The metadata solver uses sparse
    /// maps, so an omitted token is zero only after successful measurement.
    pub fn dominates(&self, other: &Self) -> bool {
        if self.words > other.words || self.ap_change > other.ap_change {
            return false;
        }
        let mut better = self.words < other.words || self.ap_change < other.ap_change;
        for key in self.tokens.keys().chain(other.tokens.keys()) {
            let a = self.tokens.get(key).copied().unwrap_or_default();
            let b = other.tokens.get(key).copied().unwrap_or_default();
            if a < 0 || a > b {
                return false;
            }
            better |= a < b;
        }
        better
    }
}

/// Backend hook for compiler-generated, semantically equivalent alternatives.
pub fn prefer_candidate(original: Program, candidate: Program) -> bool {
    if original.funcs != candidate.funcs || candidate.statements.len() > original.statements.len() {
        return false;
    }
    let Some(old) = FunctionCost::measure(original) else { return false };
    FunctionCost::measure(candidate).is_some_and(|new| new.dominates(&old))
}

#[cfg(test)]
mod tests {
    use cairo_lang_sierra::extensions::gas::CostTokenType::{
        Bitwise, Const, Hole, RangeCheck, Step,
    };

    use super::*;

    #[test]
    fn no_tradeoffs_or_ties() {
        let cost = |ap, words, gas, steps, rc| FunctionCost {
            tokens: [(Const, gas), (Step, steps), (RangeCheck, rc)].into_iter().collect(),
            ap_change: ap,
            words,
        };
        let old = cost(4, 7, 570, 5, 1);
        assert!(!old.dominates(&old));
        assert!(cost(4, 6, 570, 5, 1).dominates(&old));
        assert!(cost(3, 7, 570, 5, 1).dominates(&old));
        assert!(!cost(4, 8, 300, 3, 0).dominates(&old));
        assert!(!cost(5, 6, 300, 3, 0).dominates(&old));
        assert!(!cost(4, 6, 440, 3, 2).dominates(&old));
        assert!(!cost(4, 6, 440, 3, -1).dominates(&old));
        for token in [Hole, Bitwise] {
            let mut cheaper = cost(3, 6, 300, 3, 0);
            assert!(cheaper.dominates(&old));
            cheaper.tokens.insert(token, 1);
            assert!(!cheaper.dominates(&old));
        }
    }
}
