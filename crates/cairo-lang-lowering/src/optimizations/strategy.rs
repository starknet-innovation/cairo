use cairo_lang_debug::DebugWithDb;
use cairo_lang_diagnostics::Maybe;
use cairo_lang_proc_macros::HeapSize;
use cairo_lang_utils::{Intern, define_short_id};
use salsa::Database;

use super::config::{key_derivations, reusable_binary};
use super::cse::cse_with_calls;
use super::dedup_blocks::dedup_blocks;
use super::early_unsafe_panic::early_unsafe_panic;
use super::gas_redeposit::gas_redeposit;
use super::reboxing::apply_reboxing;
use super::trim_unreachable::trim_unreachable;
use super::validate::validate;
use crate::Lowered;
use crate::db::LoweringGroup;
use crate::ids::ConcreteFunctionWithBodyId;
use crate::implicits::lower_implicits;
use crate::inline::apply_inlining;
use crate::optimizations::branch_inversion::branch_inversion;
use crate::optimizations::config::Optimizations;
use crate::optimizations::const_folding::const_folding;
use crate::optimizations::match_optimizer::optimize_matches;
use crate::optimizations::remappings::optimize_remappings;
use crate::optimizations::reorder_statements::reorder_statements;
use crate::optimizations::return_optimization::return_optimization;
use crate::optimizations::split_structs::split_structs;
use crate::optimizations::trim_unused_params::trim_unused_params;
use crate::optimizations::variable_forwarding::variable_forwarding;
use crate::reorganize_blocks::reorganize_blocks;

/// Enum of the optimization phases that can be used in a strategy.
#[derive(Clone, Debug, Eq, Hash, PartialEq, salsa::SalsaValue, HeapSize)]
pub enum OptimizationPhase<'db> {
    ApplyInlining {
        enable_const_folding: bool,
    },
    /// Check multiword arithmetic regions before inlining their carry branches.
    FuseWordSums,
    BranchInversion,
    /// Expose a fixed local cursor to the following constant propagation.
    InlineLocalReader,
    ConstFolding,
    /// Remove checked reads whose exact length and payload are known.
    ElideArrayReads,
    /// Recover a typed field witness for checked conversions.
    ReuseCastWitnesses,
    /// Recover type bounds after scalarization and forwarding.
    CheckedArithmetic,
    /// Share one range check across a monotone chain with a common failure edge.
    FuseConstraints,
    /// Pack independent subword computations into a single wide operation.
    PackLanes,
    Cse,
    /// Reuse deterministic branch outcomes on the reachable graph after CSE.
    ReuseGuards,
    /// Share the first read of a guarded cursor with a small decoder.
    FuseCursorReads,
    /// Reuse the bounds check already performed by an indexed array access.
    FuseIndexGuards,
    /// Reuse typed linear witnesses from successful checked arithmetic.
    ReuseLinearWitnesses,
    DedupBlocks,
    EarlyUnsafePanic,
    OptimizeMatches,
    /// Forward unique variant payloads past a join carrying unrelated state.
    ThreadEnumContinuations,
    /// Project fixed fields from one immutable prefix under a shared rejection path.
    FuseWindowReads,
    /// Remove one item at either end using a checked snapshot pop.
    FoldUnitSlices,
    /// Fuse a discarded emptiness probe and a subsequent pop of the same input.
    FoldGuardedPops,
    /// Replace a nested validation chain by its narrowest verified result.
    FuseCastChains,
    OptimizeRemappings,
    Reboxing,
    ReorderStatements,
    /// Prune dead arithmetic, then reuse materialized bounded expressions.
    PruneArithmetic,
    ReorganizeBlocks,
    ReturnOptimization,
    SplitStructs,
    TrimUnreachable,
    /// Removes parameters that are never used by the function's body, from both the function's
    /// signature and from every call site.
    /// Must be applied exactly once, directly on the `PostBaseline` stage lowering.
    TrimUnusedParams,
    /// Propagate a typed element through private array-producing and consuming calls.
    NarrowCollections,
    /// Borrow the source of an exact copy across a read-only loop boundary.
    BypassSpanCopy,
    VariableForwarding,
    GasRedeposit,
    /// The following is not really an optimization but we want to apply optimizations before and
    /// after it, so it is convenient to treat it as an optimization.
    LowerImplicits,
    PairLoopIterations,
    /// A validation phase that checks the lowering is valid. Used for debugging purposes.
    Validate,
    /// A phase that iteratively a set of optimizations to the lowering.
    /// Stops after a certain number of iterations, or when no more changes are made.
    SubStrategy {
        /// The id of the optimization strategy to apply.
        strategy: OptimizationStrategyId<'db>,
        /// The number of times to apply the strategy.
        iterations: usize,
    },
}

/// Trait for application of an optimization phase or strategy on a lowered function.
pub trait ApplyOptimization<'db> {
    /// Applies the optimization to the lowering.
    ///
    /// Assumes `lowered` is a lowering of `function`.
    fn apply(
        &self,
        db: &'db dyn Database,
        function: ConcreteFunctionWithBodyId<'db>,
        lowered: &mut Lowered<'db>,
    ) -> Maybe<()>;
}

impl<'db> ApplyOptimization<'db> for OptimizationPhase<'db> {
    fn apply(
        &self,
        db: &'db dyn Database,
        function: ConcreteFunctionWithBodyId<'db>,
        lowered: &mut Lowered<'db>,
    ) -> Maybe<()> {
        debug!("Applying optimization: {self:?}");

        match self {
            OptimizationPhase::ApplyInlining { enable_const_folding } => {
                apply_inlining(db, function, lowered, *enable_const_folding)?
            }
            OptimizationPhase::FuseWordSums => {
                super::const_folding::arithmetic::ratio::fold(db, lowered);
                super::const_folding::arithmetic::fusion::words::fold(db, lowered)
            }
            OptimizationPhase::BranchInversion => branch_inversion(db, lowered),
            OptimizationPhase::InlineLocalReader => {
                super::const_folding::cursor::local::expose(db, function, lowered)
            }
            OptimizationPhase::ConstFolding => const_folding(db, function, lowered),
            OptimizationPhase::ReuseLinearWitnesses => {
                super::const_folding::relations::fold(db, function, lowered)
            }
            OptimizationPhase::FuseIndexGuards => super::const_folding::indexing::fold(db, lowered),
            OptimizationPhase::FuseCursorReads => {
                if super::const_folding::cursor::fold(db, function, lowered) {
                    // Consume newly exposed payloads and branch on their fields directly.
                    split_structs(lowered);
                    reorganize_blocks(lowered);
                    variable_forwarding(db, lowered);
                    reorganize_blocks(lowered);
                    branch_inversion(db, lowered);
                    reorder_statements(db, lowered);
                    optimize_matches(db, lowered);
                    reorganize_blocks(lowered);
                }
            }
            OptimizationPhase::ReuseGuards => {
                if super::const_folding::guards::fold(db, lowered) {
                    // Guard elimination can identify operands that were distinct
                    // at the first CSE, such as two NonZero proofs of a divisor.
                    cse_with_calls(
                        lowered,
                        Some(db),
                        reusable_binary(db),
                        Some(key_derivations(db)),
                    );
                }
            }
            OptimizationPhase::ElideArrayReads => {
                if super::const_folding::arrays::fold(db, lowered) {
                    reorder_statements(db, lowered);
                }
            }
            OptimizationPhase::ReuseCastWitnesses => super::const_folding::casts::fold(db, lowered),
            OptimizationPhase::CheckedArithmetic => {
                super::const_folding::arithmetic::fold(db, function, lowered);
            }
            OptimizationPhase::FuseConstraints => {
                super::const_folding::order::fold(db, lowered);
                super::const_folding::arithmetic::distance::fold(db, function, lowered);
                super::const_folding::arithmetic::endpoint::fold(db, function, lowered);
                super::const_folding::arithmetic::fusion::fold(db, lowered);
            }
            OptimizationPhase::PackLanes => {
                super::const_folding::arithmetic::lanes::fold(db, function, lowered);
            }
            OptimizationPhase::Cse => {
                cse_with_calls(lowered, Some(db), reusable_binary(db), Some(key_derivations(db)))
            }
            OptimizationPhase::EarlyUnsafePanic => early_unsafe_panic(db, lowered),
            OptimizationPhase::DedupBlocks => dedup_blocks(lowered),
            OptimizationPhase::FuseCastChains => {
                super::const_folding::cast_chains::fold(db, lowered)
            }
            OptimizationPhase::FoldGuardedPops => {
                super::const_folding::guarded_pops::fold(db, lowered)
            }
            OptimizationPhase::FoldUnitSlices => {
                super::const_folding::tail_slices::fold(db, lowered)
            }
            OptimizationPhase::FuseWindowReads => super::const_folding::windows::fold(db, lowered),
            OptimizationPhase::ThreadEnumContinuations => {
                super::enum_continuation::fold(db, lowered)
            }
            OptimizationPhase::OptimizeMatches => optimize_matches(db, lowered),
            OptimizationPhase::OptimizeRemappings => optimize_remappings(lowered),
            OptimizationPhase::Reboxing => apply_reboxing(db, lowered)?,
            OptimizationPhase::ReorderStatements => reorder_statements(db, lowered),
            OptimizationPhase::PruneArithmetic => {
                super::reorder_statements::with_arithmetic(db, lowered, true);
                super::cse::reuse_arithmetic(db, lowered);
            }
            OptimizationPhase::ReorganizeBlocks => reorganize_blocks(lowered),
            OptimizationPhase::ReturnOptimization => return_optimization(db, lowered),
            OptimizationPhase::SplitStructs => split_structs(lowered),
            OptimizationPhase::TrimUnreachable => trim_unreachable(db, lowered),
            OptimizationPhase::TrimUnusedParams => trim_unused_params(db, function, lowered)?,
            OptimizationPhase::NarrowCollections => {
                super::const_folding::collections::fold(db, function, lowered)
            }
            OptimizationPhase::BypassSpanCopy => {
                super::const_folding::span_copy::fold(db, function, lowered)
            }
            OptimizationPhase::VariableForwarding => variable_forwarding(db, lowered),
            OptimizationPhase::LowerImplicits => lower_implicits(db, function, lowered),
            OptimizationPhase::PairLoopIterations => super::unroll::pair(db, function, lowered),
            OptimizationPhase::GasRedeposit => gas_redeposit(db, function, lowered),
            OptimizationPhase::Validate => validate(lowered).unwrap_or_else(|err| {
                panic!(
                    "Failed validation for function {}: {:?}",
                    function.full_path(db),
                    err.to_message()
                )
            }),
            OptimizationPhase::SubStrategy { strategy, iterations } => {
                for _ in 1..*iterations {
                    let before = lowered.clone();
                    strategy.apply(db, function, lowered)?;
                    if *lowered == before {
                        return Ok(());
                    }
                }
                strategy.apply(db, function, lowered)?
            }
        }
        Ok(())
    }
}

define_short_id!(OptimizationStrategyId, OptimizationStrategy<'db>);

/// A strategy is a sequence of optimization phases.
#[derive(Clone, Debug, Eq, Hash, PartialEq, salsa::SalsaValue, HeapSize)]
pub struct OptimizationStrategy<'db>(pub Vec<OptimizationPhase<'db>>);

impl<'db> ApplyOptimization<'db> for [OptimizationPhase<'db>] {
    fn apply(
        &self,
        db: &'db dyn Database,
        function: ConcreteFunctionWithBodyId<'db>,
        lowered: &mut Lowered<'db>,
    ) -> Maybe<()> {
        let fmt = crate::fmt::LoweredFormatter::new(db, &lowered.variables);
        tracing::trace!(
            target: "optimization_dump",
            "({:?})\nInitial:\n{:?}",
            function.debug(db),
            lowered.debug(&fmt)
        );

        for phase in self {
            phase.apply(db, function, lowered)?;
            let fmt = crate::fmt::LoweredFormatter::new(db, &lowered.variables);
            tracing::trace!(
                target: "optimization_dump",
                "({:?})\nAfter {phase:?}:\n{:?}",
                function.debug(db),
                lowered.debug(&fmt)
            );
        }
        Ok(())
    }
}

impl<'db> ApplyOptimization<'db> for OptimizationStrategyId<'db> {
    /// Applies the optimization strategy phase to the lowering.
    ///
    /// Assumes `lowered` is a lowering of `function`.
    fn apply(
        &self,
        db: &'db dyn Database,
        function: ConcreteFunctionWithBodyId<'db>,
        lowered: &mut Lowered<'db>,
    ) -> Maybe<()> {
        self.long(db).0.apply(db, function, lowered)
    }
}

/// Query implementation of [crate::db::LoweringGroup::baseline_optimization_strategy].
#[salsa::tracked(returns(copy))]
pub fn baseline_optimization_strategy<'db>(db: &'db dyn Database) -> OptimizationStrategyId<'db> {
    match db.optimizations() {
        Optimizations::Enabled(_) => {
            OptimizationStrategy(vec![
                // Inlining requires organized blocks. Word fusion preserves that invariant.
                OptimizationPhase::ReorganizeBlocks,
                OptimizationPhase::FuseWordSums,
                OptimizationPhase::ApplyInlining { enable_const_folding: true },
                OptimizationPhase::ReturnOptimization,
                OptimizationPhase::ReorganizeBlocks,
                OptimizationPhase::ReorderStatements,
                OptimizationPhase::BranchInversion,
                OptimizationPhase::ReorderStatements,
                OptimizationPhase::VariableForwarding,
                OptimizationPhase::ReorderStatements,
                OptimizationPhase::ReorganizeBlocks,
                OptimizationPhase::OptimizeMatches,
                OptimizationPhase::ReorderStatements,
                // Must be right before const folding.
                OptimizationPhase::ReorganizeBlocks,
                OptimizationPhase::InlineLocalReader,
                OptimizationPhase::ConstFolding,
                OptimizationPhase::OptimizeMatches,
                OptimizationPhase::SplitStructs,
                OptimizationPhase::ReorganizeBlocks,
                OptimizationPhase::ReorderStatements,
                OptimizationPhase::OptimizeMatches,
                OptimizationPhase::ReorganizeBlocks,
                OptimizationPhase::Reboxing,
                OptimizationPhase::ReorderStatements,
                OptimizationPhase::VariableForwarding,
                OptimizationPhase::ReorderStatements,
                OptimizationPhase::ReorganizeBlocks,
                OptimizationPhase::ElideArrayReads,
                OptimizationPhase::ReuseCastWitnesses,
                OptimizationPhase::CheckedArithmetic,
                // Performing CSE here after blocks are the most contiguous, to reach maximum
                // effect.
                OptimizationPhase::Cse,
                OptimizationPhase::FuseCursorReads,
                OptimizationPhase::ReuseGuards,
                OptimizationPhase::FuseIndexGuards,
                OptimizationPhase::DedupBlocks,
                // Re-run ReturnOptimization to eliminate harmful merges introduced by DedupBlocks.
                OptimizationPhase::ReturnOptimization,
                OptimizationPhase::ReorderStatements,
                OptimizationPhase::ReorganizeBlocks,
                OptimizationPhase::ReuseLinearWitnesses,
                OptimizationPhase::FuseConstraints,
                OptimizationPhase::ThreadEnumContinuations,
            ])
        }
        Optimizations::Disabled => OptimizationStrategy(vec![OptimizationPhase::ApplyInlining {
            enable_const_folding: false,
        }]),
    }
    .intern(db)
}

/// Query implementation of [crate::db::LoweringGroup::final_optimization_strategy].
#[salsa::tracked(returns(copy))]
pub fn final_optimization_strategy<'db>(db: &'db dyn Database) -> OptimizationStrategyId<'db> {
    match db.optimizations() {
        Optimizations::Enabled(_) => {
            OptimizationStrategy(vec![
                // Must be applied first: the unused-parameters analysis runs on the `PostBaseline`
                // lowering (which is why it cannot be part of the baseline strategy), and the
                // trimmed positions refer to its layout, before `LowerImplicits` prepends the
                // implicit parameters.
                OptimizationPhase::TrimUnusedParams,
                OptimizationPhase::NarrowCollections,
                OptimizationPhase::BypassSpanCopy,
                OptimizationPhase::PackLanes,
                // Cleans up the statements producing the trimmed call arguments.
                // A dead upcast can still prove a cancellation during
                // the baseline phases. Erase it only at this point.
                OptimizationPhase::PruneArithmetic,
                OptimizationPhase::FuseWindowReads,
                OptimizationPhase::FoldUnitSlices,
                OptimizationPhase::FoldGuardedPops,
                OptimizationPhase::FuseCastChains,
                OptimizationPhase::GasRedeposit,
                OptimizationPhase::EarlyUnsafePanic,
                // Apply `TrimUnreachable` here to remove unreachable `redeposit_gas` and
                // `unsafe_panic` calls.
                OptimizationPhase::TrimUnreachable,
                OptimizationPhase::LowerImplicits,
                OptimizationPhase::PairLoopIterations,
                OptimizationPhase::ReorganizeBlocks,
            ])
        }
        Optimizations::Disabled => OptimizationStrategy(vec![
            OptimizationPhase::LowerImplicits,
            OptimizationPhase::ReorganizeBlocks,
        ]),
    }
    .intern(db)
}
