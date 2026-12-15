/// Macro for debug logging with "optimization" target.
#[allow(unused)]
macro_rules! debug {
    ($($arg:tt)*) => {
        tracing::debug!(target: "optimization", $($arg)*)
    };
}

/// Macro for trace logging with "optimization" target.
#[allow(unused)]
macro_rules! trace {
    ($($arg:tt)*) => {
        tracing::trace!(target: "optimization", $($arg)*)
    };
}

pub mod branch_inversion;
pub mod config;
pub mod const_folding;
pub(crate) use const_folding::arithmetic::fusion::indexed::advance;
pub(crate) use const_folding::arithmetic::fusion::words::transfers;
pub mod cse;
pub mod dedup_blocks;
pub mod early_unsafe_panic;
mod enum_continuation;
mod field_factor;
pub mod gas_redeposit;
mod loop_invariant;
pub mod match_optimizer;
mod proof;
pub use proof::OptimizationTarget;
pub mod reboxing;
pub mod remappings;
pub mod reorder_statements;
pub mod return_optimization;
pub mod scrub_units;
pub mod split_structs;
pub mod strategy;
pub mod trim_unreachable;
pub mod trim_unused_params;
pub(crate) mod unroll;
pub mod validate;
pub mod var_renamer;
pub mod variable_forwarding;
