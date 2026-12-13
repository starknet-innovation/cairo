//! Pure planning and validation for rewrites of checked integer operations.
//! No SSA allocation or graph edits until a plan passes validation.
mod arithmetic;
pub(crate) mod correlated;
mod cost;

pub(super) use arithmetic::{Interval, Operation, select, valid};
pub use cost::OptimizationTarget;
pub(super) use cost::OptimizationTarget as Target;
pub(crate) mod schedule;
mod signed;
pub(super) use signed::Signed;
