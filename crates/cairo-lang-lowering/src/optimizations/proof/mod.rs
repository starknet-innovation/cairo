//! Pure planning and validation for rewrites of checked integer operations.
//! No SSA allocation or graph edits until a plan passes validation.
mod arithmetic;
mod cost;

pub(super) use arithmetic::{Interval, Operation, select};
pub(super) use cost::Target;
