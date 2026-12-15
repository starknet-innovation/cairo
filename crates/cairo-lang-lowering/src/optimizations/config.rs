use cairo_lang_defs::ids::ExternFunctionId;
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_utils::unordered_hash_set::UnorderedHashSet;
use itertools::chain;
use salsa::Database;

use crate::db::LoweringGroup;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::utils::InliningStrategy;

/// A configuration that controls occurrences of optimizations and their behavior.
#[derive(Debug, Eq, PartialEq, Clone)]
pub enum Optimizations {
    Disabled,
    Enabled(OptimizationConfig),
}

/// Maximum number of iterations charged together in a compiler-generated loop.
/// Grouping may increase the minimum gas for short inputs even when total
/// execution costs decrease. It also changes observable gas and class hashes.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum LoopMetering {
    #[default]
    Single,
    Pair,
    Quad,
}

/// A configuration struct that controls the behavior of the optimization passes.
#[derive(Default, Debug, Eq, PartialEq, Clone)]
pub struct OptimizationConfig {
    pub(crate) loop_metering: LoopMetering,
    /// Allow eliminating all automatic withdrawals of a proved identity copy.
    pub(crate) unmetered_identity_copy_elision: bool,
    /// A list of functions that can be moved during the reorder_statements optimization.
    pub(crate) moveable_functions: Vec<String>,
    /// Determines whether inlining is disabled.
    pub(crate) inlining_strategy: InliningStrategy,
    /// Should const folding be skipped.
    pub(crate) skip_const_folding: bool,
    /// Keep a single wide representation when comparing whole-program sizes.
    pub(crate) skip_parameter_ranges: bool,
}

impl OptimizationConfig {
    pub fn with_skip_const_folding(mut self, skip_const_folding: bool) -> Self {
        self.skip_const_folding = skip_const_folding;
        self
    }
}

impl Optimizations {
    /// Permit bounded groups of tail iterations before automatic gas insertion.
    /// Leave this at its default if code observes or depends on exact gas.
    pub fn with_loop_metering(mut self, metering: LoopMetering) -> Self {
        if let Self::Enabled(config) = &mut self {
            config.loop_metering = metering;
        }
        self
    }

    /// Permit removing a non-escaping identity copy together with its gas withdrawals.
    ///
    /// Requires sufficient gas and programs that do not depend on the remaining gas.
    /// This may change out-of-gas behavior, observable gas and class hashes.
    /// Bounded loop metering alone does not authorize this transformation.
    pub fn with_unmetered_identity_copy_elision(mut self, allow: bool) -> Self {
        if let Self::Enabled(config) = &mut self {
            config.unmetered_identity_copy_elision = allow;
        }
        self
    }

    pub(crate) fn unmetered_identity_copy_elision(&self) -> bool {
        matches!(self, Self::Enabled(c) if c.unmetered_identity_copy_elision)
    }

    /// Disable only unsigned runtime parameter specialization. Constant
    /// specialization, inlining and the local arithmetic passes are unchanged.
    pub fn without_parameter_ranges(mut self) -> Self {
        if let Self::Enabled(config) = &mut self {
            config.skip_parameter_ranges = true;
        }
        self
    }

    pub(crate) fn parameter_ranges(&self) -> bool {
        matches!(self, Self::Enabled(c) if !c.skip_parameter_ranges)
    }

    /// Returns enabled optimization with the list of moveable functions set to a default set and
    /// `inlining_strategy` set to the passed value.
    pub fn enabled_with_default_movable_functions(inlining_strategy: InliningStrategy) -> Self {
        Self::Enabled(OptimizationConfig {
            moveable_functions: default_moveable_functions(),
            inlining_strategy,
            skip_const_folding: false,
            skip_parameter_ranges: false,
            loop_metering: LoopMetering::Single,
            unmetered_identity_copy_elision: false,
        })
    }

    /// Returns enabled optimization with the list of moveable functions set to a minimal set.
    /// Useful for testing.
    pub fn enabled_with_minimal_movable_functions() -> Self {
        Self::Enabled(OptimizationConfig {
            moveable_functions: vec!["felt252_sub".to_string()],
            inlining_strategy: Default::default(),
            skip_const_folding: false,
            skip_parameter_ranges: false,
            loop_metering: LoopMetering::Single,
            unmetered_identity_copy_elision: false,
        })
    }

    /// A slice of function names that can be moved during the reorder_statements optimization.
    /// If `self` is [`Optimizations::Disabled`] returns an empty slice.
    pub fn moveable_functions(&self) -> &[String] {
        if let Self::Enabled(config) = self { &config.moveable_functions } else { &[] }
    }

    /// Inlining strategy that should be used.
    /// If `self` is [`Optimizations::Disabled`] returns [`InliningStrategy::Avoid`].
    pub fn inlining_strategy(&self) -> InliningStrategy {
        if let Self::Enabled(config) = self {
            config.inlining_strategy
        } else {
            InliningStrategy::Avoid
        }
    }

    /// Whether to skip const folding. If `self` is [`Optimizations::Disabled`] returns `true`.
    pub fn skip_const_folding(&self) -> bool {
        if let Self::Enabled(config) = self { config.skip_const_folding } else { true }
    }
}

#[salsa::tracked(returns(ref))]
pub fn priv_movable_function_ids<'db>(
    db: &'db dyn Database,
) -> UnorderedHashSet<ExternFunctionId<'db>> {
    db.optimizations()
        .moveable_functions()
        .iter()
        .map(|name: &String| {
            let mut path_iter = name.split("::");

            let mut module = ModuleHelper::core(db);

            let mut next = path_iter.next();
            while let Some(path_item) = next {
                next = path_iter.next();
                if next.is_some() {
                    module = module.submodule(path_item);
                    continue;
                }
                return module.extern_function_id(path_item);
            }

            panic!("Got empty string as movable_function");
        })
        .collect()
}

const WIDE_PRODUCTS: [&str; 8] = [
    "i8_wide_mul",
    "i16_wide_mul",
    "i32_wide_mul",
    "i64_wide_mul",
    "u8_wide_mul",
    "u16_wide_mul",
    "u32_wide_mul",
    "u64_wide_mul",
];

/// The default list of function names that can be moved during the reorder_statements optimization.
fn default_moveable_functions() -> Vec<String> {
    let mut moveable_functions: Vec<String> = chain!(
        ["bool_not_impl"],
        ["felt252_add", "felt252_sub", "felt252_mul", "felt252_div"],
        ["array::array_new", "array::array_append"],
        ["box::box_forward_snapshot"],
    )
    .map(|s| s.to_string())
    .collect();

    for name in WIDE_PRODUCTS {
        moveable_functions.push(format!("integer::{name}"));
    }
    moveable_functions
}

/// The only eligible operations are binary, total and free of observable effects.
/// Operand order is significant unless commutativity is separately established.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub(super) struct Scalar<'db> {
    pub function: FunctionId<'db>,
    pub commutative: bool,
}

impl<'db> Scalar<'db> {
    pub fn classify(call: &crate::StatementCall<'db>, policy: &[Self]) -> Option<Self> {
        if call.with_coupon
            || call.is_specialization_base_call
            || call.inputs.len() != 2
            || call.outputs.len() != 1
        {
            return None;
        }
        policy.iter().find(|op| op.function == call.function).copied()
    }
}

/// Reuse requires a stronger guarantee than motion: a total deterministic scalar
/// result with no resource, memory or syscall effects. Resolve core functions by
/// identity and respect the same motion policy used by statement reordering.
#[salsa::tracked(returns(ref))]
pub(super) fn reusable_scalars<'db>(db: &'db dyn Database) -> Vec<Scalar<'db>> {
    let core = ModuleHelper::core(db);
    let movable = db.priv_movable_function_ids();
    ["felt252_add", "felt252_mul", "felt252_sub"]
        .into_iter()
        .filter(|name| movable.contains(&core.extern_function_id(name)))
        .map(|name| Scalar {
            function: core.function_id(name, vec![]).lowered(db),
            commutative: name != "felt252_sub",
        })
        .collect()
}

/// Reuse permits different operand and result types. Loop argument substitution
/// still uses only the homogeneous subset in `reusable_scalars`. For division the
/// input is already NonZero: the operation that established this is never reused.
#[salsa::tracked(returns(ref))]
pub(super) fn reusable_binary<'db>(db: &'db dyn Database) -> Vec<Scalar<'db>> {
    let mut policy = reusable_scalars(db).clone();
    let core = ModuleHelper::core(db);
    let movable = db.priv_movable_function_ids();
    if movable.contains(&core.extern_function_id("felt252_div")) {
        policy.push(Scalar {
            function: core.function_id("felt252_div", vec![]).lowered(db),
            commutative: false,
        });
    }
    let integer = core.submodule("integer");
    for name in WIDE_PRODUCTS {
        if movable.contains(&integer.extern_function_id(name)) {
            policy.push(Scalar {
                function: integer.function_id(name, vec![]).lowered(db),
                commutative: true,
            });
        }
    }
    policy
}

/// Value computations used by storage paths. These have no access to
/// storage. Some consume proof builtins, so this is a separate policy
/// from motion and speculation. Only reuse an already computed value.
#[derive(Clone, Copy, Debug, Eq, PartialEq, salsa::SalsaValue)]
pub(super) struct KeyDerivations<'db> {
    pub hash: FunctionId<'db>,
    pub address: FunctionId<'db>,
    pub reduce: FunctionId<'db>,
}

#[salsa::tracked(returns(ref))]
pub(super) fn key_derivations<'db>(db: &'db dyn Database) -> KeyDerivations<'db> {
    let core = ModuleHelper::core(db);
    let starknet = core.submodule("starknet");
    KeyDerivations {
        hash: core.submodule("pedersen").function_id("pedersen", vec![]).lowered(db),
        address: starknet
            .submodule("contract_address")
            .function_id("contract_address_to_felt252", vec![])
            .lowered(db),
        reduce: starknet
            .submodule("storage_access")
            .function_id("storage_base_address_from_felt252", vec![])
            .lowered(db),
    }
}
