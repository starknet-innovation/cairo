#[cfg(test)]
#[path = "cse_test.rs"]
mod test;

use std::iter::zip;

use cairo_lang_semantic::items::constant::ConstValueId;
use cairo_lang_semantic::{ConcreteVariant, TypeId};
use cairo_lang_utils::unordered_hash_map::{Entry, UnorderedHashMap};
use cairo_lang_utils::unordered_hash_set::UnorderedHashSet;
use itertools::Itertools;
use salsa::Database;

use super::config::{KeyDerivations, Scalar};
use super::const_folding::{ReusableOutputs, reusable_outputs};
use crate::ids::FunctionId;
use crate::optimizations::var_renamer::VarRenamer;
use crate::utils::RebuilderEx;
use crate::{BlockEnd, BlockId, Lowered, Statement, VariableArena, VariableId};

/// A key that uniquely identifies a sub-expression that can be eliminated.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ExpressionKey<'db> {
    /// A constant with given value.
    Const(ConstValueId<'db>, bool),
    /// A struct construction with given inputs.
    StructConstruct(TypeId<'db>, Vec<VariableId>),
    /// A member access of a struct.
    StructDestructure(VariableId),
    /// An enum construction with given variant and input.
    EnumConstruct(ConcreteVariant<'db>, VariableId),
    /// A snapshot operation with given input.
    Snapshot(VariableId),
    /// A desnap operation with given input.
    Desnap(VariableId),
    /// Ordered key derivation before implicit builtin threading.
    Derivation(FunctionId<'db>, VariableId, Option<VariableId>),
    /// Include the full concrete identity, including bounded integer types.
    MultiResult(FunctionId<'db>, [VariableId; 2]),
    /// A pure function call with given function and inputs.
    PureCall(Scalar<'db>, [VariableId; 2]),
}

fn scalar_key(op: Scalar<'_>, mut args: [VariableId; 2]) -> ExpressionKey<'_> {
    if op.commutative && args[0].index() > args[1].index() {
        args.swap(0, 1);
    }
    ExpressionKey::PureCall(op, args)
}

/// Context for the CSE optimization pass.
struct CseContext<'db> {
    /// Maps expression keys to the variable that holds the result of that expression in the
    /// current block.
    expression_map: UnorderedHashMap<ExpressionKey<'db>, Vec<VariableId>>,
    /// Maps variables to their replacement (for variables that have been eliminated).
    var_replacements: UnorderedHashMap<VariableId, VariableId>,
    /// A mapping from new non-snapshot variables after taking snapshot, to the original variable
    /// the snapshot was taken from. Used to canonicalize the variable after taking snapshot.
    /// Separate from `var_replacements` to avoid breaking SSA, as this is added for non-removed
    /// statements as well.
    snapshot_remappings: UnorderedHashMap<VariableId, VariableId>,
    /// Reverse index for transporting the value of an expression along a goto.
    scalars: UnorderedHashMap<VariableId, (Scalar<'db>, [VariableId; 2])>,
    /// Restrict reuse to address-keyed paths. Extending the live range of
    /// an integer-indexed vector's base can increase branch balancing costs.
    addresses: UnorderedHashSet<VariableId>,
    paths: UnorderedHashSet<VariableId>,
    /// Arena.
    variables: &'db VariableArena<'db>,
}

impl<'db> CseContext<'db> {
    fn new(variables: &'db VariableArena<'db>) -> Self {
        Self {
            expression_map: UnorderedHashMap::default(),
            var_replacements: UnorderedHashMap::default(),
            snapshot_remappings: UnorderedHashMap::default(),
            scalars: Default::default(),
            addresses: Default::default(),
            paths: Default::default(),
            variables,
        }
    }

    /// Processes a statement and returns if it should be eliminated.
    fn process_statement(
        &mut self,
        stmt: &Statement<'db>,
        db: Option<&'db dyn Database>,
        reusable: &[Scalar<'db>],
        derivations: Option<&KeyDerivations<'db>>,
    ) -> bool {
        let outputs = stmt.outputs();
        if outputs.iter().any(|output| self.variables[*output].info.copyable.is_err())
            || stmt
                .inputs()
                .iter()
                .any(|input| self.variables[input.var_id].info.droppable.is_err())
        {
            return false;
        }
        // Check if this statement can be eliminated
        let key = match stmt {
            Statement::Const(c) => ExpressionKey::Const(c.value, c.boxed),
            Statement::StructConstruct(s) => ExpressionKey::StructConstruct(
                self.variables[s.output].ty,
                s.inputs.iter().map(|usage| self.resolve_var(usage.var_id)).collect(),
            ),
            Statement::StructDestructure(s) => {
                ExpressionKey::StructDestructure(self.resolve_var(s.input.var_id))
            }
            Statement::EnumConstruct(s) => {
                ExpressionKey::EnumConstruct(s.variant, self.resolve_var(s.input.var_id))
            }
            Statement::Snapshot(s) => {
                self.snapshot_remappings.insert(s.original(), s.input.var_id);
                ExpressionKey::Snapshot(self.resolve_var(s.input.var_id))
            }
            Statement::Desnap(s) => ExpressionKey::Desnap(self.resolve_var(s.input.var_id)),
            Statement::Call(s)
                if !s.with_coupon
                    && !s.is_specialization_base_call
                    && outputs.len() == 1
                    && let Some(keys) = derivations
                    && (s.function == keys.address
                        || s.function == keys.hash
                        || s.function == keys.reduce) =>
            {
                match s.inputs.as_slice() {
                    [a] if s.function == keys.address => {
                        self.addresses.insert(outputs[0]);
                        ExpressionKey::Derivation(s.function, self.resolve_var(a.var_id), None)
                    }
                    [a, b]
                        if s.function == keys.hash
                            && self.addresses.contains(&self.resolve_var(b.var_id)) =>
                    {
                        self.paths.insert(outputs[0]);
                        ExpressionKey::Derivation(
                            s.function,
                            self.resolve_var(a.var_id),
                            Some(self.resolve_var(b.var_id)),
                        )
                    }
                    [a] if s.function == keys.reduce
                        && self.paths.contains(&self.resolve_var(a.var_id)) =>
                    {
                        ExpressionKey::Derivation(s.function, self.resolve_var(a.var_id), None)
                    }
                    _ => return false,
                }
            }
            Statement::Call(s) if let Some(op) = db.and_then(|db| reusable_outputs(db, s)) => {
                let mut args = [0, 1].map(|i| self.resolve_var(s.inputs[i].var_id));
                if matches!(op, ReusableOutputs::Bitwise) && args[0].index() > args[1].index() {
                    args.swap(0, 1);
                }
                ExpressionKey::MultiResult(s.function, args)
            }
            Statement::Call(s) => {
                let Some(op) = Scalar::classify(s, reusable) else { return false };
                let args = [0, 1].map(|i| self.resolve_var(s.inputs[i].var_id));
                self.scalars.insert(s.outputs[0], (op, args));
                scalar_key(op, args)
            }
            _ => return false, // Not optimizable
        };
        match self.expression_map.entry(key) {
            Entry::Vacant(entry) => {
                entry.insert(outputs.to_vec());
                false
            }
            Entry::Occupied(entry) => {
                self.var_replacements
                    .extend(zip(outputs.iter().copied(), entry.get().iter().copied()));
                true
            }
        }
    }

    /// Express branch-local scalar results in the destination's SSA names.
    /// Intersection at the join below retains only facts true on every edge.
    fn translate_edge(&mut self, edge: &crate::VarRemapping<'db>) {
        if edge.is_empty() || self.scalars.is_empty() {
            return;
        }
        let mut names = UnorderedHashMap::<VariableId, VariableId>::default();
        for (dst, src) in edge.iter() {
            names.insert(self.resolve_var(src.var_id), *dst);
        }
        for (dst, src) in edge.iter() {
            let Some(&(op, args)) = self.scalars.get(&self.resolve_var(src.var_id)) else {
                continue;
            };
            let mapped = args.map(|v| names.get(&v).copied().unwrap_or(v));
            self.expression_map.insert(scalar_key(op, mapped), vec![*dst]);
        }
    }

    /// Resolves a variable through the replacement chain.
    fn resolve_var(&self, var: VariableId) -> VariableId {
        match self.var_replacements.get(&var).or_else(|| self.snapshot_remappings.get(&var)) {
            Some(&replacement) => self.resolve_var(replacement),
            None => var,
        }
    }
}

/// Performs common sub-expression elimination on the lowered program.
/// This optimization identifies identical expressions and replaces redundant computations
/// with references to the first computed result.
///
/// Blocks must be ordered topologically for the execution to be valid.
pub fn cse<'db>(lowered: &mut Lowered<'db>) {
    cse_with_calls(lowered, None, &[], None);
}

pub(super) fn cse_with_calls<'db>(
    lowered: &mut Lowered<'db>,
    db: Option<&'db dyn Database>,
    reusable: &[Scalar<'db>],
    derivations: Option<&KeyDerivations<'db>>,
) {
    if lowered.blocks.is_empty() {
        return;
    }
    let mut ctx = CseContext::new(&lowered.variables);
    let mut block_expression_map = UnorderedHashMap::<BlockId, _>::default();
    block_expression_map.insert(BlockId::root(), Default::default());
    for block_id in (0..lowered.blocks.len()).map(BlockId) {
        let block = &mut lowered.blocks[block_id];
        ctx.expression_map = block_expression_map
            .remove(&block_id)
            .unwrap_or_else(|| panic!("{block_id:?} expressions were not prepared"));
        block.statements.retain(|stmt| !ctx.process_statement(stmt, db, reusable, derivations));
        match &block.end {
            // No following blocks, no need to propagate expressions.
            BlockEnd::NotSet | BlockEnd::Return(..) | BlockEnd::Panic(..) => {}
            BlockEnd::Match { info } => {
                // Propagating expressions to all match arms.
                for arm in info.arms() {
                    let next = arm.block_id;
                    assert!(
                        block_expression_map.insert(next, ctx.expression_map.clone()).is_none(),
                        "{next:?} was previously propagated - should not happen on match arms.",
                    );
                }
            }
            BlockEnd::Goto(block_id, remapping) => {
                ctx.translate_edge(remapping);
                match block_expression_map.entry(*block_id) {
                    Entry::Vacant(entry) => {
                        // First time meeting this block, propagate expressions.
                        entry.insert(std::mem::take(&mut ctx.expression_map));
                    }
                    Entry::Occupied(mut entry) => {
                        let e = std::mem::take(entry.get_mut());
                        // Merge expressions from different `BlockEnd::Goto`s to assure we only
                        // leave values known by all leading blocks.
                        entry.insert(e.filter(|k, v| {
                            if let Some(new_val) = ctx.expression_map.remove(k) {
                                new_val == *v
                            } else {
                                false
                            }
                        }));
                    }
                }
            }
        }
    }
    assert!(
        block_expression_map.is_empty(),
        "Some blocks were not processed: [{}]",
        block_expression_map
            .iter_sorted_by_key(|(k, _)| k.0)
            .format_with(", ", |(k, _), f| f(&format_args!("{k:?}")))
    );
    let CseContext { var_replacements: renamed_vars, .. } = ctx;
    let mut renamer = VarRenamer { renamed_vars };
    for block in lowered.blocks.iter_mut() {
        *block = renamer.rebuild_block(block);
    }
}

/// Price a bounded binary instruction as consuming materialized
/// operands here. An upcast or tuple constructor can pass a deferred
/// expression all the way to the return stack. Duplicating the variable
/// instead forces a temporary followed by copies into the same cells.
///
/// Run after dead arithmetic is pruned. Otherwise a discarded consumer
/// can make a deferred expression look worth sharing. Candidates are
/// block-local. Only the SSA substitutions survive the block boundary.
pub(super) fn reuse_arithmetic<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let mut calls = Vec::new();
    let mut available = UnorderedHashMap::<_, _>::default();
    let mut operands = UnorderedHashSet::<VariableId>::default();
    let mut renamed_vars = UnorderedHashMap::<VariableId, VariableId>::default();
    for block in lowered.blocks.iter_mut() {
        // Two definitions and a consumer, in either order of use.
        if block.statements.len() < 3 {
            continue;
        }
        calls.clear();
        operands.clear();
        for stmt in &block.statements {
            let Statement::Call(call) = stmt else { continue };
            let [a, b] = call.inputs.as_slice() else { continue };
            if !super::const_folding::total_integer(db, call)
                || lowered.variables[call.outputs[0]].info.copyable.is_err()
                || call.inputs.iter().any(|v| lowered.variables[v.var_id].info.droppable.is_err())
            {
                continue;
            }
            let args = [a.var_id, b.var_id];
            calls.push((call.function, args, call.outputs[0]));
            operands.extend(args);
        }
        if calls.len() < 3 {
            continue;
        }
        available.clear();
        let before = renamed_vars.len();
        for &(function, inputs, output) in &calls {
            // Representatives are retained definitions. Each substitution
            // thus maps directly to its final representative.
            let args = inputs.map(|v| renamed_vars.get(&v).copied().unwrap_or(v));
            let key = (function, args);
            if let Some(&prior) = available.get(&key)
                && (operands.contains(&prior) || operands.contains(&output))
            {
                renamed_vars.insert(output, prior);
                operands.insert(prior);
            } else {
                available.insert(key, output);
            }
        }
        if before != renamed_vars.len() {
            block.statements.retain(|stmt| {
                !matches!(stmt, Statement::Call(call)
                    if matches!(call.outputs.as_slice(), [output] if renamed_vars.contains_key(output)))
            });
        }
    }
    if !renamed_vars.is_empty() {
        let mut renamer = VarRenamer { renamed_vars };
        for block in lowered.blocks.iter_mut() {
            *block = renamer.rebuild_block(block);
        }
    }
}
