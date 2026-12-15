//! Hoist a total scalar expression into calls of a compiler-generated loop.
//! Reuse one invariant argument's slot to avoid extending the recursive signature.
use cairo_lang_diagnostics::Maybe;
use salsa::Database;

use super::config::{Scalar, reusable_scalars};
use super::const_folding::arithmetic::fusion::indexed;
use super::var_renamer::VarRenamer;
use crate::analysis::UseLocation;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{
    ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, GeneratedFunction,
    GeneratedFunctionKey,
};
use crate::utils::RebuilderEx;
use crate::{BlockId, Lowered, LoweringStage, Statement, StatementCall, VarUsage};

#[derive(Clone, Copy, Debug, Eq, PartialEq, salsa::SalsaValue)]
struct Invariant<'db> {
    op: Scalar<'db>,
    args: [usize; 2],
    slot: usize,
    redundant: Option<usize>,
    block: usize,
    index: usize,
}

pub(super) fn is_loop(db: &dyn Database, f: ConcreteFunctionWithBodyId<'_>) -> bool {
    matches!(
        f.long(db),
        ConcreteFunctionWithBodyLongId::Generated(GeneratedFunction {
            key: GeneratedFunctionKey::Loop(_),
            ..
        })
    )
}

/// Both the caller and the callee consult the same pre-trimming body. Require
/// unchanged operands on *all* recursive calls, even those reached via continue.
#[salsa::tracked(returns(copy))]
fn plan<'db>(db: &'db dyn Database, f: ConcreteFunctionWithBodyId<'db>) -> Option<Invariant<'db>> {
    let body = db.lowered_body(f, LoweringStage::PostBaseline).ok()?;
    let policy = reusable_scalars(db);
    let mut back_edges = vec![];
    let mut candidates = vec![];
    for (block, b) in body.blocks.iter() {
        for (index, stmt) in b.statements.iter().enumerate() {
            let Statement::Call(call) = stmt else { continue };
            if call.function.body(db).ok()? == Some(f) {
                back_edges.push(((block, index), call));
            } else if let Some(op) = Scalar::classify(call, policy) {
                candidates.push((block, index, call, op));
            }
        }
    }
    if back_edges.is_empty() || candidates.is_empty() {
        return None;
    }
    let uses = UseSites::analyze(body);
    for (block, index, call, op) in candidates {
        let [Some(a), Some(b)] =
            [0, 1].map(|i| body.parameters.iter().position(|v| *v == call.inputs[i].var_id))
        else {
            continue;
        };
        let args = [a, b];
        if !back_edges.iter().all(|(_, edge)| {
            args.iter()
                .all(|&pos| edge.inputs.get(pos).map(|v| v.var_id) == Some(body.parameters[pos]))
        }) {
            continue;
        }
        // Only the expression and passthrough at the original position may
        // consume a replaced argument. Another use would observe a new value.
        let exclusive = |slot: usize| {
            uses.use_locs(body.parameters[slot]).all(|(loc, n)| match loc {
                UseLocation::Statement(at) => {
                    at == (block, index)
                        || (n == 1 && back_edges.iter().any(|(edge, _)| *edge == at))
                }
                _ => false,
            })
        };
        let (slot, redundant) = match (exclusive(a), exclusive(b)) {
            (true, true) => (a, (a != b).then_some(b)),
            (true, false) => (a, None),
            (false, true) => (b, None),
            _ => continue,
        };
        return Some(Invariant { op, args, slot, redundant, block: block.0, index });
    }
    None
}

/// A post-trimming redirect must not pass hoisted values into a clone
/// of the original graph. Signatures can agree even when a scalar slot
/// has changed meaning without a redundant argument being removed.
pub(super) fn changes_inputs<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
) -> bool {
    is_loop(db, f) && (plan(db, f).is_some() || indexed::proposed(db, f).is_some())
}

/// If both operands were solely used to compute the invariant, the second
/// slot can disappear entirely. Trimming coordinates all signature edits.
pub(super) fn redundant_parameter(
    db: &dyn Database,
    f: ConcreteFunctionWithBodyId<'_>,
) -> Option<usize> {
    if !is_loop(db, f) {
        return None;
    }
    plan(db, f)?.redundant
}

/// Apply once immediately before trimming. Choose an invariant expression
/// or bounded indexed accumulators on both sides of the private call.
/// Both transformations use the PostBaseline parameter list.
pub(super) fn hoist<'db>(
    db: &'db dyn Database,
    function: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) -> Maybe<()> {
    if is_loop(db, function)
        && let Some(p) = plan(db, function)
    {
        let original = lowered.blocks[BlockId(p.block)].statements.remove(p.index);
        let output = original.outputs()[0];
        let mut rename = VarRenamer::default();
        rename.renamed_vars.insert(output, lowered.parameters[p.slot]);
        for block in lowered.blocks.iter_mut() {
            *block = rename.rebuild_block(block);
        }
    } else if is_loop(db, function)
        && let Some((_, body)) = indexed::proposed(db, function)
    {
        *lowered = body.clone();
    }
    for block in lowered.blocks.iter_mut() {
        let mut entries = vec![];
        for (i, stmt) in block.statements.iter_mut().enumerate() {
            let Statement::Call(call) = stmt else { continue };
            let Some(callee) = call.function.body(db)? else { continue };
            if callee == function || !is_loop(db, callee) {
                continue;
            }
            let Some(p) = plan(db, callee) else {
                if let Some((slots, _)) = indexed::proposed(db, callee) {
                    for &slot in slots {
                        entries.push((
                            i,
                            indexed::enter(db, &mut lowered.variables, &mut call.inputs[slot]),
                        ));
                    }
                }
                continue;
            };
            let location = call.location;
            let inputs = p.args.map(|pos| call.inputs[pos]).to_vec();
            let mut var = lowered.variables[call.inputs[p.slot].var_id].clone();
            var.location = location;
            let var_id = lowered.variables.alloc(var);
            entries.push((
                i,
                Statement::Call(StatementCall {
                    function: p.op.function,
                    inputs,
                    outputs: vec![var_id],
                    location,
                    with_coupon: false,
                    is_specialization_base_call: false,
                }),
            ));
            call.inputs[p.slot] = VarUsage { var_id, location };
        }
        for (i, computation) in entries.into_iter().rev() {
            block.statements.insert(i, computation);
        }
    }
    Ok(())
}

#[cfg(test)]
mod test {
    use cairo_lang_test_utils::parse_test_file::TestRunnerResult;
    use cairo_lang_utils::ordered_hash_map::OrderedHashMap;

    use crate::LoweringStage;
    use crate::optimizations::strategy::OptimizationPhase;
    use crate::test_runner::run_lowering_phases_test;

    cairo_lang_test_utils::test_file_test!(
        loop_invariant,
        "src/optimizations/test_data",
        { loop_invariant: "loop_invariant", },
        test_loop_invariant
    );

    fn test_loop_invariant(
        inputs: &OrderedHashMap<String, String>,
        _args: &OrderedHashMap<String, String>,
    ) -> TestRunnerResult {
        run_lowering_phases_test(
            inputs,
            LoweringStage::PostBaseline,
            &[],
            &[OptimizationPhase::TrimUnusedParams, OptimizationPhase::Validate],
        )
    }
}
