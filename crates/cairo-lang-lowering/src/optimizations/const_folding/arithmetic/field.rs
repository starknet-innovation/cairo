//! Recover unsigned expressions embedded in felt252 arithmetic. A field
//! value alone has no unsigned provenance. Only demand a plan at a
//! conversion, and keep the field result for every other consumer.
use cairo_lang_semantic::GenericArgumentId;
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;

use super::{ConstFoldingContext, Demand, Operation, Target, merge};
use crate::blocks::Blocks;
use crate::ids::SemanticFunctionIdEx;
use crate::{BlockEnd, MatchExternInfo, Statement, StatementCall, VariableId};

#[derive(Default)]
pub(super) struct Fields<'db> {
    plans: UnorderedHashMap<VariableId, (VariableId, Vec<Statement<'db>>)>,
}

impl<'db> Fields<'db> {
    pub(super) fn plan(
        &mut self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        call: &StatementCall<'db>,
        demand: &mut Demand,
        signed: Option<&mut super::signed::Witnesses<'db>>,
    ) -> Option<()> {
        if let Some((out, narrow, code)) = super::returns::plan(ctx, call, signed) {
            self.plans.insert(out, (narrow, code));
            return Some(());
        }
        let [a, b] = call.inputs.as_slice() else { return None };
        let &[out] = call.outputs.as_slice() else { return None };
        if call.with_coupon
            || call.is_specialization_base_call
            || ctx.variables[out].ty != ctx.felt252
            || !call.inputs.iter().any(|arg| ctx.widened_from.contains_key(&arg.var_id))
        {
            return None;
        }
        let (id, args) = call.function.get_extern(ctx.db)?;
        if !args.is_empty() {
            return None;
        }
        let op = if id == ctx.felt_add {
            Operation::Add
        } else if id == ctx.felt_sub {
            Operation::Sub
        } else if id == ctx.felt_mul {
            Operation::Mul
        } else {
            return None;
        };
        // A successful emit certifies both operands and the full result
        // in [0, 2^128). No field reduction can change these operations.
        let mut code = Vec::new();
        let narrow = ctx.emit(op, [*a, *b], out, u128::MAX, call.location, &mut code)?;
        for input in code.iter().flat_map(Statement::inputs) {
            if input.var_id != narrow.var_id {
                demand.link(narrow.var_id, input.var_id);
            }
        }
        self.plans.insert(out, (narrow.var_id, code));
        Some(())
    }

    pub(super) fn finish(mut self, blocks: &mut Blocks<'db>, needed: &[bool]) {
        if self.plans.is_empty() {
            return;
        }
        for block in blocks.iter_mut() {
            if !block.statements.iter().any(|stmt| {
                let Statement::Call(call) = stmt else { return false };
                let Some(&out) = call.outputs.last() else { return false };
                self.plans.get(&out).is_some_and(|(value, _)| needed[value.index()])
            }) {
                continue;
            }
            let old = std::mem::take(&mut block.statements);
            for stmt in old {
                if let Statement::Call(call) = &stmt
                    && let Some(&out) = call.outputs.last()
                    && let Some((value, code)) = self.plans.remove(&out)
                    && needed[value.index()]
                {
                    block.statements.extend(code);
                } else {
                    block.statements.push(stmt);
                }
            }
        }
    }
}

/// Consume evidence at either an unsigned Option conversion or the
/// Narrow/Wide split. Partial Option casts keep both original edges.
pub(super) fn convert<'db>(
    ctx: &mut ConstFoldingContext<'db, '_>,
    info: &MatchExternInfo<'db>,
    statements: &mut Vec<Statement<'db>>,
) -> Option<BlockEnd<'db>> {
    let [arg] = info.inputs.as_slice() else { return None };
    let [ok, err] = info.arms.as_slice() else { return None };
    let &[dest] = ok.var_ids.as_slice() else { return None };
    if ctx.variables[arg.var_id].ty != ctx.felt252 {
        return None;
    }
    let db = ctx.db;
    let (id, _) = info.function.get_extern(db)?;
    let ty = ctx.variables[dest].ty;
    let split = id == ctx.u128s_from_felt252;
    if split {
        if ty != ctx.u128 || err.var_ids.len() != 2 {
            return None;
        }
    } else if ctx.downcast_fns.get(&id) != Some(&false) || !err.var_ids.is_empty() {
        return None;
    }
    let source = *ctx.widened_from.get(&arg.var_id)?;
    let from = ctx.variables[source.var_id].ty;
    let input = ctx.unsigned_interval(from)?;
    let output = ctx.unsigned_interval(ty)?;
    if output.lo != 0 || input.lo > output.hi {
        return None;
    }
    if input.hi <= output.hi {
        statements.push(merge::upcast(ctx, source, ty, dest));
        ctx.widened_from.insert(dest, source);
        return Some(BlockEnd::Goto(ok.block_id, Default::default()));
    }
    if split || !Target::get(db).downcast {
        return None;
    }
    let mut cast = info.clone();
    let args = [from, ty].map(GenericArgumentId::Type).to_vec();
    cast.function = db.core_info().downcast_fn.concretize(db, args).lowered(db);
    cast.inputs = vec![source];
    Some(BlockEnd::Match { info: crate::MatchInfo::Extern(cast) })
}
