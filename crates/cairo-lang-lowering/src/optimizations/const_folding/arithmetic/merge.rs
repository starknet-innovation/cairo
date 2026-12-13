//! Transport unsigned witnesses across goto edges. A pending join is a virtual
//! SSA definition until a successful rewrite actually uses its narrower type.
//! No executable statements are emitted for undemanded joins.
use cairo_lang_semantic::corelib::{CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::{GenericArgumentId, TypeId};
use cairo_lang_utils::Intern;

use super::{ConstFoldingContext, Interval, Operand};
use crate::blocks::Blocks;
use crate::ids::SemanticFunctionIdEx;
use crate::{
    BlockEnd, BlockId, Statement, StatementCall, StatementConst, VarUsage, Variable, VariableId,
};

struct Plan<'db> {
    block: BlockId,
    wide: VariableId,
    narrow: VarUsage<'db>,
    edges: Vec<(BlockId, Operand<'db>)>,
}

/// Discover incoming edges before changing any terminators. The only graph
/// change during planning deletes match arms. An incoming match or back edge
/// invalidates the entire join, regardless of the other incoming gotos.
pub(super) struct Merges<'db> {
    preds: Vec<Option<Vec<BlockId>>>,
    plans: Vec<Plan<'db>>,
}

impl<'db> Merges<'db> {
    pub(super) fn new(blocks: &Blocks<'db>) -> Self {
        let mut preds = vec![Some(Vec::new()); blocks.len()];
        for (id, block) in blocks.iter() {
            match &block.end {
                BlockEnd::Goto(dest, _) => {
                    if id.0 >= dest.0 {
                        preds[dest.0] = None;
                    } else if let Some(edges) = &mut preds[dest.0] {
                        edges.push(id);
                    }
                }
                BlockEnd::Match { info } => {
                    for arm in info.arms() {
                        preds[arm.block_id.0] = None;
                    }
                }
                _ => {}
            }
        }
        Self { preds, plans: Vec::new() }
    }

    pub(super) fn analyze(
        &mut self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        blocks: &Blocks<'db>,
        block: BlockId,
        demand: &mut super::Demand,
    ) {
        let Some(preds) = &self.preds[block.0] else { return };
        let Some(&first) = preds.first() else { return };
        let BlockEnd::Goto(_, remap) = &blocks[first].end else { return };
        for &wide in remap.keys() {
            if let Some(plan) = Self::plan(ctx, blocks, block, wide, preds) {
                for (_, edge) in &plan.edges {
                    if let Some(src) = edge.source {
                        demand.link(plan.narrow.var_id, src.var_id);
                    }
                }
                ctx.widened_from.insert(wide, plan.narrow);
                self.plans.push(plan);
            }
        }
    }

    fn plan(
        ctx: &mut ConstFoldingContext<'db, '_>,
        blocks: &Blocks<'db>,
        block: BlockId,
        wide: VariableId,
        preds: &[BlockId],
    ) -> Option<Plan<'db>> {
        let dest = &ctx.variables[wide];
        // A field join has no useful bound on its own. Every incoming
        // edge must supply an independent, non-wrapping unsigned witness.
        let limit =
            if dest.ty == ctx.felt252 { None } else { Some(ctx.unsigned_interval(dest.ty)?) };
        if dest.info.copyable.is_err() || limit.is_some_and(|l| l.lo != 0) {
            return None;
        }
        let mut edges = Vec::with_capacity(preds.len());
        for &pred in preds {
            let BlockEnd::Goto(target, mapping) = &blocks[pred].end else { return None };
            let src = *mapping.get(&wide)?;
            if *target != block || ctx.variables[src.var_id].ty != dest.ty {
                return None;
            }
            let operand = ctx.operand(src)?;
            if Some(operand.bounds) == limit {
                return None;
            }
            edges.push((pred, operand));
        }
        let ranges = edges.iter().map(|(_, src)| src.bounds);
        let bounds = match limit {
            Some(wide) => Interval::merge(ranges, wide)?,
            None => Interval::hull(ranges)?,
        };
        let ty = bounded_int_ty(ctx.db, bounds.lo.into(), bounds.hi.into());
        let location = dest.location;
        let var_id = ctx.variables.alloc(Variable::with_default_context(ctx.db, ty, location));
        Some(Plan { block, wide, narrow: VarUsage { var_id, location }, edges })
    }

    pub(super) fn finish(
        self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        blocks: &mut Blocks<'db>,
        needed: &[bool],
    ) {
        let mut pending = Vec::new();
        let mut target = BlockId::root();
        for Plan { block, wide, narrow, edges } in self.plans.into_iter().rev() {
            if !needed[narrow.var_id.index()] {
                continue;
            }
            let ty = ctx.variables[narrow.var_id].ty;
            let location = narrow.location;
            for (pred, operand) in edges {
                let from = &mut blocks[pred];
                let value = match operand.source {
                    Some(src) => {
                        if operand.ty == ty {
                            src
                        } else {
                            let var_id = ctx.variables.alloc(ctx.variables[narrow.var_id].clone());
                            from.statements.push(upcast(ctx, src, ty, var_id));
                            VarUsage { var_id, location }
                        }
                    }
                    None => {
                        let var_id = ctx.variables.alloc(ctx.variables[narrow.var_id].clone());
                        let value = ConstValue::Int(operand.bounds.lo.into(), ty).intern(ctx.db);
                        from.statements
                            .push(Statement::Const(StatementConst::new_flat(value, var_id)));
                        VarUsage { var_id, location }
                    }
                };
                let BlockEnd::Goto(_, mapping) = &mut from.end else { unreachable!() };
                mapping.swap_remove(&wide);
                mapping.insert(narrow.var_id, value);
            }
            // Preserve the old definition for all other consumers, including
            // returns and outgoing gotos, without passing a second edge value.
            if block != target {
                if !pending.is_empty() {
                    blocks[target].statements.splice(0..0, pending.drain(..));
                }
                target = block;
            }
            pending.push(upcast(ctx, narrow, ctx.variables[wide].ty, wide));
        }
        if !pending.is_empty() {
            blocks[target].statements.splice(0..0, pending);
        }
    }
}

pub(super) fn upcast<'db>(
    ctx: &ConstFoldingContext<'db, '_>,
    src: VarUsage<'db>,
    ty: TypeId<'db>,
    output: VariableId,
) -> Statement<'db> {
    let db = ctx.db;
    let args = [ctx.variables[src.var_id].ty, ty].map(GenericArgumentId::Type).to_vec();
    Statement::Call(StatementCall {
        function: db.core_info().upcast_fn.concretize(db, args).lowered(db),
        inputs: vec![src],
        outputs: vec![output],
        location: src.location,
        with_coupon: false,
        is_specialization_base_call: false,
    })
}
