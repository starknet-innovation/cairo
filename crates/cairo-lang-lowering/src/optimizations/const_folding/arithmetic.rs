//! Recover actual typed operands for checked arithmetic. An analysis fact alone
//! does not authorize a narrower Sierra signature.
pub mod affine;
pub(crate) mod distance;
mod division;
pub(crate) mod endpoint;
mod field;
pub(crate) mod fusion;
pub(super) mod guarantee;
pub(crate) mod lanes;
mod merge;
pub(crate) mod ratio;
mod refine;
pub(crate) mod returns;
pub(super) mod signed;
mod wide_product;

use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{bounded_int_ty, try_extract_bounded_int_type};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::imp::{GeneratedImplItems, GeneratedImplLongId, ImplLongId};
use cairo_lang_semantic::items::trt::{ConcreteTraitLongId, TraitSemantic};
use cairo_lang_semantic::{GenericArgumentId, TypeId};
use cairo_lang_utils::Intern;
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};

use super::ConstFoldingContext;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::optimizations::proof::{Interval, Operation, Signed, Target, select};
use crate::{
    BlockEnd, MatchExternInfo, Statement, StatementCall, StatementConst, VarUsage, Variable,
    VariableId,
};

fn names(op: Operation) -> (&'static str, &'static str) {
    match op {
        Operation::Add => ("AddHelper", "bounded_int_add"),
        Operation::Sub => ("SubHelper", "bounded_int_sub"),
        Operation::Mul => ("MulHelper", "bounded_int_mul"),
    }
}

/// Supply the exact associated types for a single use of an existing core
/// libfunc. Sierra independently derives the result types from the operands.
fn bounded_function<'db>(
    db: &'db dyn salsa::Database,
    helper: &'db str,
    name: &'db str,
    mut args: Vec<GenericArgumentId<'db>>,
    results: &[(&str, TypeId<'db>)],
) -> Option<FunctionId<'db>> {
    let module = ModuleHelper::core(db).submodule("internal").submodule("bounded_int");
    let trait_id = module.trait_id(helper);
    let mut impl_items = GeneratedImplItems::default();
    for &(item, ty) in results {
        let item = db.trait_type_by_name(trait_id, SmolStrId::from(db, item)).ok()??;
        impl_items.0.insert(item, ty);
    }
    let witness = GeneratedImplLongId {
        concrete_trait: ConcreteTraitLongId { trait_id, generic_args: args.clone() }.intern(db),
        generic_params: vec![],
        impl_items,
    }
    .intern(db);
    args.push(GenericArgumentId::Impl(ImplLongId::GeneratedImpl(witness).intern(db)));
    Some(module.function_id(name, args).lowered(db))
}

/// Virtual definitions are allocated in dependency order. A guard can feed
/// a merge, and a merge can feed another guard. Close demand for both kinds
/// together before changing any edges.
#[derive(Default)]
struct Demand(Vec<(VariableId, VariableId)>);

impl Demand {
    fn link(&mut self, output: VariableId, input: VariableId) {
        debug_assert!(input.index() < output.index());
        debug_assert!(self.0.last().is_none_or(|(prev, _)| prev.index() <= output.index()));
        self.0.push((output, input));
    }

    fn resolve(
        self,
        ctx: &ConstFoldingContext<'_, '_>,
        blocks: &crate::blocks::Blocks<'_>,
    ) -> Vec<bool> {
        let mut needed = vec![false; ctx.variables.len()];
        for (_, block) in blocks.iter() {
            if let BlockEnd::Return(values, _) = &block.end {
                for input in values {
                    needed[input.var_id.index()] = true;
                }
            }
            if let BlockEnd::Match { info } = &block.end {
                for input in info.inputs() {
                    needed[input.var_id.index()] = true;
                }
            }
            for input in block.statements.iter().flat_map(Statement::inputs) {
                needed[input.var_id.index()] = true;
            }
        }
        for (output, input) in self.0.into_iter().rev() {
            if needed[output.index()] {
                needed[input.index()] = true;
            }
        }
        needed
    }
}

struct Operand<'db> {
    source: Option<VarUsage<'db>>,
    ty: TypeId<'db>,
    bounds: Interval,
}

impl<'db> super::ConstFoldingLibfuncInfo<'db> {
    /// Read only canonical primitive or bounded integer type witnesses.
    pub(super) fn integer_endpoints<'a>(
        &'a self,
        db: &'db dyn salsa::Database,
        ty: TypeId<'db>,
    ) -> Option<(&'a BigInt, &'a BigInt)>
    where
        'db: 'a,
    {
        if let Some(range) = self.type_value_ranges.get(&ty) {
            return Some((&range.min, &range.max));
        }
        let (lo, hi) = try_extract_bounded_int_type(db, ty)?;
        let (lo, hi) = (lo.to_int(db)?, hi.to_int(db)?);
        // The extractor matches a short type name. Require the canonical
        // core type before treating its generic arguments as a proof.
        (ty == bounded_int_ty(db, lo.clone(), hi.clone())).then_some((lo, hi))
    }

    fn unsigned_interval(&self, db: &'db dyn salsa::Database, ty: TypeId<'db>) -> Option<Interval> {
        let (lo, hi) = self.integer_endpoints(db, ty)?;
        Some(Interval { lo: lo.to_u128()?, hi: hi.to_u128()? })
    }

    pub(super) fn signed_interval(
        &self,
        db: &'db dyn salsa::Database,
        ty: TypeId<'db>,
    ) -> Option<Signed> {
        let (lo, hi) = self.integer_endpoints(db, ty)?;
        Some(Signed { lo: lo.to_i128()?, hi: hi.to_i128()? })
    }
}

impl<'db> ConstFoldingContext<'db, '_> {
    fn operand(&self, input: VarUsage<'db>) -> Option<Operand<'db>> {
        let db = self.db;
        if let Some(n) = self.as_int(input.var_id) {
            let value = n.to_u128()?;
            return Some(Operand {
                source: None,
                ty: bounded_int_ty(db, n.clone(), n.clone()),
                bounds: Interval { lo: value, hi: value },
            });
        }
        let source = self.widened_from.get(&input.var_id).copied().unwrap_or(input);
        let ty = self.variables[source.var_id].ty;
        let bounds = self.unsigned_interval(ty)?;
        Some(Operand { source: Some(source), ty, bounds })
    }

    pub(super) fn unsigned_interval(&self, ty: TypeId<'db>) -> Option<Interval> {
        self.libfunc_info.unsigned_interval(self.db, ty)
    }

    pub(super) fn reduce_checked(
        &mut self,
        info: &MatchExternInfo<'db>,
        statements: &mut Vec<Statement<'db>>,
    ) -> Option<BlockEnd<'db>> {
        let db = self.db;
        let [lhs, rhs] = info.inputs.as_slice() else { return None };
        let [success, _] = info.arms.as_slice() else { return None };
        let &[output] = success.var_ids.as_slice() else { return None };
        let ty = self.variables[output].ty;
        let range = self.type_value_ranges.get(&ty)?;
        if !range.min.is_zero()
            || self.variables[lhs.var_id].ty != ty
            || self.variables[rhs.var_id].ty != ty
            || (!self.widened_from.contains_key(&lhs.var_id)
                && !self.widened_from.contains_key(&rhs.var_id)
                && self.as_int(lhs.var_id).is_none())
        {
            return None;
        }
        let (id, _) = info.function.get_extern(db)?;
        let op = if self.uadd_fns.contains(&id) {
            Operation::Add
        } else if self.usub_fns.contains(&id) {
            Operation::Sub
        } else {
            return None;
        };
        let limit = range.max.to_u128()?;
        self.emit(op, [*lhs, *rhs], output, limit, info.location, statements)?;
        Some(BlockEnd::Goto(success.block_id, Default::default()))
    }

    /// Replace a wide multiply at its definition, without moving any other
    /// statements. The original output remains available for additional uses.
    fn product_for_cast(
        &mut self,
        info: &MatchExternInfo<'db>,
        statements: &mut Vec<Statement<'db>>,
    ) -> Option<()> {
        let [input] = info.inputs.as_slice() else { return None };
        let &[dest] = info.arms.first()?.var_ids.as_slice() else { return None };
        let dest_range = self.type_value_ranges.get(&self.variables[dest].ty)?;
        let limit = dest_range.max.to_u128()?;
        let wide = self.type_value_ranges.get(&self.variables[input.var_id].ty)?;
        if !dest_range.min.is_zero() || !wide.min.is_zero() || wide.max.to_u128()? <= limit {
            return None;
        }
        let (idx, call) = statements.iter().enumerate().rev().find_map(|(i, stmt)| {
            let Statement::Call(call) = stmt else { return None };
            (call.outputs.as_slice() == [input.var_id]).then_some((i, call))
        })?;
        let (id, args) = call.function.get_extern(self.db)?;
        if !args.is_empty()
            || !self.wide_mul_fns.contains(&id)
            || call.with_coupon
            || call.is_specialization_base_call
        {
            return None;
        }
        let [lhs, rhs] = call.inputs.as_slice() else { return None };
        let mut replacement = Vec::new();
        self.emit(
            Operation::Mul,
            [*lhs, *rhs],
            input.var_id,
            limit,
            call.location,
            &mut replacement,
        )?;
        statements.splice(idx..=idx, replacement);
        Some(())
    }

    fn emit(
        &mut self,
        op: Operation,
        [lhs, rhs]: [VarUsage<'db>; 2],
        output: crate::VariableId,
        limit: u128,
        location: crate::ids::LocationId<'db>,
        statements: &mut Vec<Statement<'db>>,
    ) -> Option<VarUsage<'db>> {
        let operands = [self.operand(lhs)?, self.operand(rhs)?];
        let src = self.emit_bounded(op, operands, limit, location, statements)?;
        self.widened_from.insert(output, src);
        statements.push(merge::upcast(self, src, self.variables[output].ty, output));
        Some(src)
    }

    /// Keep the result in its exact representation for subsequent typed operations.
    fn emit_bounded(
        &mut self,
        op: Operation,
        [mut a, mut b]: [Operand<'db>; 2],
        limit: u128,
        location: crate::ids::LocationId<'db>,
        statements: &mut Vec<Statement<'db>>,
    ) -> Option<VarUsage<'db>> {
        let db = self.db;
        let (helper, name) = names(op);
        // Sierra accepts an immediate only in the second position. SSA operands
        // have already been evaluated, so swapping them cannot reorder effects.
        if op != Operation::Sub && a.source.is_none() {
            std::mem::swap(&mut a, &mut b);
        }
        if (a.source.is_none() && b.source.is_none()) || (b.source.is_none() && b.bounds.hi == 0) {
            return None;
        }
        let result = select(Target::get(db), op, a.bounds, b.bounds, limit)?;
        let narrow = bounded_int_ty(db, result.lo.into(), result.hi.into());
        let function = bounded_function(
            db,
            helper,
            name,
            [a.ty, b.ty].map(GenericArgumentId::Type).to_vec(),
            &[("Result", narrow)],
        )?;
        let inputs = [a, b].map(|arg| {
            arg.source.unwrap_or_else(|| {
                let var_id =
                    self.variables.alloc(Variable::with_default_context(db, arg.ty, location));
                let c = ConstValue::Int(arg.bounds.lo.into(), arg.ty).intern(db);
                statements.push(Statement::Const(StatementConst::new_flat(c, var_id)));
                VarUsage { var_id, location }
            })
        });
        let var_id = self.variables.alloc(Variable::with_default_context(db, narrow, location));
        statements.push(Statement::Call(StatementCall {
            function,
            inputs: inputs.to_vec(),
            outputs: vec![var_id],
            location,
            with_coupon: false,
            is_specialization_base_call: false,
        }));
        Some(VarUsage { var_id, location })
    }
}

/// Inspect the post-forwarding SSA graph. No speculation across calls, loads or
/// effects. A witness is always either an SSA definition or a literal. A join
/// with multiple inputs cannot inherit a fact from one of its predecessors.
pub(crate) fn fold<'db>(
    db: &'db dyn salsa::Database,
    function: crate::ids::ConcreteFunctionWithBodyId<'db>,
    lowered: &mut crate::Lowered<'db>,
) {
    use crate::{BlockId, MatchInfo};
    let lib = super::priv_const_folding_info(db);
    let products = wide_product::uses(db, lowered);
    if products.is_none()
        && !lowered.blocks.iter().any(|(_, block)| {
            let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else {
                return false;
            };
            info.function.get_extern(db).is_some_and(|(id, _)| {
                lib.uadd_fns.contains(&id)
                    || lib.usub_fns.contains(&id)
                    || lib.iadd_fns.contains(&id)
                    || lib.isub_fns.contains(&id)
                    || id == lib.u128s_from_felt252
                    || lib.downcast_fns.get(&id) == Some(&false)
            })
        })
    {
        return;
    }
    if !Target::get(db).upcast {
        return;
    }
    let mut demand = Demand::default();
    let mut fields = field::Fields::default();
    let mut signed = signed::Witnesses::default();
    let mut guards = refine::Guards::analyze(db, lowered);
    let mut ctx = ConstFoldingContext::new(db, function, &mut lowered.variables);
    let mut merges = merge::Merges::new(&lowered.blocks);
    let mut changed = false;
    for i in 0..lowered.blocks.len() {
        guards.leave(&mut ctx);
        merges.analyze(&mut ctx, &lowered.blocks, BlockId(i), &mut demand, Some(&mut signed));
        guards.enter(&mut ctx, BlockId(i));
        let block = &mut lowered.blocks[BlockId(i)];
        observe(&mut ctx, &block.statements, &mut fields, Some(&mut signed), &mut demand);
        if let Some(uses) = &products
            && wide_product::reduce(&mut ctx, &mut signed, &mut lowered.blocks, BlockId(i), uses)
                .is_some()
        {
            changed = true;
            continue;
        }
        let block = &mut lowered.blocks[BlockId(i)];
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &mut block.end else { continue };
        let Some((id, _)) = info.function.get_extern(db) else { continue };
        let replacement = if id == lib.bounded_int_trim_min || id == lib.bounded_int_trim_max {
            // A unit increment or decrement uses a reversed Option. A
            // dominating guard can rule out the excluded endpoint.
            let Some(&source) = ctx.widened_from.get(&info.inputs[0].var_id) else { continue };
            let output = info.arms[1].var_ids[0];
            let (Some(from), Some(to)) = (
                ctx.unsigned_interval(ctx.variables[source.var_id].ty),
                ctx.unsigned_interval(ctx.variables[output].ty),
            ) else {
                continue;
            };
            if from.lo < to.lo || from.hi > to.hi {
                continue;
            }
            block.statements.push(merge::upcast(&ctx, source, ctx.variables[output].ty, output));
            ctx.widened_from.insert(output, source);
            Some(BlockEnd::Goto(info.arms[1].block_id, Default::default()))
        } else if id == lib.u128s_from_felt252
            || (lib.downcast_fns.get(&id) == Some(&false)
                && ctx.variables[info.inputs[0].var_id].ty == ctx.felt252)
        {
            field::convert(&mut ctx, info, &mut block.statements)
        } else if lib.downcast_fns.get(&id) == Some(&false) {
            if let Some(end) = signed.product(&mut ctx, info, &mut block.statements) {
                block.end = end;
                changed = true;
                continue;
            }
            if ctx.product_for_cast(info, &mut block.statements).is_some() {
                changed = true;
            }
            let Some(&source) = ctx.widened_from.get(&info.inputs[0].var_id) else { continue };
            let end = ctx.handle_extern_block_end(info, &mut block.statements);
            if matches!(&end, Some(BlockEnd::Goto(dest, _)) if *dest == info.arms[0].block_id) {
                ctx.widened_from.insert(info.arms[0].var_ids[0], source);
            }
            end
        } else if lib.iadd_fns.contains(&id) || lib.isub_fns.contains(&id) {
            let op = if lib.iadd_fns.contains(&id) { Operation::Add } else { Operation::Sub };
            signed.reduce(&mut ctx, info, op, &mut block.statements)
        } else if lib.uadd_fns.contains(&id) || lib.usub_fns.contains(&id) {
            let replacement = ctx.reduce_checked(info, &mut block.statements);
            if replacement.is_none() && lib.usub_fns.contains(&id) {
                guards.record(&mut ctx, BlockId(i), info, &mut demand);
            }
            replacement
        } else {
            None
        };
        if let Some(end) = replacement {
            block.end = end;
            changed = true;
        }
    }
    if changed {
        let needed = demand.resolve(&ctx, &lowered.blocks);
        fields.finish(&mut lowered.blocks, &needed);
        merges.finish(&mut ctx, &mut lowered.blocks, &needed);
        guards.finish(&ctx, &mut lowered.blocks, &needed);
        crate::reorganize_blocks::reorganize_blocks(lowered);
    }
}

fn observe<'db>(
    ctx: &mut ConstFoldingContext<'db, '_>,
    statements: &[Statement<'db>],
    fields: &mut field::Fields<'db>,
    mut signed: Option<&mut signed::Witnesses<'db>>,
    demand: &mut Demand,
) {
    let db = ctx.db;
    let lib = ctx.libfunc_info;
    for stmt in statements {
        match stmt {
            Statement::Const(c) if !c.boxed => {
                ctx.var_info.insert(c.output, super::VarInfo::Const(c.value).into());
            }
            Statement::Call(c)
                if c.inputs.len() == 1
                    && c.outputs.len() == 1
                    && c.function
                        .get_extern(db)
                        .is_some_and(|(id, _)| lib.upcast_fns.contains(&id)) =>
            {
                if let Some(facts) = signed.as_mut() {
                    facts.widen(ctx, c);
                }
                let src = ctx.widened_from.get(&c.inputs[0].var_id).copied().unwrap_or(c.inputs[0]);
                if ctx.unsigned_interval(ctx.variables[src.var_id].ty).is_some() {
                    ctx.widened_from.insert(c.outputs[0], src);
                }
            }
            Statement::Call(c) => {
                fields.plan(ctx, c, demand, signed.as_deref_mut());
            }
            _ => {}
        }
    }
}
