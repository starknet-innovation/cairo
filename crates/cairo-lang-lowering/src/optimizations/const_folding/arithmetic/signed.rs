//! Retain signed provenance separately. The unsigned and felt optimizers
//! must never reinterpret a negative integer as a small positive witness.
use cairo_lang_semantic::corelib::bounded_int_ty;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::{GenericArgumentId, TypeId};
use cairo_lang_utils::Intern;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_traits::ToPrimitive;

use super::{ConstFoldingContext, Operation, Target, bounded_function, merge, names};
use crate::ids::LocationId;
use crate::optimizations::proof::Signed;
use crate::{
    BlockEnd, MatchExternInfo, Statement, StatementCall, StatementConst, VarUsage, Variable,
    VariableId,
};

#[derive(Default)]
pub(super) struct Witnesses<'db>(UnorderedHashMap<VariableId, (VarUsage<'db>, Signed)>);

pub(super) struct Term<'db> {
    input: Option<VarUsage<'db>>,
    pub(super) ty: TypeId<'db>,
    bounds: Signed,
}

pub(in crate::optimizations::const_folding) fn primitive<'db>(
    ctx: &ConstFoldingContext<'db, '_>,
    ty: TypeId<'db>,
) -> Option<Signed> {
    let range = ctx.type_value_ranges.get(&ty)?;
    Some(Signed { lo: range.min.to_i128()?, hi: range.max.to_i128()? })
}

impl<'db> Witnesses<'db> {
    pub(super) fn widen(&mut self, ctx: &ConstFoldingContext<'db, '_>, call: &StatementCall<'db>) {
        if call.with_coupon || call.is_specialization_base_call {
            return;
        }
        let out = call.outputs[0];
        let Some(dest) = primitive(ctx, ctx.variables[out].ty) else { return };
        if dest.lo >= 0 {
            return;
        }
        let source = call.inputs[0];
        let Some((arg, range)) = self.0.get(&source.var_id).copied().or_else(|| {
            Some((
                source,
                ctx.libfunc_info.signed_interval(ctx.db, ctx.variables[source.var_id].ty)?,
            ))
        }) else {
            return;
        };
        if dest.includes(range) {
            self.0.insert(out, (arg, range));
        }
    }

    fn term(&self, ctx: &ConstFoldingContext<'db, '_>, input: VarUsage<'db>) -> Option<Term<'db>> {
        if let Some(n) = ctx.as_int(input.var_id) {
            let v = n.to_i128()?;
            return Some(Term {
                input: None,
                ty: bounded_int_ty(ctx.db, n.clone(), n.clone()),
                bounds: Signed { lo: v, hi: v },
            });
        }
        let (src, bounds) = self.0.get(&input.var_id).copied()?;
        Some(Term { input: Some(src), ty: ctx.variables[src.var_id].ty, bounds })
    }

    pub(super) fn edge(
        &self,
        ctx: &ConstFoldingContext<'db, '_>,
        input: VarUsage<'db>,
    ) -> Option<(Option<VarUsage<'db>>, Signed)> {
        let term = self.term(ctx, input)?;
        Some((term.input, term.bounds))
    }

    pub(super) fn record(&mut self, wide: VariableId, src: VarUsage<'db>, bounds: Signed) {
        self.0.insert(wide, (src, bounds));
    }

    pub(super) fn reduce(
        &mut self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        info: &MatchExternInfo<'db>,
        op: Operation,
        stmts: &mut Vec<Statement<'db>>,
    ) -> Option<BlockEnd<'db>> {
        let [success, _, _] = info.arms.as_slice() else { return None };
        let &[output] = success.var_ids.as_slice() else { return None };
        let [lhs, rhs] = info.inputs.as_slice() else { return None };
        let ty = ctx.variables[output].ty;
        let dest = primitive(ctx, ty)?;
        if dest.lo >= 0 || info.inputs.iter().any(|v| ctx.variables[v.var_id].ty != ty) {
            return None;
        }
        let (source, range) = self.emit(ctx, [*lhs, *rhs], dest, op, info.location, stmts)?;
        stmts.push(merge::upcast(ctx, source, ty, output));
        self.record(output, source, range);
        Some(BlockEnd::Goto(success.block_id, Default::default()))
    }

    /// A wide multiply is total. Replace it in place only if the signed
    /// narrowing cannot fail and the original result can be reconstructed
    /// there for any other consumer, including the failure path of a later call.
    pub(super) fn product(
        &mut self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        info: &MatchExternInfo<'db>,
        stmts: &mut Vec<Statement<'db>>,
    ) -> Option<BlockEnd<'db>> {
        let [input] = info.inputs.as_slice() else { return None };
        let [success, _] = info.arms.as_slice() else { return None };
        let &[output] = success.var_ids.as_slice() else { return None };
        let ty = ctx.variables[output].ty;
        let dest = primitive(ctx, ty)?;
        if dest.lo >= 0 {
            return None;
        }
        let wide = ctx.variables[input.var_id].ty;
        if !primitive(ctx, wide)?.includes(dest) || wide == ty {
            return None;
        }
        let (idx, mul) = stmts.iter().enumerate().rev().find_map(|(idx, stmt)| {
            let Statement::Call(c) = stmt else { return None };
            (c.outputs.as_slice() == [input.var_id]).then_some((idx, c))
        })?;
        let (id, args) = mul.function.get_extern(ctx.db)?;
        if !ctx.wide_mul_fns.contains(&id)
            || !args.is_empty()
            || mul.with_coupon
            || mul.is_specialization_base_call
            || !mul.inputs.iter().all(|x| ctx.variables[x.var_id].ty == ty)
        {
            return None;
        }
        let [lhs, rhs] = mul.inputs.as_slice() else { return None };
        let mut replacement = Vec::new();
        let (source, range) =
            self.emit(ctx, [*lhs, *rhs], dest, Operation::Mul, mul.location, &mut replacement)?;
        replacement.push(merge::upcast(ctx, source, wide, input.var_id));
        stmts.splice(idx..=idx, replacement);
        stmts.push(merge::upcast(ctx, source, ty, output));
        self.record(input.var_id, source, range);
        self.record(output, source, range);
        Some(BlockEnd::Goto(success.block_id, Default::default()))
    }

    pub(super) fn emit(
        &self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        [lhs, rhs]: [VarUsage<'db>; 2],
        dest: Signed,
        op: Operation,
        location: LocationId<'db>,
        stmts: &mut Vec<Statement<'db>>,
    ) -> Option<(VarUsage<'db>, Signed)> {
        let [mut a, mut b] = [self.term(ctx, lhs)?, self.term(ctx, rhs)?];
        if a.input.is_none() && op != Operation::Sub {
            std::mem::swap(&mut a, &mut b);
        }
        if a.input.is_none() && b.input.is_none() {
            return None;
        }
        let db = ctx.db;
        let range = a.bounds.plan(op, b.bounds, dest, Target::get(db))?;
        let result = bounded_int_ty(db, range.lo.into(), range.hi.into());
        let (helper, name) = names(op);
        let args = [a.ty, b.ty].map(GenericArgumentId::Type).to_vec();
        let function = bounded_function(db, helper, name, args, &[("Result", result)])?;
        let inputs = [a, b].map(|arg| arg.materialize(ctx, location, stmts));
        let var_id = ctx.variables.alloc(Variable::with_default_context(db, result, location));
        stmts.push(Statement::Call(StatementCall {
            function,
            inputs: inputs.to_vec(),
            outputs: vec![var_id],
            location,
            with_coupon: false,
            is_specialization_base_call: false,
        }));
        Some((VarUsage { var_id, location }, range))
    }
}

impl<'db> Term<'db> {
    pub(super) fn materialize(
        self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        location: LocationId<'db>,
        stmts: &mut Vec<Statement<'db>>,
    ) -> VarUsage<'db> {
        let db = ctx.db;
        self.input.unwrap_or_else(|| {
            let var_id = ctx.variables.alloc(Variable::with_default_context(db, self.ty, location));
            let c = ConstValue::Int(self.bounds.lo.into(), self.ty).intern(db);
            stmts.push(Statement::Const(StatementConst::new_flat(c, var_id)));
            VarUsage { var_id, location }
        })
    }
}

impl<'db> Witnesses<'db> {
    /// A unit offset can leave just one exceptional value even for a
    /// full-width input. Only the endpoint rule accepts that fallback.
    pub(super) fn endpoint_term(
        &self,
        ctx: &ConstFoldingContext<'db, '_>,
        v: VarUsage<'db>,
    ) -> Option<Term<'db>> {
        self.term(ctx, v).or_else(|| {
            let ty = ctx.variables[v.var_id].ty;
            Some(Term { input: Some(v), ty, bounds: primitive(ctx, ty)? })
        })
    }
}

/// Use the typed emitter for a proposed equivalent pair, independently
/// reconstructing input ranges from the actual SSA variables.
pub(in crate::optimizations::const_folding) fn emit_pair<'db>(
    ctx: &mut ConstFoldingContext<'db, '_>,
    inputs: [VariableId; 2],
    op: Operation,
    info: &MatchExternInfo<'db>,
    stmts: &mut Vec<Statement<'db>>,
) -> Option<BlockEnd<'db>> {
    let location = info.location;
    let [ok, _, _] = info.arms.as_slice() else { return None };
    let &[out] = ok.var_ids.as_slice() else { return None };
    let ty = ctx.variables[out].ty;
    let dest = primitive(ctx, ty)?;
    let mut witnesses = Witnesses::default();
    let args = inputs.map(|var_id| VarUsage { var_id, location });
    for src in args {
        let bounds = ctx.libfunc_info.signed_interval(ctx.db, ctx.variables[src.var_id].ty)?;
        witnesses.record(src.var_id, src, bounds);
    }
    let (value, _) = witnesses.emit(ctx, args, dest, op, location, stmts)?;
    stmts.push(merge::upcast(ctx, value, ty, out));
    Some(BlockEnd::Goto(ok.block_id, Default::default()))
}
