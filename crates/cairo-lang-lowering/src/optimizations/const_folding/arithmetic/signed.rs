//! Retain signed provenance separately. The unsigned and felt optimizers
//! must never reinterpret a negative integer as a small positive witness.
use cairo_lang_semantic::corelib::bounded_int_ty;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::{GenericArgumentId, TypeId};
use cairo_lang_utils::Intern;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_traits::ToPrimitive;

use super::{ConstFoldingContext, Operation, Target, bounded_function, merge, names};
use crate::optimizations::proof::Signed;
use crate::{
    BlockEnd, MatchExternInfo, Statement, StatementCall, StatementConst, VarUsage, Variable,
    VariableId,
};

#[derive(Default)]
pub(super) struct Witnesses<'db>(UnorderedHashMap<VariableId, (VarUsage<'db>, Signed)>);

struct Term<'db> {
    input: Option<VarUsage<'db>>,
    ty: TypeId<'db>,
    bounds: Signed,
}

pub(super) fn primitive<'db>(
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
        let Some((arg, range)) = self
            .0
            .get(&source.var_id)
            .copied()
            .or_else(|| Some((source, primitive(ctx, ctx.variables[source.var_id].ty)?)))
        else {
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
        let [mut a, mut b] = [self.term(ctx, *lhs)?, self.term(ctx, *rhs)?];
        if a.input.is_none() && op == Operation::Add {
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
        let location = info.location;
        let inputs = [a, b].map(|arg| {
            arg.input.unwrap_or_else(|| {
                let var_id =
                    ctx.variables.alloc(Variable::with_default_context(db, arg.ty, location));
                let c = ConstValue::Int(arg.bounds.lo.into(), arg.ty).intern(db);
                stmts.push(Statement::Const(StatementConst::new_flat(c, var_id)));
                VarUsage { var_id, location }
            })
        });
        let var_id = ctx.variables.alloc(Variable::with_default_context(db, result, location));
        stmts.push(Statement::Call(StatementCall {
            function,
            inputs: inputs.to_vec(),
            outputs: vec![var_id],
            location,
            with_coupon: false,
            is_specialization_base_call: false,
        }));
        let source = VarUsage { var_id, location };
        stmts.push(merge::upcast(ctx, source, ty, output));
        self.0.insert(output, (source, range));
        Some(BlockEnd::Goto(success.block_id, Default::default()))
    }
}
