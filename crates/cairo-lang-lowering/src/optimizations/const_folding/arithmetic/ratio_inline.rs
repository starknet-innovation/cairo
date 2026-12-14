//! Recognize an inline ratio while retaining the rest of the caller.
//! The product and denominator conversion must be pure, private, and
//! in the same block as the division. The cast must immediately follow
//! the single-owner success projection. No wider result can escape.
use cairo_lang_semantic::corelib::{self, CorelibSemantic};
use cairo_lang_semantic::items::constant::ConstValue;
use num_traits::{ToPrimitive, Zero};

use super::super::fusion::words::word_layout;
use super::{Context, Denominator, Factor, shape};
use crate::analysis::DefLocation;
use crate::{BlockId, Statement, StatementCall, VarUsage, VariableId};

impl<'db> Context<'db, '_> {
    fn private(&self, b: BlockId, v: VariableId) -> Option<&Statement<'db>> {
        let DefLocation::Statement((owner, i)) = self.defs[v.index()]? else { return None };
        (b == owner && self.uses.use_count(v) == 1)
            .then(|| &self.lowered.blocks[owner].statements[i])
    }

    pub(super) fn inline(
        &self,
        b: BlockId,
        call: &StatementCall<'db>,
        next: BlockId,
        q: VariableId,
    ) -> Option<([VarUsage<'db>; 3], VariableId)> {
        let db = self.db;
        let [p, r] = call.inputs.as_slice() else { return None };
        let Statement::Call(product) = self.private(b, p.var_id)? else { return None };
        let &[x, y] = product.inputs.as_slice() else { return None };
        if self.uses.use_count(q) != 1 || shape::result(product, &[x.var_id, y.var_id])? != p.var_id
        {
            return None;
        }
        let Statement::Call(cast) = self.lowered.blocks[next].statements.get(1)? else {
            return None;
        };
        let output = shape::result(cast, &[q])?;
        if self.lowered.variables[output].ty != corelib::core_option_ty(db, db.core_info().u128) {
            return None;
        }
        shape::core_method(db, call.function, "DivImpl", "div")?;
        shape::core_method(db, product.function, "WideMulU128", "wide_mul")?;
        shape::core_method(db, cast.function, "U256TryIntoU128", "try_into")?;
        let d = match self.private(b, r.var_id)? {
            Statement::Const(c) if !c.boxed => *r,
            Statement::Call(extend) => {
                let &[arg] = extend.inputs.as_slice() else { return None };
                shape::core_method(db, extend.function, "U128IntoU256", "into")?;
                if shape::result(extend, &[arg.var_id])? != r.var_id {
                    return None;
                }
                arg
            }
            _ => return None,
        };
        Some(([x, y, d], output))
    }

    /// A literal at a division site can be inferred directly as u256.
    /// Accept it only in its canonical layout and with an empty high limb.
    pub(super) fn denominator(&self, d: VarUsage<'db>) -> Option<Denominator<'db>> {
        if self.lowered.variables[d.var_id].ty == self.db.core_info().u128 {
            if let Some(Statement::Const(c)) = self.definition(d.var_id) {
                return (!c.boxed)
                    .then_some(Denominator::Literal(c.value.to_int(self.db)?.to_u128()?));
            }
            if let Some(Factor::Constant(n)) = self.factor(d.var_id) {
                return Some(Denominator::Literal(n.into()));
            }
            return Some(Denominator::Runtime(d));
        }
        word_layout(self.db)?;
        let Statement::Const(c) = self.definition(d.var_id)? else { return None };
        let ConstValue::Struct(parts, ty) = c.value.long(self.db) else { return None };
        let [lo, hi] = parts.as_slice() else { return None };
        if *ty != self.db.core_info().u256 || !hi.to_int(self.db)?.is_zero() {
            return None;
        }
        Some(Denominator::Literal(lo.to_int(self.db)?.to_u128()?))
    }
}
