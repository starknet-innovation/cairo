//! Weighted floor quotients with a full-width runtime denominator.
//! For K = 2^64 choose the region based on a checked split of d.
//! A nonzero d below K bounds the residual product. A d at least
//! K bounds the entire quotient. Preserve the original zero failure.
use cairo_lang_semantic::corelib::{self, CorelibSemantic, bounded_int_ty, core_nonzero_ty};
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeId};
use cairo_lang_utils::Intern;

use super::super::super::priv_const_folding_info;
use super::super::fusion::word_split;
use super::{Context, Emitter, Operation, Plan, RADIX, Target, Term, bounded_function, shape};
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::{
    BlockEnd, BlockId, MatchArm, MatchExternInfo, MatchInfo, VarRemapping, VarUsage, VariableId,
};

pub(super) struct Input<'db> {
    denominator: VarUsage<'db>,
    panic: FunctionId<'db>,
    failure: BlockId,
    payload: VariableId,
}

impl<'db> Context<'db, '_> {
    pub(super) fn runtime(
        &self,
        b: BlockId,
        division: FunctionId<'db>,
        denominator: VarUsage<'db>,
    ) -> Option<Input<'db>> {
        let db = self.db;
        let target = Target::get(db);
        if !target.constrain || !target.u128_is_zero || !target.field_sum {
            return None;
        }
        let BlockEnd::Match { info: MatchInfo::Enum(end) } = &self.lowered.blocks[b].end else {
            return None;
        };
        let [_, err] = end.arms.as_slice() else { return None };
        let [payload] = err.var_ids.as_slice() else { return None };
        if self.preds[err.block_id.0] != 1 || err.block_id.0 <= b.0 {
            return None;
        }
        let code = shape::zero_message(db, division)?;
        let panic = GenericFunctionId::Free(priv_const_folding_info(db).panic_with_const_felt252)
            .concretize(db, vec![GenericArgumentId::Constant(code)])
            .lowered(db);
        Some(Input { denominator, panic, failure: err.block_id, payload: *payload })
    }
}

struct Side<'db> {
    block: BlockId,
    value: VarUsage<'db>,
    inner: TypeId<'db>,
}

impl<'db> Emitter<'db, '_> {
    fn branch(
        &mut self,
        function: FunctionId<'db>,
        input: VarUsage<'db>,
        arms: [MatchArm<'db>; 2],
    ) {
        self.lowered.blocks[self.block].end = BlockEnd::Match {
            info: MatchInfo::Extern(MatchExternInfo {
                function,
                inputs: vec![input],
                arms: arms.into(),
                location: self.location,
            }),
        };
    }

    /// The original wide product is total. A zero denominator therefore
    /// reaches the same Option::expect message and error continuation.
    fn nonzero(&mut self, input: &Input<'db>) -> VarUsage<'db> {
        let db = self.db;
        let limb = db.core_info().u128;
        let nz = self.fresh(core_nonzero_ty(db, limb));
        let zero = self.new_block();
        let ok = self.new_block();
        self.branch(
            priv_const_folding_info(db).type_info[&limb].is_zero,
            input.denominator,
            [
                MatchArm {
                    arm_selector: MatchArmSelector::VariantId(corelib::jump_nz_zero_variant(
                        db, limb,
                    )),
                    block_id: zero,
                    var_ids: vec![],
                },
                MatchArm {
                    arm_selector: MatchArmSelector::VariantId(corelib::jump_nz_nonzero_variant(
                        db, limb,
                    )),
                    block_id: ok,
                    var_ids: vec![nz.var_id],
                },
            ],
        );
        self.block = zero;
        let payload = self.fresh(self.lowered.variables[input.payload].ty);
        self.call(input.panic, vec![], vec![payload.var_id]);
        let mut remap = VarRemapping::default();
        remap.insert(input.payload, payload);
        self.lowered.blocks[zero].end = BlockEnd::Goto(input.failure, remap);
        self.block = ok;
        nz
    }

    fn partition(&mut self, d: VarUsage<'db>) -> Option<[Side<'db>; 2]> {
        let db = self.db;
        let boundary = ConstValue::Int(RADIX.into(), db.core_info().felt252).intern(db);
        let args = vec![GenericArgumentId::Type(self.ty(d)), GenericArgumentId::Constant(boundary)];
        let mut side = |min: u128, max: u128| {
            let inner = bounded_int_ty(db, min.into(), max.into());
            Side { block: self.new_block(), value: self.fresh(core_nonzero_ty(db, inner)), inner }
        };
        let small = side(0, RADIX - 1);
        let large = side(RADIX, u128::MAX);
        let (a, b) = (self.ty(small.value), self.ty(large.value));
        let function = bounded_function(
            db,
            "ConstrainHelper",
            "bounded_int_constrain",
            args,
            &[("LowT", a), ("HighT", b)],
        )?;
        self.branch(
            function,
            d,
            [
                MatchArm {
                    arm_selector: MatchArmSelector::VariantId(corelib::result_ok_variant(db, a, b)),
                    block_id: small.block,
                    var_ids: vec![small.value.var_id],
                },
                MatchArm {
                    arm_selector: MatchArmSelector::VariantId(corelib::result_err_variant(
                        db, a, b,
                    )),
                    block_id: large.block,
                    var_ids: vec![large.value.var_id],
                },
            ],
        );
        Some([small, large])
    }

    fn extend(&mut self, term: Term<'db>, ty: TypeId<'db>) -> VarUsage<'db> {
        let db = self.db;
        let args = [self.ty(term.value), ty].map(GenericArgumentId::Type).to_vec();
        let upcast = db.core_info().upcast_fn.concretize(db, args).lowered(db);
        let result = self.fresh(ty);
        self.call(upcast, vec![term.value], vec![result.var_id]);
        result
    }

    /// A canonical felt split distinguishes values below 2^128.
    /// Keep emitting from the small branch and return the error edge.
    fn split(&mut self, term: Term<'db>) -> (VarUsage<'db>, BlockId) {
        let core = self.db.core_info();
        let value = self.extend(term, core.felt252);
        let (function, [small, large]) = word_split(self.db);
        let ok = self.new_block();
        let overflow = self.new_block();
        let [result, high, low] = [core.u128; 3].map(|ty| self.fresh(ty));
        self.branch(
            function,
            value,
            [
                MatchArm { arm_selector: small, block_id: ok, var_ids: vec![result.var_id] },
                MatchArm {
                    arm_selector: large,
                    block_id: overflow,
                    var_ids: vec![high.var_id, low.var_id],
                },
            ],
        );
        self.block = ok;
        (result, overflow)
    }

    fn narrow(&mut self, term: Term<'db>, plan: &Plan<'db>) {
        if term.hi.bits() <= 128 {
            // A precise static denominator can prove the final cast too.
            let result = self.extend(term, self.db.core_info().u128);
            self.finish(Some(result), plan);
            return;
        }
        let (result, overflow) = self.split(term);
        self.finish(Some(result), plan);
        self.block = overflow;
        self.finish(None, plan);
    }

    /// Form an exact 256-bit product as a*K + b without ever materializing
    /// that integer in the field. K = 2^64, x = hi*K + lo, lo*y = c*K + b.
    /// Both partial products and a = hi*y + c are below 2^192.
    fn product_digits(&mut self, x: Term<'db>, y: Term<'db>) -> Option<(Term<'db>, Term<'db>)> {
        let (hi, lo) = self.divide(x, RADIX)?;
        let low = self.binary(Operation::Mul, lo, y.clone())?;
        let (c, b) = self.divide(low, RADIX)?;
        let upper = self.binary(Operation::Mul, hi, y)?;
        let a = self.binary(Operation::Add, upper, c)?;
        Some((a, b))
    }

    /// If d < K and a >= 2^128 then even a*K/d overflows.
    /// Otherwise both division witnesses have 128-bit numerators.
    fn short_digit(&mut self, plan: &Plan<'db>, a: Term<'db>) -> Term<'db> {
        let (value, overflow) = self.split(a);
        let ok = self.block;
        self.block = overflow;
        self.finish(None, plan);
        self.block = ok;
        Term { value, lo: 0.into(), hi: u128::MAX.into() }
    }

    pub(super) fn fixed_digits(
        &mut self,
        plan: &Plan<'db>,
        d: u128,
        x: Term<'db>,
        y: Term<'db>,
    ) -> Option<()> {
        let (a, b) = self.product_digits(x, y)?;
        let a = if d < RADIX { self.short_digit(plan, a) } else { a };
        let divisor = Side {
            block: self.block,
            value: self.constant(d, true).value,
            inner: bounded_int_ty(self.db, d.into(), d.into()),
        };
        self.assemble(plan, a, b, divisor, d, d)
    }

    pub(super) fn digits(
        &mut self,
        plan: &Plan<'db>,
        input: &Input<'db>,
        x: Term<'db>,
        y: Term<'db>,
    ) -> Option<()> {
        let d = self.nonzero(input);
        let (a, b) = self.product_digits(x, y)?;
        let [small, large] = self.partition(d)?;
        self.block = small.block;
        let short = self.short_digit(plan, a.clone());
        self.assemble(plan, short, b.clone(), small, 1, RADIX - 1)?;

        // If d >= K, both divisions have a 128-bit quotient even
        // for a 192-bit numerator. Check the final combined result.
        self.block = large.block;
        self.assemble(plan, a, b, large, RADIX, u128::MAX)
    }

    /// For a = q*d + r, floor((a*K+b)/d) = q*K + floor((r*K+b)/d).
    /// Both sides admit exact Sierra bounds, including the second
    /// numerator where r is bounded by the branch's divisor interval.
    fn assemble(
        &mut self,
        plan: &Plan<'db>,
        a: Term<'db>,
        b: Term<'db>,
        d: Side<'db>,
        min: u128,
        max: u128,
    ) -> Option<()> {
        let (q, r) = self.quotient(a, d.inner, d.value, min, max)?;
        let k = self.constant(RADIX, false);
        let left = self.binary(Operation::Mul, r, k.clone())?;
        let tail = self.binary(Operation::Add, left, b)?;
        let (low, _) = self.quotient(tail, d.inner, d.value, min, max)?;
        let high = self.binary(Operation::Mul, q, k)?;
        let result = self.binary(Operation::Add, high, low)?;
        self.narrow(result, plan);
        Some(())
    }

    pub(super) fn weighted(
        &mut self,
        plan: &Plan<'db>,
        input: &Input<'db>,
        amount: Term<'db>,
        weight: Term<'db>,
    ) -> Option<()> {
        let d = self.nonzero(input);
        // Preserve a caller's two narrow operands before replacing a
        // general helper. The entire product and quotient fit one word.
        if amount.hi.bits() <= 64 {
            let product = self.binary(Operation::Mul, amount, weight)?;
            let ty = self.db.core_info().u128;
            let (q, _) = self.quotient(product, ty, d, 1, u128::MAX)?;
            let result = self.extend(q, ty);
            self.finish(Some(result), plan);
            return Some(());
        }
        let [small, large] = self.partition(d)?;

        // Decompose x = q*d + r first. Since r < d < K, r*y
        // fits u128. Both quotients use the small-divisor template.
        self.block = small.block;
        let (q, r) = self.quotient(amount.clone(), small.inner, small.value, 1, RADIX - 1)?;
        let product = self.binary(Operation::Mul, r, weight.clone())?;
        let (extra, _) = self.quotient(product, small.inner, small.value, 1, RADIX - 1)?;
        let base = self.binary(Operation::Mul, q, weight.clone())?;
        let full = self.binary(Operation::Add, base, extra)?;
        self.narrow(full, plan);

        // Since y < K <= d, the quotient of x*y by d always
        // fits u128. Sierra still verifies the division witnesses.
        self.block = large.block;
        let product = self.binary(Operation::Mul, amount, weight)?;
        let (value, _) = self.quotient(product, large.inner, large.value, RADIX, u128::MAX)?;
        let result = self.extend(value, self.db.core_info().u128);
        self.finish(Some(result), plan);
        Some(())
    }
}
