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

    /// The upper bound is 192 bits. A canonical felt split directly
    /// classifies the Option<u128> result, even if both limbs are live.
    fn narrow(&mut self, term: Term<'db>, plan: &Plan<'db>) {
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
        self.finish(Some(result), plan);
        self.block = overflow;
        self.finish(None, plan);
    }

    pub(super) fn weighted(
        &mut self,
        plan: &Plan<'db>,
        input: &Input<'db>,
        amount: Term<'db>,
        weight: Term<'db>,
    ) -> Option<()> {
        let d = self.nonzero(input);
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
