//! Recover unsigned distances using a single signed difference and sign proof.
//! A failed x - y gives x < y. A subsequent y - x on exactly the same
//! operands can only succeed. Keeping the *signed* first difference gives
//! both branches typed witnesses, even if the two continuations differ.
//! The intervening block must have no observable work, and no use of
//! the unsigned wrapped result may survive.
use cairo_lang_semantic::corelib::{self, bounded_int_ty};
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector};
use cairo_lang_utils::Intern;
use num_bigint::BigInt;
use salsa::Database;

use super::{ConstFoldingContext, Target, bounded_function, merge};
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::ids::ConcreteFunctionWithBodyId;
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, Lowered, MatchArm, MatchExternInfo, MatchInfo, Statement, StatementCall,
    StatementConst, VarUsage, Variable,
};

pub(crate) fn fold<'db>(
    db: &'db dyn Database,
    function: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) {
    let t = Target::get(db);
    if !t.constrain
        || !t.const_as_immediate
        || !t.bounded_sub
        || !t.upcast
        || t.max_materializations > 2
    {
        return;
    }
    let lib = super::super::priv_const_folding_info(db);
    let mut analysis = None;
    let mut edits = vec![];
    for (id, block) in lowered.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Extern(first) } = &block.end else { continue };
        let [ok, err] = first.arms.as_slice() else { continue };
        let mid = &lowered.blocks[err.block_id];
        let BlockEnd::Match { info: MatchInfo::Extern(second) } = &mid.end else { continue };
        let [reverse, failed] = second.arms.as_slice() else { continue };
        let ([x, y], [b, a]) = (first.inputs.as_slice(), second.inputs.as_slice()) else {
            continue;
        };
        if first.function != second.function
            || !mid.statements.is_empty()
            || x.var_id != a.var_id
            || y.var_id != b.var_id
            || x.var_id == y.var_id
            || !first
                .function
                .get_extern(db)
                .is_some_and(|(id, args)| args.is_empty() && lib.usub_fns.contains(&id))
        {
            continue;
        }
        let ty = lowered.variables[x.var_id].ty;
        let (preds, uses, removed) = analysis.get_or_insert_with(|| {
            (
                compute_predecessor_counts(lowered),
                UseSites::analyze(lowered),
                vec![false; lowered.blocks.len()],
            )
        });
        if removed[id.0]
            || err.block_id.0 <= id.0
            || ty != lowered.variables[y.var_id].ty
            || [ok, err, reverse, failed].iter().any(|arm| {
                arm.var_ids.len() != 1
                    || lowered.variables[arm.var_ids[0]].ty != ty
                    || preds[arm.block_id.0] != 1
            })
            || uses.use_count(err.var_ids[0]) != 0
            || uses.use_count(ok.var_ids[0]) == 0
            || uses.use_count(reverse.var_ids[0]) == 0
        {
            continue;
        }
        removed[err.block_id.0] = true;
        edits.push(id);
    }
    if edits.is_empty() {
        return;
    }
    let mut candidate = lowered.clone();
    let ctx = ConstFoldingContext::new(db, function, &mut candidate.variables);
    for id in edits {
        let BlockEnd::Match { info: MatchInfo::Extern(first) } = &lowered.blocks[id].end else {
            return;
        };
        let [ok, err] = first.arms.as_slice() else { return };
        let BlockEnd::Match { info: MatchInfo::Extern(second) } = &lowered.blocks[err.block_id].end
        else {
            return;
        };
        let reverse = &second.arms[0];
        let ty = ctx.variables[ok.var_ids[0]].ty;
        let Some(range) = ctx.unsigned_interval(ty) else { return };
        if range.lo != 0 || range.hi > u128::from(u64::MAX) {
            continue;
        }
        let max = BigInt::from(range.hi);
        let diff = bounded_int_ty(db, -&max, max.clone());
        let negative = bounded_int_ty(db, -&max, (-1).into());
        let nonnegative = bounded_int_ty(db, 0.into(), max.clone());
        let positive = bounded_int_ty(db, 1.into(), max);
        let zero = bounded_int_ty(db, 0.into(), 0.into());
        let sub = |a, b, r| {
            bounded_function(
                db,
                "SubHelper",
                "bounded_int_sub",
                vec![GenericArgumentId::Type(a), GenericArgumentId::Type(b)],
                &[("Result", r)],
            )
        };
        let Some(subtract) = sub(ty, ty, diff) else { return };
        let Some(negate) = sub(zero, negative, positive) else { return };
        let args = vec![
            GenericArgumentId::Type(diff),
            GenericArgumentId::Constant(ConstValue::Int(0.into(), ctx.felt252).intern(db)),
        ];
        let Some(constrain) = bounded_function(
            db,
            "ConstrainHelper",
            "bounded_int_constrain",
            args,
            &[("LowT", negative), ("HighT", nonnegative)],
        ) else {
            return;
        };
        let location = first.location;
        let [d, lo, hi, z, p] = [diff, negative, nonnegative, zero, positive]
            .map(|ty| ctx.variables.alloc(Variable::with_default_context(db, ty, location)));
        let usage = |var_id| VarUsage { var_id, location };
        let call = |function, inputs, out| {
            Statement::Call(StatementCall {
                function,
                inputs,
                outputs: vec![out],
                location,
                with_coupon: false,
                is_specialization_base_call: false,
            })
        };
        let arm = |variant, block_id, value| MatchArm {
            arm_selector: MatchArmSelector::VariantId(variant),
            block_id,
            var_ids: vec![value],
        };
        candidate.blocks[id].statements.push(call(subtract, first.inputs.clone(), d));
        candidate.blocks[id].end = BlockEnd::Match {
            info: MatchInfo::Extern(MatchExternInfo {
                function: constrain,
                inputs: vec![usage(d)],
                location,
                arms: vec![
                    arm(
                        corelib::result_ok_variant(db, negative, nonnegative),
                        reverse.block_id,
                        lo,
                    ),
                    arm(corelib::result_err_variant(db, negative, nonnegative), ok.block_id, hi),
                ],
            }),
        };
        candidate.blocks[ok.block_id]
            .statements
            .insert(0, merge::upcast(&ctx, usage(hi), ty, ok.var_ids[0]));
        candidate.blocks[reverse.block_id].statements.splice(
            0..0,
            [
                Statement::Const(StatementConst::new_flat(
                    ConstValue::Int(0.into(), zero).intern(db),
                    z,
                )),
                call(negate, vec![usage(z), usage(lo)], p),
                merge::upcast(&ctx, usage(p), ty, reverse.var_ids[0]),
            ],
        );
    }
    reorganize_blocks(&mut candidate);
    if validate(&candidate).is_ok() {
        *lowered = candidate;
    }
}
