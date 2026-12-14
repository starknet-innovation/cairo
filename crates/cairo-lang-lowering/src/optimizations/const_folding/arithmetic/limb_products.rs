//! A wide product with a strict unsigned field bound needs neither
//! a multiplication hint nor a separate 256-bit verifier. Preserve
//! both limbs and leave every consumer, including overflow tests,
//! in its original order.
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_utils::Intern;
use num_bigint::BigInt;
use salsa::Database;

use super::super::super::{ConstFoldingContext, Target, guarantee};
use super::{Branches, Emitter};
use crate::analysis::UseLocation;
use crate::analysis::use_sites::UseSites;
use crate::ids::SemanticFunctionIdEx;
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{BlockId, Lowered, Statement, StatementCall, StatementConst, VarUsage, VariableId};

struct Site {
    block: BlockId,
    inputs: [VariableId; 2],
    outputs: [VariableId; 3],
}

#[derive(Default)]
pub(in crate::optimizations::const_folding) struct Splits(Vec<Site>);

impl Splits {
    pub(in crate::optimizations::const_folding) fn consider<'db>(
        &mut self,
        ctx: &ConstFoldingContext<'db, '_>,
        block: BlockId,
        c: &StatementCall<'db>,
    ) {
        let (&[x, y], &[hi, lo, token]) = (c.inputs.as_slice(), c.outputs.as_slice()) else {
            return;
        };
        if !Target::get(ctx.db).prefers_word_product()
            || [x.var_id, y.var_id, hi, lo]
                .iter()
                .any(|v| ctx.variables[*v].ty != ctx.db.core_info().u128)
        {
            return;
        }
        let (Some(a), Some(b)) = (ctx.operand(x), ctx.operand(y)) else { return };
        // Smaller products use the existing bounded arithmetic path.
        // Every accepted product is strictly less than 2^251 < PRIME.
        if a.source.is_none() && b.source.is_none()
            || a.bounds.hi.checked_mul(b.bounds.hi).is_some()
            || (BigInt::from(a.bounds.hi) * b.bounds.hi).bits() > 251
        {
            return;
        }
        self.0.push(Site { block, inputs: [x.var_id, y.var_id], outputs: [hi, lo, token] });
    }

    /// Recheck each pair after earlier statement edits. No token
    /// escapes, and every unselected statement is emitted in order.
    pub(in crate::optimizations::const_folding) fn apply<'db>(
        self,
        db: &'db dyn Database,
        lowered: &mut Lowered<'db>,
    ) {
        if self.0.is_empty() {
            return;
        }
        let uses = UseSites::analyze(lowered);
        let [product, _, verify] = guarantee::operations(db);
        let core = ModuleHelper::core(db);
        let lift = core.submodule("integer").function_id("u128_to_felt252", vec![]).lowered(db);
        let add = core.function_id("felt252_add", vec![]).lowered(db);
        let mut proposed = lowered.clone();
        for group in self.0.chunk_by(|a, b| a.block == b.block) {
            let start = group[0].block;
            let original = &lowered.blocks[start].statements;
            let block = std::mem::take(&mut proposed.blocks[start]);
            let mut skip = vec![false; original.len()];
            let mut current = start;
            let mut pending = group.iter().peekable();
            for (i, stmt) in block.statements.into_iter().enumerate() {
                if skip[i] {
                    continue;
                }
                if let Some(site) = pending.peek()
                    && let Statement::Call(c) = &stmt
                    && c.outputs.as_slice() == site.outputs
                {
                    let token = site.outputs[2];
                    let Some((UseLocation::Statement((owner, j)), 1)) = uses.use_locs(token).next()
                    else {
                        return;
                    };
                    let Statement::Call(check) = &lowered.blocks[owner].statements[j] else {
                        return;
                    };
                    if owner != start
                        || j <= i
                        || uses.use_count(token) != 1
                        || c.function != product
                        || c.with_coupon
                        || c.is_specialization_base_call
                        || !c.inputs.iter().map(|v| v.var_id).eq(site.inputs)
                        || check.function != verify
                        || check.with_coupon
                        || check.is_specialization_base_call
                        || !check.outputs.is_empty()
                        || check.inputs.len() != 1
                        || check.inputs[0].var_id != token
                    {
                        return;
                    }
                    let mut emitter =
                        Emitter { db, lowered: &mut proposed, location: c.location, lift, add };
                    current = emitter.limb_product(current, c);
                    skip[j] = true;
                    pending.next();
                } else {
                    proposed.blocks[current].statements.push(stmt);
                }
            }
            if pending.next().is_some() {
                return;
            }
            proposed.blocks[current].end = block.end;
        }
        reorganize_blocks(&mut proposed);
        if validate(&proposed).is_ok() {
            *lowered = proposed;
        }
    }
}

impl<'db> Emitter<'db, '_> {
    fn limb_product(&mut self, block: BlockId, c: &StatementCall<'db>) -> BlockId {
        let mul = ModuleHelper::core(self.db).function_id("felt252_mul", vec![]).lowered(self.db);
        let args = [0, 1].map(|i| self.field(block, self.lift, vec![c.inputs[i]]));
        let result = self.field(block, mul, args.to_vec());
        let Branches { narrow: (small, x), wide: (large, hi, lo) } = self.split(block, result);
        let limb = self.db.core_info().u128;
        let zero = self.fresh(limb);
        let literal = ConstValue::Int(0.into(), limb).intern(self.db);
        self.lowered.blocks[small]
            .statements
            .push(Statement::Const(StatementConst::new_flat(literal, zero.var_id)));
        let next = self.block();
        let [high, low] = [0, 1].map(|i| VarUsage { var_id: c.outputs[i], location: c.location });
        self.jump(small, next, [(high, zero), (low, x)]);
        self.jump(large, next, [(high, hi), (low, lo)]);
        next
    }
}
