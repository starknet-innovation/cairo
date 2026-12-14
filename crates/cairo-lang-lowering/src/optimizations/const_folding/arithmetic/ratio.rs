//! Plan a full wide-product, quotient and fallible narrowing together.
//! All inputs of a chosen site are available at the original call.
//! No partial caller operation is moved, including conversion arguments.
use cairo_lang_semantic::corelib::{self, CorelibSemantic, bounded_int_ty, core_nonzero_ty};
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeId};
use cairo_lang_utils::Intern;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use salsa::Database;

use super::{Operation, Target, bounded_function, names};
use crate::analysis::DefLocation;
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{FunctionId, LocationId, SemanticFunctionIdEx};
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    Block, BlockEnd, BlockId, Lowered, MatchArm, MatchExternInfo, MatchInfo, Statement,
    StatementCall, StatementConst, StatementEnumConstruct, StatementStructConstruct, VarRemapping,
    VarUsage, Variable, VariableId,
};

#[path = "ratio_inline.rs"]
mod inline;
#[path = "mixed_product.rs"]
mod mixed;
#[path = "ratio_runtime.rs"]
mod runtime;
#[path = "ratio_shape.rs"]
mod shape;

const RADIX: u128 = 1 << 64;

#[derive(Clone, Copy)]
enum Factor<'db> {
    Narrow(VarUsage<'db>),
    Full(VarUsage<'db>),
    Constant(u64),
}

#[derive(Clone, Copy)]
enum Rounding<'db> {
    Floor(FunctionId<'db>),
    Ceiling,
}

enum Denominator<'db> {
    Literal(u128),
    Runtime(VarUsage<'db>),
}

enum Divisor<'db> {
    Fixed(u128),
    Runtime(runtime::Input<'db>),
}

struct Plan<'db> {
    block: BlockId,
    location: LocationId<'db>,
    amount: Factor<'db>,
    factor: Factor<'db>,
    divisor: Divisor<'db>,
    private: Option<[VariableId; 2]>,
    rounded: bool,
    next: BlockId,
    output: VariableId,
}

fn candidate<'a, 'db>(
    lowered: &'a Lowered<'db>,
    b: BlockId,
    limb: TypeId<'db>,
    word: TypeId<'db>,
) -> Option<&'a StatementCall<'db>> {
    let Statement::Call(call) = lowered.blocks[b].statements.last()? else { return None };
    let expected = match call.inputs.len() {
        3 => limb,
        2 if lowered.blocks[b].statements.len() >= 3 => word,
        _ => return None,
    };
    (call.outputs.len() == 1
        && !call.with_coupon
        && !call.is_specialization_base_call
        && call.inputs.iter().all(|v| lowered.variables[v.var_id].ty == expected))
    .then_some(call)
}

struct Context<'db, 'a> {
    db: &'db dyn Database,
    lowered: &'a Lowered<'db>,
    defs: DefSites,
    uses: UseSites,
    preds: Vec<usize>,
}

impl<'db> Context<'db, '_> {
    fn definition(&self, value: VariableId) -> Option<&Statement<'db>> {
        let DefLocation::Statement((b, i)) = self.defs[value.index()]? else { return None };
        Some(&self.lowered.blocks[b].statements[i])
    }

    fn constant(&self, value: VariableId) -> Option<u64> {
        let Statement::Const(c) = self.definition(value)? else { return None };
        if c.boxed {
            return None;
        }
        c.value.to_int(self.db)?.to_u64()
    }

    fn factor(&self, value: VariableId) -> Option<Factor<'db>> {
        if let Some(n) = self.constant(value) {
            return Some(Factor::Constant(n));
        }
        let Statement::Call(call) = self.definition(value)? else { return None };
        let [arg] = call.inputs.as_slice() else { return None };
        let info = self.db.core_info();
        let ty = self.lowered.variables[arg.var_id].ty;
        if ![info.u8, info.u16, info.u32, info.u64].contains(&ty)
            || call.outputs.as_slice() != [value]
            || call.with_coupon
            || call.is_specialization_base_call
        {
            return None;
        }
        shape::widen(self.db, call.function, ty)?;
        Some(self.constant(arg.var_id).map(Factor::Constant).unwrap_or(Factor::Narrow(*arg)))
    }

    fn plan(&self, b: BlockId) -> Option<Plan<'db>> {
        let db = self.db;
        let limb = db.core_info().u128;
        let word = db.core_info().u256;
        let call = candidate(self.lowered, b, limb, word)?;
        let option = corelib::core_option_ty(db, limb);
        let projected = if call.inputs.len() == 2 { word } else { option };
        let (next, tuple, value) =
            shape::projection(db, self.lowered, b, call.outputs[0], projected)?;
        if self.preds[next.0] != 1
            || self.uses.use_count(tuple) != 1
            || self.uses.use_count(call.outputs[0]) != 1
        {
            return None;
        }
        let ([x, y, d], private, output) = match *call.inputs.as_slice() {
            [x, y, d] => ([x, y, d], None, value),
            [p, r] => {
                let (inputs, result) = self.inline(b, call, next, value)?;
                (inputs, Some([p.var_id, r.var_id]), result)
            }
            _ => return None,
        };
        let denominator = self.denominator(d)?;
        let (amount, factor) = if let Some(c) = self.factor(y.var_id) {
            (x, c)
        } else if let Some(c) = self.factor(x.var_id) {
            (y, c)
        } else if (private.is_some() || matches!(denominator, Denominator::Literal(_)))
            && ![x, y]
                .into_iter()
                .any(|v| matches!(self.definition(v.var_id), Some(Statement::Const(_))))
        {
            // General helpers are optimized once in their own body. A
            // caller's fixed scale removes the entire runtime partition.
            (x, Factor::Full(y))
        } else {
            return None;
        };
        if matches!(factor, Factor::Constant(0 | 1)) || self.constant(amount.var_id).is_some() {
            return None;
        }
        let rounding = if private.is_some() {
            Rounding::Floor(call.function)
        } else {
            shape::rounding(db, call.function)?
        };
        let divisor = match denominator {
            Denominator::Literal(0 | 1) => return None,
            Denominator::Literal(n) => {
                // Full products need a canonical split for the final
                // narrowing. Only the floor plan supports both digits.
                if matches!(factor, Factor::Full(_))
                    && (matches!(rounding, Rounding::Ceiling) || !Target::get(db).field_sum)
                {
                    return None;
                }
                Divisor::Fixed(n)
            }
            // Ceiling by zero can underflow before division. Never skip
            // this check or replace it with a zero-divisor panic.
            Denominator::Runtime(d) => {
                let Rounding::Floor(division) = rounding else { return None };
                Divisor::Runtime(self.runtime(b, division, d)?)
            }
        };
        let amount = if matches!(divisor, Divisor::Runtime(_)) {
            self.factor(amount.var_id).unwrap_or(Factor::Full(amount))
        } else {
            Factor::Full(amount)
        };
        Some(Plan {
            block: b,
            location: call.location,
            amount,
            factor,
            divisor,
            private,
            rounded: matches!(rounding, Rounding::Ceiling),
            next,
            output,
        })
    }
}

/// Each typed operation records its precise inclusive unsigned endpoints.
/// The emitted Sierra signature checks the endpoints independently.
#[derive(Clone)]
struct Term<'db> {
    value: VarUsage<'db>,
    lo: BigInt,
    hi: BigInt,
}

struct Emitter<'db, 'a> {
    db: &'db dyn Database,
    lowered: &'a mut Lowered<'db>,
    location: LocationId<'db>,
    block: BlockId,
}

impl<'db> Emitter<'db, '_> {
    fn fresh(&mut self, ty: TypeId<'db>) -> VarUsage<'db> {
        let location = self.location;
        let var_id =
            self.lowered.variables.alloc(Variable::with_default_context(self.db, ty, location));
        VarUsage { var_id, location }
    }

    fn term(&mut self, lo: BigInt, hi: BigInt) -> Term<'db> {
        let ty = bounded_int_ty(self.db, lo.clone(), hi.clone());
        Term { value: self.fresh(ty), lo, hi }
    }

    fn constant(&mut self, n: u128, nonzero: bool) -> Term<'db> {
        self.big_constant(n.into(), nonzero)
    }

    fn big_constant(&mut self, n: BigInt, nonzero: bool) -> Term<'db> {
        let db = self.db;
        let ty = bounded_int_ty(db, n.clone(), n.clone());
        let mut c = ConstValue::Int(n.clone(), ty).intern(db);
        let ty = if nonzero {
            c = ConstValue::NonZero(c).intern(db);
            core_nonzero_ty(db, ty)
        } else {
            ty
        };
        let value = self.fresh(ty);
        self.lowered.blocks[self.block]
            .statements
            .push(Statement::Const(StatementConst::new_flat(c, value.var_id)));
        Term { value, lo: n.clone(), hi: n }
    }

    fn extend(&mut self, term: Term<'db>, ty: TypeId<'db>) -> VarUsage<'db> {
        let db = self.db;
        let args = [self.ty(term.value), ty].map(GenericArgumentId::Type).to_vec();
        let upcast = db.core_info().upcast_fn.concretize(db, args).lowered(db);
        let result = self.fresh(ty);
        self.call(upcast, vec![term.value], vec![result.var_id]);
        result
    }

    fn ty(&self, value: VarUsage<'db>) -> TypeId<'db> {
        self.lowered.variables[value.var_id].ty
    }

    fn call(
        &mut self,
        function: FunctionId<'db>,
        inputs: Vec<VarUsage<'db>>,
        outputs: Vec<VariableId>,
    ) {
        self.lowered.blocks[self.block].statements.push(Statement::Call(StatementCall {
            function,
            inputs,
            outputs,
            location: self.location,
            with_coupon: false,
            is_specialization_base_call: false,
        }));
    }

    fn binary(&mut self, op: Operation, x: Term<'db>, y: Term<'db>) -> Option<Term<'db>> {
        let (lo, hi) = match op {
            Operation::Add => (x.lo + y.lo, x.hi + y.hi),
            Operation::Mul => (x.lo * y.lo, x.hi * y.hi),
            Operation::Sub => return None,
        };
        // The middle column of a mixed-radix product may use
        // 194 bits. Even its largest endpoint is below the field prime.
        if hi.bits() > 194 {
            return None;
        }
        let term = self.term(lo, hi);
        let args = [self.ty(x.value), self.ty(y.value)].map(GenericArgumentId::Type).to_vec();
        let (helper, name) = names(op);
        let function =
            bounded_function(self.db, helper, name, args, &[("Result", self.ty(term.value))])?;
        self.call(function, vec![x.value, y.value], vec![term.value.var_id]);
        Some(term)
    }

    fn divide(&mut self, x: Term<'db>, d: u128) -> Option<(Term<'db>, Term<'db>)> {
        // For a dividend below 2^192, either d < 2^122 or
        // q < 2^70. The installed small-denominator or small-quotient
        // verifier always applies, even when d is itself a scaled digit.
        if d <= 1 || (&x.hi / d).bits() > 128 {
            return None;
        }
        let rhs = bounded_int_ty(self.db, d.into(), d.into());
        let nz = self.constant(d, true);
        self.quotient(x, rhs, nz.value, d, d)
    }

    /// Inclusive mathematical bounds must match the Sierra signature.
    /// For a nonzero argument in [0, max], the minimum is one.
    fn quotient(
        &mut self,
        x: Term<'db>,
        rhs: TypeId<'db>,
        nz: VarUsage<'db>,
        min: u128,
        max: u128,
    ) -> Option<(Term<'db>, Term<'db>)> {
        if max == 0
            || min > max
            || x.hi.bits() > 192
            || (&x.hi / min.max(1)).bits() > 128
            || self.ty(nz) != core_nonzero_ty(self.db, rhs)
        {
            return None;
        }
        let q = self.term(x.lo / max, x.hi / min.max(1));
        let r = self.term(0.into(), (max - 1).into());
        self.div_rem(x.value, rhs, nz, q, r)
    }

    /// Emit the checked quotient and remainder using the precise
    /// result intervals independently derived by Sierra.
    fn div_rem(
        &mut self,
        x: VarUsage<'db>,
        rhs: TypeId<'db>,
        nz: VarUsage<'db>,
        q: Term<'db>,
        r: Term<'db>,
    ) -> Option<(Term<'db>, Term<'db>)> {
        let args = [self.ty(x), rhs].map(GenericArgumentId::Type).to_vec();
        let function = bounded_function(
            self.db,
            "DivRemHelper",
            "bounded_int_div_rem",
            args,
            &[("DivT", self.ty(q.value)), ("RemT", self.ty(r.value))],
        )?;
        self.call(function, vec![x, nz], vec![q.value.var_id, r.value.var_id]);
        Some((q, r))
    }

    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.lowered.blocks.len());
        self.lowered.blocks.push(Block::default());
        id
    }

    /// The high quotient fits in 128 bits. A one-sided downcast
    /// distinguishes exactly the original TryInto success interval.
    fn restrict(&mut self, high: Term<'db>) -> (Term<'db>, BlockId) {
        let db = self.db;
        let ty = db.core_info().u64;
        let args = [self.ty(high.value), ty].map(GenericArgumentId::Type).to_vec();
        let function = db.core_info().downcast_fn.concretize(db, args).lowered(db);
        let (ok, err) = (self.new_block(), self.new_block());
        let value = self.fresh(ty);
        let arms = vec![
            MatchArm {
                arm_selector: MatchArmSelector::VariantId(corelib::option_some_variant(db, ty)),
                block_id: ok,
                var_ids: vec![value.var_id],
            },
            MatchArm {
                arm_selector: MatchArmSelector::VariantId(corelib::option_none_variant(db, ty)),
                block_id: err,
                var_ids: vec![],
            },
        ];
        self.lowered.blocks[self.block].end = BlockEnd::Match {
            info: MatchInfo::Extern(MatchExternInfo {
                function,
                inputs: vec![high.value],
                arms,
                location: self.location,
            }),
        };
        self.block = ok;
        (Term { value, lo: 0.into(), hi: u64::MAX.into() }, err)
    }

    fn finish(&mut self, value: Option<VarUsage<'db>>, plan: &Plan<'db>) {
        let db = self.db;
        let limb = db.core_info().u128;
        let (variant, input) = match value {
            Some(input) => (corelib::option_some_variant(db, limb), input),
            None => {
                let none = corelib::option_none_variant(db, limb);
                let unit = self.fresh(none.ty);
                self.lowered.blocks[self.block].statements.push(Statement::StructConstruct(
                    StatementStructConstruct { inputs: vec![], output: unit.var_id },
                ));
                (none, unit)
            }
        };
        let output = self.fresh(corelib::core_option_ty(db, limb));
        self.lowered.blocks[self.block].statements.push(Statement::EnumConstruct(
            StatementEnumConstruct { variant, input, output: output.var_id },
        ));
        let mut remap = VarRemapping::default();
        remap.insert(plan.output, output);
        self.lowered.blocks[self.block].end = BlockEnd::Goto(plan.next, remap);
    }

    fn operand(&mut self, factor: Factor<'db>) -> Option<Term<'db>> {
        Some(match factor {
            Factor::Full(value) => Term { value, lo: 0.into(), hi: u128::MAX.into() },
            Factor::Constant(n) => self.constant(n.into(), false),
            Factor::Narrow(value) => {
                let hi = super::super::priv_const_folding_info(self.db)
                    .unsigned_interval(self.db, self.ty(value))?
                    .hi;
                Term { value, lo: 0.into(), hi: hi.into() }
            }
        })
    }

    fn emit(&mut self, plan: Plan<'db>) -> Option<()> {
        let db = self.db;
        self.lowered.blocks[plan.block].statements.pop();
        if let Some(ids) = plan.private {
            // Keep all argument preparation and intervening effects in
            // order. Only the two private definitions are consumed here.
            self.lowered.blocks[plan.block]
                .statements
                .retain(|statement| !matches!(statement.outputs(), [out] if ids.contains(out)));
            self.lowered.blocks[plan.next].statements.drain(..2);
        } else {
            self.lowered.blocks[plan.next].statements.remove(0);
        }
        let x = self.operand(plan.amount)?;
        let y = self.operand(plan.factor)?;
        if matches!(plan.factor, Factor::Full(_)) {
            return match &plan.divisor {
                Divisor::Runtime(input) => self.digits(&plan, input, x, y),
                Divisor::Fixed(d) => self.fixed_digits(&plan, *d, x, y),
            };
        }
        let d = match &plan.divisor {
            Divisor::Fixed(n) => *n,
            Divisor::Runtime(input) => return self.weighted(&plan, input, x, y),
        };
        let mut p = self.binary(Operation::Mul, x, y)?;
        if plan.rounded {
            // x*y+d < 2^192, d>=2. Neither original check can fail.
            let correction = self.constant(d - 1, false);
            p = self.binary(Operation::Add, p, correction)?;
        }
        // For K=2^64 and p = h*D*K + r, floor(p/D) = h*K + floor(r/D).
        // The low quotient is always below K. The complete quotient
        // fits u128 iff h fits u64. Reject overflow before the second split.
        let (q, fail) = if (&p.hi / d).bits() <= 128 {
            (self.divide(p, d)?.0, None)
        } else {
            if !Target::get(db).downcast {
                return None;
            }
            let (high, r) = self.divide(p, d.checked_mul(RADIX)?)?;
            let (high, fail) = self.restrict(high);
            let low = self.divide(r, d)?.0;
            let weight = self.constant(RADIX, false);
            let weighted = self.binary(Operation::Mul, high, weight)?;
            (self.binary(Operation::Add, weighted, low)?, Some(fail))
        };
        if q.hi.bits() > 128 {
            return None;
        }
        let limb = db.core_info().u128;
        let args = [self.ty(q.value), limb].map(GenericArgumentId::Type).to_vec();
        let function = db.core_info().upcast_fn.concretize(db, args).lowered(db);
        let result = self.fresh(limb);
        self.call(function, vec![q.value], vec![result.var_id]);
        self.finish(Some(result), &plan);
        if let Some(block) = fail {
            self.block = block;
            self.finish(None, &plan);
        }
        Some(())
    }
}

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let target = Target::get(db);
    if db.optimizations().skip_const_folding()
        || !target.bounded_mul
        || !target.bounded_add
        || !target.bounded_div_rem
        || !target.const_as_immediate
        || !target.upcast
        || target.max_materializations > 2
    {
        return;
    }
    if let Some(replacement) = mixed::product(db, lowered) {
        *lowered = replacement;
        return;
    }
    let core = db.core_info();
    if !lowered.blocks.iter().any(|(b, _)| candidate(lowered, b, core.u128, core.u256).is_some()) {
        return;
    }
    let ctx = Context {
        db,
        lowered,
        defs: DefSiteAnalysis::analyze(lowered),
        uses: UseSites::analyze(lowered),
        preds: compute_predecessor_counts(lowered),
    };
    let mut proposed = None;
    for (b, _) in lowered.blocks.iter() {
        let Some(plan) = ctx.plan(b) else { continue };
        let copy = proposed.get_or_insert_with(|| lowered.clone());
        let mut emitter = Emitter { db, lowered: copy, block: b, location: plan.location };
        if emitter.emit(plan).is_none() {
            return;
        }
    }
    if let Some(mut copy) = proposed {
        reorganize_blocks(&mut copy);
        if validate(&copy).is_ok() {
            *lowered = copy;
        }
    }
}
