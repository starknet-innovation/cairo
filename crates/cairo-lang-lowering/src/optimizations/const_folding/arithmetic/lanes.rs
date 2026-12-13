//! Pack independent, zero-extended lanes before implicit builtins are threaded.
//! For R = 2^64, rev128(x + R*y) = R*rev64(x) + rev64(y).
//! The first split therefore supplies both original quotients. Both original
//! remainders are zero, even when the caller explicitly observes them.
use cairo_lang_semantic::corelib::{CorelibSemantic, bounded_int_ty, core_nonzero_ty};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_utils::Intern;
use salsa::Database;

use super::{ConstFoldingContext, Interval, Operand, Operation, Target, merge};
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::use_sites::UseSites;
use crate::analysis::{DefLocation, UseLocation};
use crate::ids::{ConcreteFunctionWithBodyId, FunctionId, SemanticFunctionIdEx};
use crate::optimizations::validate::validate;
use crate::{BlockId, Lowered, Statement, StatementCall, StatementConst, VarUsage, Variable};

const RADIX: u128 = 1 << 64;

#[salsa::tracked(returns(copy))]
fn reverse_id<'db>(db: &'db dyn Database) -> FunctionId<'db> {
    ModuleHelper::core(db).submodule("integer").function_id("u128_byte_reverse", vec![]).lowered(db)
}

#[derive(Clone, Copy)]
struct Lane<'db> {
    source: VarUsage<'db>,
    reverse: usize,
    split: usize,
}

fn plain_call<'a, 'db>(stmt: &'a Statement<'db>) -> Option<&'a StatementCall<'db>> {
    match stmt {
        Statement::Call(c) if !c.with_coupon && !c.is_specialization_base_call => Some(c),
        _ => None,
    }
}

struct Analysis {
    defs: DefSites,
    uses: UseSites,
}

impl Analysis {
    fn lane<'db>(
        &self,
        ctx: &ConstFoldingContext<'db, '_>,
        block: BlockId,
        code: &[Statement<'db>],
        reverse: usize,
    ) -> Option<Lane<'db>> {
        let db = ctx.db;
        let call = plain_call(&code[reverse])?;
        let ([x], &[out]) = (call.inputs.as_slice(), call.outputs.as_slice()) else { return None };
        let DefLocation::Statement((b, i)) = self.defs[x.var_id.index()]? else { return None };
        if b != block || i >= reverse || self.uses.use_count(out) != 1 {
            return None;
        }
        let cast = plain_call(&code[i])?;
        let [source] = cast.inputs.as_slice() else { return None };
        let ty = |v: crate::VariableId| ctx.variables[v].ty;
        if GenericFunctionId::Extern(cast.function.get_extern(db)?.0) != db.core_info().upcast_fn
            || ty(x.var_id) != db.core_info().u128
            || ty(out) != db.core_info().u128
            || ctx.unsigned_interval(ty(source.var_id))?.hi >= RADIX
        {
            return None;
        }
        let (UseLocation::Statement((b, split)), _) = self.uses.use_locs(out).next()? else {
            return None;
        };
        if b != block || split <= reverse {
            return None;
        }
        let div = plain_call(&code[split])?;
        let ([lhs, rhs], &[q, r]) = (div.inputs.as_slice(), div.outputs.as_slice()) else {
            return None;
        };
        let (id, args) = div.function.get_extern(db)?;
        let half = bounded_int_ty(db, 0.into(), (RADIX - 1).into());
        let divisor = bounded_int_ty(db, RADIX.into(), RADIX.into());
        if !ctx.div_rem_fns.contains(&id)
            || args.is_empty()
            || lhs.var_id != out
            || ty(rhs.var_id) != core_nonzero_ty(db, divisor)
            || ty(q) != half
            || ty(r) != half
        {
            return None;
        }
        Some(Lane { source: *source, reverse, split })
    }

    // The second input already dominates its own upcast. Within the same
    // block only intervening definitions could make it unavailable earlier.
    fn ready(&self, b: BlockId, at: usize, lane: Lane<'_>) -> bool {
        match self.defs[lane.source.var_id.index()] {
            Some(DefLocation::Statement((block, i))) => block != b || i < at,
            Some(DefLocation::BlockEntry(_)) => true,
            None => false,
        }
    }
}

fn pack<'db>(
    ctx: &mut ConstFoldingContext<'db, '_>,
    code: &[Statement<'db>],
    a: Lane<'db>,
    b: Lane<'db>,
    edits: &mut [Option<Vec<Statement<'db>>>],
) -> Option<()> {
    let db = ctx.db;
    let mut rev = plain_call(&code[a.reverse])?.clone();
    let mut div = plain_call(&code[a.split])?.clone();
    let second = plain_call(&code[b.split])?;
    let loc = rev.location;
    let mut prefix = vec![];
    let k = Operand {
        source: None,
        ty: bounded_int_ty(db, RADIX.into(), RADIX.into()),
        bounds: Interval { lo: RADIX, hi: RADIX },
    };
    let product =
        ctx.emit_bounded(Operation::Mul, [ctx.operand(b.source)?, k], u128::MAX, loc, &mut prefix)?;
    let packed = ctx.emit_bounded(
        Operation::Add,
        [ctx.operand(a.source)?, ctx.operand(product)?],
        u128::MAX,
        loc,
        &mut prefix,
    )?;
    let ty = db.core_info().u128;
    let wide = ctx.variables.alloc(Variable::with_default_context(db, ty, loc));
    prefix.push(merge::upcast(ctx, packed, ty, wide));
    rev.inputs[0].var_id = wide;
    prefix.push(Statement::Call(rev));
    let zero = ConstValue::Int(0.into(), ctx.variables[div.outputs[1]].ty).intern(db);
    let restore = |id| Statement::Const(StatementConst::new_flat(zero, id));
    let remainder = restore(div.outputs[1]);
    div.outputs[1] = second.outputs[0];
    edits[a.reverse] = Some(prefix);
    edits[a.split] = Some(vec![Statement::Call(div), remainder]);
    edits[b.reverse] = Some(vec![]);
    edits[b.split] = Some(vec![restore(second.outputs[1])]);
    Some(())
}

pub(crate) fn fold<'db>(
    db: &'db dyn Database,
    function: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) {
    let reverse = reverse_id(db);
    let candidate = |s: &Statement<'db>| matches!(s, Statement::Call(c) if c.function == reverse);
    if !lowered
        .blocks
        .iter()
        .any(|(_, b)| b.statements.iter().filter(|s| candidate(s)).nth(1).is_some())
    {
        return;
    }
    let target = Target::get(db);
    if !target.bounded_div_rem || !target.upcast || !target.bounded_add || !target.bounded_mul {
        return;
    }
    let analysis =
        Analysis { defs: DefSiteAnalysis::analyze(lowered), uses: UseSites::analyze(lowered) };
    let mut ctx = ConstFoldingContext::new(db, function, &mut lowered.variables);
    for n in 0..lowered.blocks.len() {
        let block = BlockId(n);
        let code = &mut lowered.blocks[block].statements;
        let mut pending: Option<Lane<'db>> = None;
        let mut edits = vec![];
        for (i, s) in code.iter().enumerate() {
            if !candidate(s) {
                continue;
            }
            let Some(next) = analysis.lane(&ctx, block, code, i) else { continue };
            if let Some(first) = pending.take()
                && first.split < next.split
                && analysis.ready(block, first.reverse, next)
            {
                if edits.is_empty() {
                    edits.resize_with(code.len(), || None);
                }
                if pack(&mut ctx, code, first, next, &mut edits).is_some() {
                    continue;
                }
            }
            pending = Some(next);
        }
        if !edits.is_empty() {
            let old = std::mem::take(code);
            for (stmt, edit) in old.into_iter().zip(edits) {
                if let Some(replacement) = edit {
                    code.extend(replacement)
                } else {
                    code.push(stmt)
                }
            }
        }
    }
    debug_assert!(validate(lowered).is_ok());
}
