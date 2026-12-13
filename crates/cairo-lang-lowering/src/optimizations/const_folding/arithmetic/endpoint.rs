//! When only one mathematical result lies outside a signed type, a
//! bounded computation and an endpoint test suffice. Preserve the exact
//! wrapped value on that arm, including where it is returned to the user.
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{bounded_int_ty, get_enum_concrete_variant};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector};
use cairo_lang_utils::Intern;
use num_bigint::BigInt;
use salsa::Database;

use super::{ConstFoldingContext, Operation, Target, bounded_function, merge, names, signed};
use crate::analysis::forward::compute_predecessor_counts;
use crate::ids::ConcreteFunctionWithBodyId;
use crate::optimizations::reorder_statements::reorder_statements;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, MatchArm, MatchExternInfo, MatchInfo, Statement, StatementCall,
    StatementConst, VarUsage, Variable,
};

/// Arbitrary precision is necessary for the two points immediately
/// outside i128. Sierra bounds use inclusive endpoints.
struct Split {
    lo: BigInt,
    hi: BigInt,
    upper: bool,
}

impl Split {
    fn plan(
        op: Operation,
        (a, b): (&BigInt, &BigInt),
        (c, d): (&BigInt, &BigInt),
        (min, max): (&BigInt, &BigInt),
        target: Target,
    ) -> Option<Self> {
        if !target.upcast
            || !target.const_as_immediate
            || target.max_materializations > 2
            || a > b
            || c > d
            || a < min
            || b > max
            || c < min
            || d > max
        {
            return None;
        }
        let (lo, hi) = match op {
            Operation::Add if target.bounded_add => (a + c, b + d),
            Operation::Sub if target.bounded_sub => (a - d, b - c),
            _ => return None,
        };
        if lo >= hi {
            return None;
        }
        if target.trim_max && hi == max + 1 && &lo >= min {
            Some(Self { lo, hi, upper: true })
        } else if target.trim_min && lo == min - 1 && &hi <= max {
            Some(Self { lo, hi, upper: false })
        } else {
            None
        }
    }
}

struct Edit<'db> {
    operations: Vec<Statement<'db>>,
    branch: MatchExternInfo<'db>,
    success: Statement<'db>,
    failure: Statement<'db>,
}

fn plan<'db>(
    ctx: &mut ConstFoldingContext<'db, '_>,
    facts: &signed::Witnesses<'db>,
    info: &MatchExternInfo<'db>,
    preds: &[usize],
) -> Option<Edit<'db>> {
    let db = ctx.db;
    let lib = ctx.libfunc_info;
    let (id, args) = info.function.get_extern(db)?;
    if !args.is_empty() {
        return None;
    }
    let op = if lib.iadd_fns.contains(&id) {
        Operation::Add
    } else if lib.isub_fns.contains(&id) {
        Operation::Sub
    } else {
        return None;
    };
    let [ok, low, high] = info.arms.as_slice() else { return None };
    let &[out] = ok.var_ids.as_slice() else { return None };
    let ty = ctx.variables[out].ty;
    let [x, y] = info.inputs.as_slice() else { return None };
    if ctx.variables[x.var_id].ty != ty
        || ctx.variables[y.var_id].ty != ty
        || signed::primitive(ctx, ty)?.lo >= 0
    {
        return None;
    }
    let left = facts.endpoint_term(ctx, *x)?;
    let right = facts.endpoint_term(ctx, *y)?;
    let (a, b) = (left.ty, right.ty);
    let bounds = |t| lib.integer_endpoints(db, t);
    let (min, max) = bounds(ty)?;
    let split = Split::plan(op, bounds(a)?, bounds(b)?, (min, max), Target::get(db))?;
    let (failure, wrapped, trait_name, fn_name, good_ty) = if split.upper {
        (
            high,
            min,
            "TrimMaxHelper",
            "bounded_int_trim_max",
            bounded_int_ty(db, split.lo.clone(), max.clone()),
        )
    } else {
        (
            low,
            max,
            "TrimMinHelper",
            "bounded_int_trim_min",
            bounded_int_ty(db, min.clone(), split.hi.clone()),
        )
    };
    let &[error] = failure.var_ids.as_slice() else { return None };
    if ctx.variables[error].ty != ty || preds[ok.block_id.0] != 1 || preds[failure.block_id.0] != 1
    {
        return None;
    }
    let full = bounded_int_ty(db, split.lo, split.hi);
    let (helper, name) = names(op);
    let operation = bounded_function(
        db,
        helper,
        name,
        vec![GenericArgumentId::Type(a), GenericArgumentId::Type(b)],
        &[("Result", full)],
    )?;
    let trim = bounded_function(
        db,
        trait_name,
        fn_name,
        vec![GenericArgumentId::Type(full)],
        &[("Target", good_ty)],
    )?;
    let location = info.location;
    let value = ctx.variables.alloc(Variable::with_default_context(db, full, location));
    let reduced = ctx.variables.alloc(Variable::with_default_context(db, good_ty, location));
    let selector = |name| {
        MatchArmSelector::VariantId(get_enum_concrete_variant(
            db,
            ModuleHelper::core(db).submodule("internal").id,
            SmolStrId::from(db, "OptionRev"),
            vec![GenericArgumentId::Type(good_ty)],
            SmolStrId::from(db, name),
        ))
    };
    let constant = ConstValue::Int(wrapped.clone(), ty).intern(db);
    let mut operations = Vec::with_capacity(2);
    let inputs = [left, right].map(|arg| arg.materialize(ctx, location, &mut operations));
    operations.push(Statement::Call(StatementCall {
        function: operation,
        inputs: inputs.to_vec(),
        outputs: vec![value],
        location,
        with_coupon: false,
        is_specialization_base_call: false,
    }));
    Some(Edit {
        operations,
        branch: MatchExternInfo {
            function: trim,
            inputs: vec![VarUsage { var_id: value, location }],
            location,
            arms: vec![
                MatchArm {
                    arm_selector: selector("None"),
                    block_id: failure.block_id,
                    var_ids: vec![],
                },
                MatchArm {
                    arm_selector: selector("Some"),
                    block_id: ok.block_id,
                    var_ids: vec![reduced],
                },
            ],
        },
        success: merge::upcast(ctx, VarUsage { var_id: reduced, location }, ty, out),
        failure: Statement::Const(StatementConst::new_flat(constant, error)),
    })
}

pub(crate) fn fold<'db>(
    db: &'db dyn Database,
    function: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) {
    let lib = super::super::priv_const_folding_info(db);
    if !lowered.blocks.iter().any(|(_, b)| {
        let BlockEnd::Match { info: MatchInfo::Extern(e) } = &b.end else { return false };
        e.arms.len() == 3
            && e.function
                .get_extern(db)
                .is_some_and(|(id, _)| lib.iadd_fns.contains(&id) || lib.isub_fns.contains(&id))
    }) {
        return;
    }
    let preds = compute_predecessor_counts(lowered);
    let mut ctx = ConstFoldingContext::new(db, function, &mut lowered.variables);
    let mut facts = signed::Witnesses::default();
    let mut changed = false;
    for i in 0..lowered.blocks.len() {
        let block = &lowered.blocks[BlockId(i)];
        for stmt in &block.statements {
            if let Statement::Const(c) = stmt
                && !c.boxed
            {
                ctx.var_info.insert(c.output, super::super::VarInfo::Const(c.value).into());
            } else if let Statement::Call(c) = stmt
                && c.inputs.len() == 1
                && c.outputs.len() == 1
                && c.function.get_extern(db).is_some_and(|(id, _)| lib.upcast_fns.contains(&id))
            {
                facts.widen(&ctx, c);
            }
        }
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        let Some(edit) = plan(&mut ctx, &facts, info, &preds) else { continue };
        let arms = &edit.branch.arms;
        lowered.blocks[arms[0].block_id].statements.insert(0, edit.failure);
        lowered.blocks[arms[1].block_id].statements.insert(0, edit.success);
        let block = &mut lowered.blocks[BlockId(i)];
        block.statements.extend(edit.operations);
        block.end = BlockEnd::Match { info: MatchInfo::Extern(edit.branch) };
        changed = true;
    }
    if changed {
        reorganize_blocks(lowered);
        reorder_statements(db, lowered);
    }
}
