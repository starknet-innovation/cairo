//! Promote independent zero-based totals to field values in a private loop.
//!
//! A checked unsigned counter increment on every back edge bounds the number of
//! updates by max(counter)+1. Count even the update before a failing increment.
//! No assumption about array lengths, available gas, or the number of back edges
//! actually taken is needed for this arithmetic bound. Convert back on exit.
use std::cell::OnceCell;

use cairo_lang_semantic::corelib::{self, CorelibSemantic};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeId};
use cairo_lang_utils::unordered_hash_set::UnorderedHashSet;
use num_traits::{One, Zero};
use salsa::Database;

use super::{Operation, Target, priv_const_folding_info, wide};
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::use_sites::UseSites;
use crate::analysis::{DefLocation, UseLocation};
use crate::db::LoweringGroup;
use crate::ids::{
    ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, FunctionId, GeneratedFunction,
    GeneratedFunctionKey, SemanticFunctionIdEx,
};
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, LoweringStage, MatchInfo, Statement, StatementCall, VarUsage,
    Variable, VariableArena, VariableId,
};

#[path = "advance.rs"]
pub(crate) mod advance;

fn plain(c: &StatementCall<'_>) -> bool {
    !c.with_coupon && !c.is_specialization_base_call
}

/// Generated functions are only addressable through the lowering of their
/// source function. Require one external entry and no sibling generated units.
fn zero_slots<'db>(db: &'db dyn Database, f: ConcreteFunctionWithBodyId<'db>) -> Option<Vec<bool>> {
    let ConcreteFunctionWithBodyLongId::Generated(GeneratedFunction {
        parent,
        key: GeneratedFunctionKey::Loop(_),
    }) = f.long(db)
    else {
        return None;
    };
    let id = ConcreteFunctionWithBodyId::from_semantic(db, *parent);
    let raw = db
        .priv_function_with_body_multi_lowering(id.generic(db)?.base_semantic_function(db))
        .ok()?;
    if raw.generated_lowerings.len() != 1 {
        return None;
    }
    let parent = db.lowered_body(id, LoweringStage::Monomorphized).ok()?;
    let target = f.function_id(db).ok()?;
    let mut found = None;
    for (_, block) in parent.blocks.iter() {
        for (i, stmt) in block.statements.iter().enumerate() {
            let Statement::Call(call) = stmt else { continue };
            if call.function != target {
                continue;
            }
            if found.is_some() || !plain(call) {
                return None;
            }
            let zeros = block.statements[..i]
                .iter()
                .filter_map(|s| {
                    let Statement::Const(c) = s else { return None };
                    (!c.boxed && c.value.to_int(db).is_some_and(Zero::is_zero)).then_some(c.output)
                })
                .collect::<UnorderedHashSet<_>>();
            found = Some(call.inputs.iter().map(|v| zeros.contains(&v.var_id)).collect());
        }
    }
    found
}

fn tail<'a, 'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    body: &'a Lowered<'db>,
) -> Option<&'a StatementCall<'db>> {
    let target = f.function_id(db).ok()?;
    let mut back = None;
    for (_, block) in body.blocks.iter() {
        for (i, s) in block.statements.iter().enumerate() {
            let Statement::Call(call) = s else { continue };
            if call.function != target {
                // No indirect recursion through another generated specialization.
                if let Some(other) = call.function.body(db).ok()?
                    && other.base_semantic_function(db) == f.base_semantic_function(db)
                {
                    return None;
                }
                continue;
            }
            let BlockEnd::Return(ret, _) = &block.end else { return None };
            if back.is_some()
                || !plain(call)
                || call.inputs.len() != body.parameters.len()
                || i + 1 != block.statements.len()
                || !ret.iter().map(|v| v.var_id).eq(call.outputs.iter().copied())
            {
                return None;
            }
            back = Some(call);
        }
    }
    back
}

fn definition<'a, 'db>(
    body: &'a Lowered<'db>,
    defs: &DefSites,
    id: VariableId,
) -> Option<&'a Statement<'db>> {
    let DefLocation::Statement((b, i)) = defs[id.index()]? else { return None };
    Some(&body.blocks[b].statements[i])
}

fn widened<'db>(
    db: &'db dyn Database,
    body: &Lowered<'db>,
    defs: &DefSites,
    v: VariableId,
) -> Option<VariableId> {
    let Statement::Call(c) = definition(body, defs, v)? else { return None };
    let [from] = c.inputs.as_slice() else { return None };
    (plain(c)
        && c.outputs.as_slice() == [v]
        && GenericFunctionId::Extern(c.function.get_extern(db)?.0) == db.core_info().upcast_fn)
        .then_some(from.var_id)
}

/// Require the recurrence to be exactly upcast(trim_max(counter) + 1).
/// The counter can start at any unsigned value. Zero maximizes headroom.
fn iterations<'db>(
    db: &'db dyn Database,
    body: &Lowered<'db>,
    defs: &DefSites,
    index: VariableId,
    next: VariableId,
) -> Option<u128> {
    let lib = priv_const_folding_info(db);
    let ty = body.variables[index].ty;
    let core = db.core_info();
    if ![core.u8, core.u16, core.u32, core.u64].contains(&ty) {
        return None;
    }
    let update = widened(db, body, defs, next)?;
    let Statement::Call(add) = definition(body, defs, update)? else { return None };
    let [prior, step] = add.inputs.as_slice() else { return None };
    let Statement::Const(one) = definition(body, defs, step.var_id)? else { return None };
    if !plain(add)
        || add.function.get_extern(db)?.0 != lib.bounded_int_add
        || add.outputs.as_slice() != [update]
        || one.boxed
        || !one.value.to_int(db)?.is_one()
    {
        return None;
    }
    for (_, block) in body.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        if info.function.get_extern(db).is_some_and(|(id, _)| id == lib.bounded_int_trim_max)
            && info.inputs.len() == 1
            && info.inputs[0].var_id == index
            && info.arms.len() == 2
            && info.arms[1].var_ids.as_slice() == [prior.var_id]
        {
            return lib.unsigned_interval(db, ty)?.hi.checked_add(1);
        }
    }
    None
}

/// Reuse only a closed failure block, since its incoming edge will move
/// from the loop body to the exit and no local state may leak through it.
fn closed_failure(body: &Lowered<'_>, b: BlockId) -> bool {
    let mut block = &body.blocks[b];
    // A shared panic may have a distinct arm per update. Follow the
    // forwarding edge only if it has no effects and carries no values.
    if let BlockEnd::Goto(target, remapping) = &block.end
        && remapping.is_empty()
        && block.statements.is_empty()
    {
        block = &body.blocks[*target];
    }
    let [Statement::Call(f), Statement::EnumConstruct(e)] = block.statements.as_slice() else {
        return false;
    };
    let BlockEnd::Return(ret, _) = &block.end else { return false };
    plain(f)
        && f.inputs.is_empty()
        && f.outputs.as_slice() == [e.input.var_id]
        && ret.len() == 1
        && ret[0].var_id == e.output
}

fn lift<'db>(db: &'db dyn Database, ty: TypeId<'db>) -> FunctionId<'db> {
    let core = db.core_info();
    if ty == core.i64 || ty == core.i128 {
        let name = if ty == core.i64 { "i64_to_felt252" } else { "i128_to_felt252" };
        return ModuleHelper::core(db).submodule("integer").function_id(name, vec![]).lowered(db);
    }
    let args = [ty, core.felt252].map(GenericArgumentId::Type).to_vec();
    core.upcast_fn.concretize(db, args).lowered(db)
}

/// All ordinary entries, including inlined and specialized callers, use
/// the same PostBaseline slot. Only direct recursion already has a field.
pub(crate) fn enter<'db>(
    db: &'db dyn Database,
    vars: &mut VariableArena<'db>,
    arg: &mut VarUsage<'db>,
) -> Statement<'db> {
    let location = arg.location;
    let function = lift(db, vars[arg.var_id].ty);
    let out = vars.alloc(Variable::with_default_context(db, db.core_info().felt252, location));
    let statement = Statement::Call(StatementCall {
        function,
        inputs: vec![*arg],
        outputs: vec![out],
        location,
        with_coupon: false,
        is_specialization_base_call: false,
    });
    arg.var_id = out;
    statement
}

/// Derive proof inputs from the original body. Every checked induction
/// variable bounds all updates on the unique back edge.
struct Region {
    defs: DefSites,
    uses: UseSites,
    starts: Vec<bool>,
    count: u128,
}

impl Region {
    fn analyze<'db>(
        db: &'db dyn Database,
        f: ConcreteFunctionWithBodyId<'db>,
        body: &Lowered<'db>,
        back: &StatementCall<'db>,
    ) -> Option<Self> {
        let defs = DefSiteAnalysis::analyze(body);
        let count = body
            .parameters
            .iter()
            .zip(&back.inputs)
            .filter_map(|(&index, arg)| iterations(db, body, &defs, index, arg.var_id))
            .min()?;
        Some(Self { defs, uses: UseSites::analyze(body), starts: zero_slots(db, f)?, count })
    }
}

struct Plan<'db> {
    slot: usize,
    block: BlockId,
    exit: BlockId,
    total: VarUsage<'db>,
    term: VarUsage<'db>,
    op: Operation,
}

fn plan<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    body: &Lowered<'db>,
    b: BlockId,
    back: &StatementCall<'db>,
    analysis: &OnceCell<Option<Region>>,
) -> Option<Plan<'db>> {
    let BlockEnd::Match { info: MatchInfo::Extern(cast) } = &body.blocks[b].end else {
        return None;
    };
    let lib = priv_const_folding_info(db);
    let id = cast.function.get_extern(db)?.0;
    let target = Target::get(db);
    let (signed, op) = if lib.uadd_fns.contains(&id) {
        (false, Operation::Add)
    } else if lib.iadd_fns.contains(&id) {
        (true, Operation::Add)
    } else if lib.isub_fns.contains(&id) && target.field_debit {
        (true, Operation::Sub)
    } else {
        return None;
    };
    let arity = if signed { 3 } else { 2 };
    if cast.arms.len() != arity || cast.arms.iter().any(|a| a.var_ids.len() != 1) {
        return None;
    }
    // The recurrent result must be passed directly at the same argument
    // position. This also supports term + total and ignores incidental
    // parameters that may themselves supply the term.
    let next = cast.arms[0].var_ids[0];
    let slot = back.inputs.iter().position(|x| x.var_id == next)?;
    let param = body.parameters[slot];
    let (total, term) = match cast.inputs.as_slice() {
        [total, term] if total.var_id == param => (*total, *term),
        [term, total] if op == Operation::Add && total.var_id == param => (*total, *term),
        _ => return None,
    };
    let ty = body.variables[total.var_id].ty;
    let core = db.core_info();
    let supported = if signed {
        (ty == core.i64 && target.signed64_cast) || (ty == core.i128 && target.signed128_cast)
    } else {
        ty == core.u128 || (ty == core.u64 && target.downcast)
    };
    if !supported || body.variables[term.var_id].ty != ty {
        return None;
    }
    let region = analysis.get_or_init(|| Region::analyze(db, f, body, back)).as_ref()?;
    let uses = &region.uses;
    if !*region.starts.get(slot)?
        || uses.use_count(total.var_id) != 2
        || uses.use_count(next) != 1
        || cast.arms[1..]
            .iter()
            .any(|arm| uses.use_count(arm.var_ids[0]) != 0 || !closed_failure(body, arm.block_id))
    {
        return None;
    }
    let source = widened(db, body, &region.defs, term.var_id)?;
    let source_ty = body.variables[source].ty;
    let bounded = if signed {
        // Signed widening and product witnesses may straddle zero. Both
        // underflow and overflow must be impossible at every prefix.
        let amount = lib.signed_interval(db, source_ty)?;
        let limit = lib.signed_interval(db, ty)?;
        limit.includes(amount.prefixes(op, region.count)?)
    } else {
        let amount = lib.unsigned_interval(db, source_ty)?.hi;
        let limit = lib.unsigned_interval(db, ty)?.hi;
        amount <= limit / region.count
    };
    if !bounded {
        return None;
    }
    // Exactly one terminal observer and one update. The next value
    // has only the recursive use. Neither can feed a sibling update.
    let exit = uses.use_locs(total.var_id).find_map(|(location, _)| {
        let UseLocation::Statement((id, i)) = location else { return None };
        let block = &body.blocks[id];
        (matches!(block.end, BlockEnd::Return(..))
            && matches!(block.statements[i], Statement::StructConstruct(_)))
        .then_some(id)
    })?;
    Some(Plan { slot, block: b, exit, total, term, op })
}

/// Replace the update in place. Chain projections by moving the
/// terminal sequence to the success block. No observable operation
/// moves across a reachable failure.
fn apply<'db>(
    db: &'db dyn Database,
    body: &Lowered<'db>,
    out: &mut Lowered<'db>,
    plan: Plan<'db>,
    exit: BlockId,
) -> Option<BlockId> {
    let Plan { slot, block: b, total, term, op, .. } = plan;
    let BlockEnd::Match { info: MatchInfo::Extern(cast) } = &body.blocks[b].end else {
        return None;
    };
    let core = db.core_info();
    let ty = body.variables[total.var_id].ty;
    let signed = ty == core.i64 || ty == core.i128;
    let mut cast = cast.clone();
    let next = cast.arms[0].var_ids[0];
    let field = core.felt252;
    out.signature.params[slot] = field;
    out.variables[total.var_id] = Variable::with_default_context(db, field, total.location);
    out.variables[next] = Variable::with_default_context(db, field, cast.location);
    let name = if op == Operation::Sub { "felt252_sub" } else { "felt252_add" };
    let update = ModuleHelper::core(db).function_id(name, vec![]).lowered(db);
    let site = (b, cast.location);
    let delta = wide::call(db, out, site, lift(db, ty), vec![term], field);
    out.blocks[b].statements.push(Statement::Call(StatementCall {
        function: update,
        inputs: vec![total, delta],
        outputs: vec![next],
        location: cast.location,
        with_coupon: false,
        is_specialization_base_call: false,
    }));
    out.blocks[b].end = BlockEnd::Goto(cast.arms[0].block_id, Default::default());

    let restored = out.variables.alloc(body.variables[total.var_id].clone());
    let mut success = std::mem::take(&mut out.blocks[exit]);
    for stmt in &mut success.statements {
        if let Statement::StructConstruct(s) = stmt {
            for input in &mut s.inputs {
                if input.var_id == total.var_id {
                    input.var_id = restored;
                }
            }
        }
    }
    cast.inputs = vec![total];
    let success = out.blocks.push(success);
    cast.arms[0].block_id = success;
    cast.arms[0].var_ids[0] = restored;
    if ty == core.u128 {
        let (split, selectors) = wide::split(db);
        cast.function = split;
        for (arm, selector) in cast.arms.iter_mut().zip(selectors) {
            arm.arm_selector = selector;
        }
        cast.arms[1].var_ids.push(out.variables.alloc(body.variables[total.var_id].clone()));
    } else {
        cast.function = if signed {
            // Neither failure is reachable. Keep the original closed
            // underflow block for the checked projection's None branch.
            cast.arms.truncate(2);
            let name =
                if ty == core.i64 { "i64_try_from_felt252" } else { "i128_try_from_felt252" };
            ModuleHelper::core(db).submodule("integer").function_id(name, vec![]).lowered(db)
        } else {
            let args = [field, ty].map(GenericArgumentId::Type).to_vec();
            core.downcast_fn.concretize(db, args).lowered(db)
        };
        cast.arms[0].arm_selector =
            MatchArmSelector::VariantId(corelib::option_some_variant(db, ty));
        cast.arms[1].arm_selector =
            MatchArmSelector::VariantId(corelib::option_none_variant(db, ty));
        cast.arms[1].var_ids.clear();
    }
    out.blocks[exit].end = BlockEnd::Match { info: MatchInfo::Extern(cast) };
    Some(success)
}

/// Both sides of the private signature change consult this query.
#[salsa::tracked(returns(ref))]
pub(crate) fn proposed<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
) -> Option<(Vec<usize>, Lowered<'db>)> {
    let target = Target::get(db);
    if db.optimizations().skip_const_folding()
        || !target.upcast
        || !target.field_sum
        || target.max_materializations > 2
    {
        return None;
    }
    let body = db.lowered_body(f, LoweringStage::PostBaseline).ok()?;
    let core = db.core_info();
    if !body
        .parameters
        .iter()
        .any(|&x| [core.u64, core.u128, core.i64, core.i128].contains(&body.variables[x].ty))
    {
        return None;
    }
    let back = tail(db, f, body)?;
    let analysis = OnceCell::new();
    let plans = body
        .blocks
        .iter()
        .filter_map(|(b, _)| plan(db, f, body, b, back, &analysis))
        .collect::<Vec<_>>();
    if plans.is_empty() {
        return None;
    }
    let mut out = body.clone();
    let mut exits = body.blocks.iter().map(|(b, _)| b).collect::<Vec<_>>();
    let mut slots = Vec::with_capacity(plans.len());
    for plan in plans {
        let destination = &mut exits[plan.exit.0];
        slots.push(plan.slot);
        *destination = apply(db, body, &mut out, plan, *destination)?;
    }
    reorganize_blocks(&mut out);
    validate(&out).ok()?;
    Some((slots, out))
}
