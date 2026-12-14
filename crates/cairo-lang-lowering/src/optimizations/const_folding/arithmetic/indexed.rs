//! Promote independent zero-based totals to field values in a private loop.
//!
//! A checked unsigned counter increment on every back edge bounds the number of
//! visits by max(counter)+1. Charge every update for every visit, including
//! the visit ending in a failed increment. Never depend on cancellation.
//! No assumption about array lengths, available gas, or the number of back edges
//! actually taken is needed for this arithmetic bound. Convert back on exit.
use std::cell::OnceCell;

use cairo_lang_semantic::corelib::{self, CorelibSemantic};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeId};
use cairo_lang_utils::Intern;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use cairo_lang_utils::unordered_hash_set::UnorderedHashSet;
use num_traits::{One, Zero};
use salsa::Database;

use super::{Operation, Target, priv_const_folding_info, wide};
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::forward::compute_predecessor_counts;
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
    BlockEnd, BlockId, Lowered, LoweringStage, MatchInfo, Statement, StatementCall, StatementConst,
    VarUsage, Variable, VariableArena, VariableId,
};

#[path = "advance.rs"]
pub(crate) mod advance;
#[path = "weights.rs"]
mod weights;

fn plain(c: &StatementCall<'_>) -> bool {
    !c.with_coupon && !c.is_specialization_base_call
}

#[derive(Clone, Copy, PartialEq, Eq, salsa::SalsaValue)]
enum Origin {
    Unknown,
    Zero,
    ZeroRange,
}

/// Generated units are private to their semantic parent. Only accept
/// disjoint loops called directly from that parent. Every call from
/// another generated unit would need its own proof of the entry state.
fn entry_slots<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
) -> Option<Vec<Origin>> {
    let ConcreteFunctionWithBodyLongId::Generated(GeneratedFunction {
        parent,
        key: GeneratedFunctionKey::Loop(_),
    }) = f.long(db)
    else {
        return None;
    };
    let entries = direct_entries(db, ConcreteFunctionWithBodyId::from_semantic(db, *parent));
    entries.as_ref()?.get(&f.function_id(db).ok()?)?.clone()
}

type Entries<'db> = UnorderedHashMap<FunctionId<'db>, Option<Vec<Origin>>>;

/// Scan the original statements once per concrete parent. Origins are
/// local to a single block and are recorded at the call, never after it.
/// Reading only monomorphized bodies avoids depending on the decisions
/// being made for the other loops in the same function.
#[salsa::tracked(returns(ref))]
fn direct_entries<'db>(
    db: &'db dyn Database,
    id: ConcreteFunctionWithBodyId<'db>,
) -> Option<Entries<'db>> {
    let raw = db
        .priv_function_with_body_multi_lowering(id.generic(db)?.base_semantic_function(db))
        .ok()?;
    let mut loops = Vec::with_capacity(raw.generated_lowerings.len());
    let mut entries = Entries::default();
    for (key, _) in raw.generated_lowerings.iter() {
        if !matches!(key, GeneratedFunctionKey::Loop(_)) {
            return None;
        }
        let body = GeneratedFunction { parent: id.base_semantic_function(db), key: *key }.body(db);
        let target = body.function_id(db).ok()?;
        loops.push((body, target));
        entries.insert(target, None);
    }
    if loops.len() > 1 {
        for (f, target) in loops {
            let sibling = db.lowered_body(f, LoweringStage::Monomorphized).ok()?;
            for (_, block) in sibling.blocks.iter() {
                for s in &block.statements {
                    if let Statement::Call(c) = s
                        && c.function != target
                        && entries.contains_key(&c.function)
                    {
                        return None;
                    }
                }
            }
        }
    }
    let parent = db.lowered_body(id, LoweringStage::Monomorphized).ok()?;
    for (_, block) in parent.blocks.iter() {
        let mut origins = UnorderedHashMap::<VariableId, Origin>::default();
        let mut ranges = UnorderedHashSet::<VariableId>::default();
        for stmt in &block.statements {
            if let Statement::Const(c) = stmt
                && !c.boxed
                && c.value.to_int(db).is_some_and(Zero::is_zero)
            {
                origins.insert(c.output, Origin::Zero);
            }
            let Statement::Call(c) = stmt else { continue };
            if let Some(entry) = entries.get_mut(&c.function) {
                if entry.is_some() || !plain(c) {
                    return None;
                }
                *entry = Some(
                    c.inputs
                        .iter()
                        .map(|v| origins.get(&v.var_id).copied().unwrap_or(Origin::Unknown))
                        .collect(),
                );
                continue;
            }
            let [result] = c.outputs.as_slice() else { continue };
            if !plain(c) {
                continue;
            }
            match c.inputs.as_slice() {
                [start, end]
                    if origins.get(&start.var_id) == Some(&Origin::Zero)
                        && parent.variables[start.var_id].ty == db.core_info().u32
                        && parent.variables[end.var_id].ty == db.core_info().u32
                        && super::implementation(
                            db,
                            c.function,
                            range_module(db),
                            "RangeOpImpl",
                            "range",
                        ) =>
                {
                    ranges.insert(*result);
                }
                [range]
                    if ranges.contains(&range.var_id)
                        && super::implementation(
                            db,
                            c.function,
                            range_module(db),
                            "SierraRangeIntoIterator",
                            "into_iter",
                        ) =>
                {
                    origins.insert(*result, Origin::ZeroRange);
                }
                _ => {}
            }
        }
    }
    Some(entries)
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

fn range_module(db: &dyn Database) -> ModuleHelper<'_> {
    ModuleHelper::core(db).submodule("ops").submodule("range")
}

struct RangeStep {
    slot: usize,
    item: VariableId,
    count: u128,
}

/// A valid core IntRange has ordered endpoints. Its successful pop
/// returns the exact suffix, decreasing (end - start) by one. Count
/// one final visit even if the empty arm can reach a partial update.
/// This is a bound on visits only, not a proof of a zero-based index.
fn range_steps<'a, 'db>(
    db: &'db dyn Database,
    body: &'a Lowered<'db>,
    back: &'a StatementCall<'db>,
    defs: &'a DefSites,
) -> impl Iterator<Item = RangeStep> + 'a
where
    'db: 'a,
{
    let preds = OnceCell::new();
    body.blocks.iter().filter_map(move |(_, block)| {
        let BlockEnd::Match { info: MatchInfo::Extern(pop) } = &block.end else { return None };
        let [cursor] = pop.inputs.as_slice() else { return None };
        let [empty, hit] = pop.arms.as_slice() else { return None };
        let [rest, item] = hit.var_ids.as_slice() else { return None };
        if !empty.var_ids.is_empty() {
            return None;
        }
        let slot = body.parameters.iter().position(|&v| v == cursor.var_id)?;
        if back.inputs[slot].var_id != *rest
            || body.variables[*rest].ty != body.variables[cursor.var_id].ty
            || defs[rest.index()] != Some(DefLocation::BlockEntry(hit.block_id))
            || preds.get_or_init(|| compute_predecessor_counts(body))[hit.block_id.0] != 1
        {
            return None;
        }
        let (id, args) = pop.function.get_extern(db)?;
        let range = range_module(db).submodule("internal");
        let ty = body.variables[*item].ty;
        if id != range.extern_function_id("int_range_pop_front")
            || args.as_slice() != [GenericArgumentId::Type(ty)]
            || body.variables[*rest].ty != range.ty("IntRange", args)
        {
            return None;
        }
        let domain = priv_const_folding_info(db).signed_interval(db, ty)?;
        Some(RangeStep { slot, item: *item, count: domain.hi.abs_diff(domain.lo).checked_add(1)? })
    })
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
    starts: Vec<Origin>,
    origins: OnceCell<UnorderedHashMap<VariableId, BlockId>>,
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
            .chain(range_steps(db, body, back, &defs).map(|step| step.count))
            .min()?;
        Some(Self {
            defs,
            origins: OnceCell::new(),
            uses: UseSites::analyze(body),
            starts: entry_slots(db, f)?,
            count,
        })
    }
}

/// Keep positive and negative headroom independent. The two endpoints
/// need not be attainable together or by any complete iteration.
#[derive(Clone, Copy)]
struct Headroom {
    negative: u128,
    positive: u128,
}

impl Headroom {
    fn charge(self, negative: u128, positive: u128) -> Option<Self> {
        Some(Self {
            negative: self.negative.checked_sub(negative)?,
            positive: self.positive.checked_sub(positive)?,
        })
    }
}

struct Plan<'db> {
    slot: usize,
    exit: BlockId,
    updates: Vec<Update<'db>>,
    back: (BlockId, usize),
}

struct Update<'db> {
    source: VariableId,
    block: BlockId,
    total: VarUsage<'db>,
    term: VarUsage<'db>,
    op: Operation,
}

/// A raw success binding is an unambiguous predecessor. In particular
/// never follow a phi, a failure arm, or a join with another definition.
fn origins(body: &Lowered<'_>) -> UnorderedHashMap<VariableId, BlockId> {
    let preds = compute_predecessor_counts(body);
    let mut result = UnorderedHashMap::default();
    for (b, block) in body.blocks.iter() {
        if let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end
            && let Some(ok) = info.arms.first()
            && let [v] = ok.var_ids.as_slice()
            && preds[ok.block_id.0] == 1
            && ok.block_id.0 > b.0
        {
            result.insert(*v, b);
        }
    }
    result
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
    let [next] = cast.arms.first()?.var_ids.as_slice() else { return None };
    let slot = back.inputs.iter().position(|x| x.var_id == *next)?;
    let param = body.parameters[slot];
    let ty = body.variables[param].ty;
    let core = db.core_info();
    let target = Target::get(db);
    let signed = ty == core.i64 || ty == core.i128;
    let mut room = if signed {
        if !(if ty == core.i64 { target.signed64_cast } else { target.signed128_cast }) {
            return None;
        }
        let range = lib.signed_interval(db, ty)?;
        Headroom { negative: range.lo.unsigned_abs(), positive: range.hi as u128 }
    } else {
        if !(ty == core.u128 || (ty == core.u64 && target.downcast)) {
            return None;
        }
        Headroom { negative: 0, positive: lib.unsigned_interval(db, ty)?.hi }
    };
    let region = analysis.get_or_init(|| Region::analyze(db, f, body, back)).as_ref()?;
    let uses = &region.uses;
    if *region.starts.get(slot)? != Origin::Zero || uses.use_count(param) != 2 {
        return None;
    }
    let mut updates = Vec::new();
    let mut block = b;
    loop {
        let BlockEnd::Match { info: MatchInfo::Extern(update) } = &body.blocks[block].end else {
            return None;
        };
        let id = update.function.get_extern(db)?.0;
        let op =
            if (signed && lib.iadd_fns.contains(&id)) || (!signed && lib.uadd_fns.contains(&id)) {
                Operation::Add
            } else if signed && target.field_debit && lib.isub_fns.contains(&id) {
                Operation::Sub
            } else {
                return None;
            };
        if updates.len() == weights::LIMIT
            || update.arms.len() != if signed { 3 } else { 2 }
            || update
                .arms
                .iter()
                .any(|a| a.var_ids.len() != 1 || body.variables[a.var_ids[0]].ty != ty)
            || uses.use_count(update.arms[0].var_ids[0]) != 1
            || update.arms[1..]
                .iter()
                .any(|a| uses.use_count(a.var_ids[0]) != 0 || !closed_failure(body, a.block_id))
        {
            return None;
        }
        let [x, y] = update.inputs.as_slice() else { return None };
        if body.variables[x.var_id].ty != ty || body.variables[y.var_id].ty != ty {
            return None;
        }
        let source = |v: VarUsage<'db>| widened(db, body, &region.defs, v.var_id);
        let (total, term, input) = if let Some(input) = source(*y) {
            (*x, *y, input)
        } else if op == Operation::Add {
            (*y, *x, source(*x)?)
        } else {
            return None;
        };
        let source_ty = body.variables[input].ty;
        room = if signed {
            let amount = lib.signed_interval(db, source_ty)?.prefixes(op, region.count)?;
            room.charge(amount.lo.unsigned_abs(), amount.hi as u128)?
        } else {
            let amount = lib.unsigned_interval(db, source_ty)?.hi;
            room.charge(0, amount.checked_mul(region.count)?)?
        };
        updates.push(Update { block, total, term, op, source: input });
        if total.var_id == param {
            break;
        }
        let prior = *region.origins.get_or_init(|| origins(body)).get(&total.var_id)?;
        if prior.0 >= block.0 {
            return None;
        }
        block = prior;
    }
    updates.reverse();
    // The only observer of the original parameter besides the first
    // update must be the final return. Every intermediate is single-use.
    let exit = uses.use_locs(param).find_map(|(location, _)| {
        let UseLocation::Statement((id, i)) = location else { return None };
        let block = &body.blocks[id];
        (matches!(block.end, BlockEnd::Return(..))
            && matches!(block.statements[i], Statement::StructConstruct(_)))
        .then_some(id)
    })?;
    let DefLocation::Statement(back) = region.defs[back.outputs.first()?.index()]? else {
        return None;
    };
    Some(Plan { slot, exit, updates, back })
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
    let Plan { slot, updates, back, .. } = plan;
    let first = updates.first()?;
    let BlockEnd::Match { info: MatchInfo::Extern(cast) } = &body.blocks[first.block].end else {
        return None;
    };
    let mut cast = cast.clone();
    let total = first.total;
    let core = db.core_info();
    let ty = body.variables[total.var_id].ty;
    let signed = ty == core.i64 || ty == core.i128;
    let field = core.felt252;
    out.signature.params[slot] = field;
    out.variables[total.var_id] = Variable::with_default_context(db, field, total.location);
    let weights = weights::select(&updates, Target::get(db))?;
    let mut running = total;
    for (Update { block: b, term, .. }, weight) in updates.into_iter().zip(weights) {
        let BlockEnd::Match { info: MatchInfo::Extern(cast) } = &body.blocks[b].end else {
            return None;
        };
        out.blocks[b].end = BlockEnd::Goto(cast.arms[0].block_id, Default::default());
        if weight == 0 {
            continue;
        }
        let location = cast.location;
        let site = (b, location);
        let function =
            |name: &'static str| ModuleHelper::core(db).function_id(name, vec![]).lowered(db);
        let mut delta = wide::call(db, out, site, lift(db, ty), vec![term], field);
        if weight.unsigned_abs() > 1 {
            let var_id = out.variables.alloc(Variable::with_default_context(db, field, location));
            let literal = ConstValue::Int(weight.unsigned_abs().into(), field).intern(db);
            out.blocks[b]
                .statements
                .push(Statement::Const(StatementConst::new_flat(literal, var_id)));
            let scalar = VarUsage { var_id, location };
            delta = wide::call(db, out, site, function("felt252_mul"), vec![delta, scalar], field);
        }
        let op = if weight < 0 { "felt252_sub" } else { "felt252_add" };
        running = wide::call(db, out, site, function(op), vec![running, delta], field);
    }
    let Statement::Call(recur) = &mut out.blocks[back.0].statements[back.1] else { return None };
    recur.inputs[slot] = running;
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
