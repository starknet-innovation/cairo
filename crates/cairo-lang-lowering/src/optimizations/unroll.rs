//! Inline the next iteration at a single direct tail recursion site.
//! The optional pre-metering policy changes charge boundaries. Storage and
//! cursor pairing run after implicit lowering, retaining each withdrawal.
use cairo_lang_defs::ids::{ModuleItemId, NamedLanguageElementId};
use cairo_lang_diagnostics::Maybe;
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_semantic::items::imp::ImplLongId;
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use super::config::{LoopMetering, Optimizations};
use crate::db::LoweringGroup;
use crate::ids::{
    ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, FunctionId, FunctionLongId,
    SemanticFunctionIdEx,
};
use crate::utils::{Rebuilder, RebuilderEx};
use crate::{
    BlockEnd, BlockId, Lowered, MatchInfo, Statement, StatementCall, VariableArena, VariableId,
};

mod known_tail;

struct Iteration<'a, 'db> {
    arena: &'a mut VariableArena<'db>,
    names: UnorderedHashMap<VariableId, VariableId>,
    offset: usize,
}

impl<'db> Rebuilder<'db> for Iteration<'_, 'db> {
    fn map_var_id(&mut self, id: VariableId) -> VariableId {
        *self.names.entry(id).or_insert_with(|| self.arena.alloc(self.arena[id].clone()))
    }
    fn map_block_id(&mut self, id: BlockId) -> BlockId {
        BlockId(self.offset + id.0)
    }
}

#[salsa::tracked(returns(copy))]
fn storage_calls<'db>(db: &'db dyn Database) -> [FunctionId<'db>; 2] {
    let syscalls = ModuleHelper::core(db).submodule("starknet").submodule("syscalls");
    ["storage_read_syscall", "storage_write_syscall"]
        .map(|n| syscalls.function_id(n, vec![]).lowered(db))
}

/// Duplicate a bounded, acyclic iteration *before* panic and gas lowering.
/// This retains every explicit gas operation. The remaining recursive call
/// re-enters through the usual automatic withdrawal for the entire group.
pub(crate) fn group<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) -> Maybe<()> {
    if !super::loop_invariant::is_loop(db, f) {
        return Ok(());
    }
    let Optimizations::Enabled(config) = db.optimizations() else { return Ok(()) };
    let rounds = match config.loop_metering {
        LoopMetering::Single => return Ok(()),
        LoopMetering::Pair => 1,
        LoopMetering::Quad => 2,
    };
    // A tail call in the source graph may still have pending destructors.
    // Never change the lifetime of such values before destructor insertion.
    if !db.needs_withdraw_gas(f)?
        || lowered.variables.iter().any(|(_, v)| v.info.droppable.is_err())
    {
        return Ok(());
    }
    if !span_header(db, lowered) {
        return Ok(());
    }
    for _ in 0..rounds {
        if lowered.blocks.len() > 12 || lowered.variables.len() > 96 {
            break;
        }
        rewrite_tail(db, f, lowered, true);
    }
    Ok(())
}

/// Match core implementations by semantic identity. In particular a user
/// iterator or extension method with the same name is not a span operation.
fn core_method<'db>(
    db: &'db dyn Database,
    call: &StatementCall<'db>,
    module: &ModuleHelper<'db>,
    implementation: &str,
    methods: &[&str],
) -> bool {
    let FunctionLongId::Semantic(id) = call.function.long(db) else { return false };
    let GenericFunctionId::Impl(method) = id.get_concrete(db).generic_function else {
        return false;
    };
    let ImplLongId::Concrete(imp) = method.impl_id.long(db) else { return false };
    if !methods.iter().any(|name| method.function.name(db) == SmolStrId::from(db, *name)) {
        return false;
    }
    matches!(db.module_item_by_name(module.id, SmolStrId::from(db, implementation)),
        Ok(Some(ModuleItemId::Impl(id))) if id == imp.impl_def_id(db))
}

/// A captured span is insufficient: advancing a different iterator can
/// recurse, leaving large AP gaps on each duplicated exit. Recognize only
/// a direct span advance or a bounded access on the very same span.
fn span_header<'db>(db: &'db dyn Database, lowered: &Lowered<'db>) -> bool {
    let Ok(root) = lowered.blocks.root_block() else { return false };
    let BlockEnd::Match { info: MatchInfo::Enum(test) } = &root.end else { return false };
    let [Statement::Call(first), rest @ ..] = &root.statements[..] else { return false };
    let [receiver] = &first.inputs[..] else { return false };
    if !lowered.parameters.contains(&receiver.var_id) {
        return false;
    }
    let core = ModuleHelper::core(db);
    let array = core.submodule("array");
    if rest.is_empty() {
        return matches!(&first.outputs[..], [_, result] if *result == test.input.var_id)
            && (core_method(db, first, &array, "SpanIterator", &["next"])
                || core_method(db, first, &array, "SpanImpl", &["pop_front", "pop_back"]));
    }

    let [Statement::Call(condition)] = rest else { return false };
    let [_, yes] = &test.arms[..] else { return false };
    let Some(Statement::Call(read)) = lowered.blocks[yes.block_id].statements.first() else {
        return false;
    };
    if condition.outputs != [test.input.var_id] {
        return false;
    }
    match (&condition.inputs[..], &read.inputs[..]) {
        // while i < xs.len() { ... xs.at(i) ... }
        ([index, len], [xs, i]) => {
            xs.var_id == receiver.var_id
                && i.var_id == index.var_id
                && lowered.parameters.contains(&index.var_id)
                && first.outputs == [len.var_id]
                && core_method(db, first, &array, "SpanImpl", &["len"])
                && core_method(db, condition, &core.submodule("integer"), "U32PartialOrd", &["lt"])
                && core_method(db, read, &array, "SpanImpl", &["at"])
        }
        // while !xs.is_empty() { ... Serde::deserialize(ref xs) ... }
        ([empty], [xs]) => {
            xs.var_id == receiver.var_id
                && first.outputs == [empty.var_id]
                && core_method(db, first, &array, "SpanImpl", &["is_empty"])
                && core_method(db, condition, &core, "BoolNot", &["not"])
                && is_deserialize(db, read)
        }
        _ => false,
    }
}

/// Resolve the Serde trait itself, since derived implementations are local to each user type.
fn is_deserialize<'db>(db: &'db dyn Database, call: &StatementCall<'db>) -> bool {
    let FunctionLongId::Semantic(id) = call.function.long(db) else { return false };
    let GenericFunctionId::Impl(method) = id.get_concrete(db).generic_function else {
        return false;
    };
    let serde = ModuleHelper::core(db).submodule("serde");
    method.function.name(db) == SmolStrId::from(db, "deserialize")
        && matches!(db.module_item_by_name(serde.id, SmolStrId::from(db, "Serde")),
            Ok(Some(ModuleItemId::Trait(id))) if id == method.function.trait_id(db))
}

pub(super) fn pair<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) {
    // Apply the same tail cost policy to a specialized loop entry as to
    // its target. Otherwise late duplication on the base alone can
    // incorrectly reward a second copy for the constant first iteration.
    let base = match f.long(db) {
        ConcreteFunctionWithBodyLongId::Specialized(id) => id.long(db).base,
        _ => f,
    };
    if !super::loop_invariant::is_loop(db, base) || lowered.blocks.len() > 32 {
        return;
    }
    let calls = storage_calls(db);
    let storage = lowered.blocks.iter().any(|(_, b)| {
        matches!(&b.end,
        BlockEnd::Match{info:MatchInfo::Extern(m)} if calls.contains(&m.function))
    });
    if !storage && known_tail::split(db, lowered, base) {
        return;
    }
    // Apply the same size policy to specialized loops. Otherwise a
    // one-trip variant can look disproportionately cheap. The clone
    // retains all implicit arguments, failure exits and gas operations.
    if !storage && append_cursor(db, f, lowered) {
        rewrite_tail(db, f, lowered, true);
        // Another pair only for tiny single-cursor bodies. The tail
        // checker still requires one direct, type-aligned recursive edge.
        if lowered.blocks.len() <= 10 {
            rewrite_tail(db, f, lowered, true);
        }
        return;
    }
    if f != base {
        return;
    }
    // Splitting duplicates just the terminal call. Preserve the stricter
    // whole-body duplication limit for storage loops.
    if !storage || lowered.blocks.len() <= 20 {
        rewrite_tail(db, f, lowered, storage);
    }
}

/// Substitute the actual tail operands for the formals, alpha-renaming
/// every other value and block. Only the unique tail edge enters the copy.
fn rewrite_tail<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
    duplicate_iteration: bool,
) {
    let mut site = None;
    let mut size = 0;
    for (id, block) in lowered.blocks.iter() {
        size += block.statements.len();
        if size > 64 {
            return;
        }
        for (i, statement) in block.statements.iter().enumerate() {
            let Statement::Call(call) = statement else { continue };
            if call.function.body(db).ok().flatten() != Some(f) {
                continue;
            }
            let BlockEnd::Return(values, _) = &block.end else { return };
            if site.is_some()
                || call.with_coupon
                || call.is_specialization_base_call
                || i + 1 != block.statements.len()
                || call.inputs.len() != lowered.parameters.len()
                || !values.iter().map(|v| v.var_id).eq(call.outputs.iter().copied())
            {
                return;
            }
            let mut names = UnorderedHashMap::default();
            for (&param, arg) in lowered.parameters.iter().zip(&call.inputs) {
                if lowered.variables[param].ty != lowered.variables[arg.var_id].ty {
                    return;
                }
                names.insert(param, arg.var_id);
            }
            site = Some((id, names));
        }
    }
    let Some((site, names)) = site else { return };
    // Outside explicitly admitted families only split a small join.
    if !duplicate_iteration {
        split_tail(db, lowered, site);
        return;
    }
    let offset = lowered.blocks.len();
    let mut copy = Iteration { arena: &mut lowered.variables, names, offset };
    // Clone before redirecting so that the copy retains the recursive call.
    for i in 0..offset {
        let block = copy.rebuild_block(&lowered.blocks[BlockId(i)]);
        lowered.blocks.push(block);
    }
    let tail = &mut lowered.blocks[site];
    tail.statements.pop();
    tail.end = BlockEnd::Goto(BlockId(offset), Default::default());
}

/// When both arms only reconverge to pack state and call the loop, their
/// incoming arguments already identify the next iteration. Duplicate the
/// small tail once, retaining every gas operation and checked branch.
fn split_tail<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>, site: BlockId) {
    let tail = &lowered.blocks[site];
    let (state, call) = match tail.statements.as_slice() {
        [Statement::StructConstruct(state), Statement::Call(call)]
            if state.inputs.len() == 2
                && call.inputs.iter().any(|arg| arg.var_id == state.output) =>
        {
            (Some(state), call)
        }
        [Statement::Call(call)] => (None, call),
        _ => return,
    };
    // Require at least three mapped values, typically the two builtins
    // and an accumulator. Retain the higher threshold for packed pairs.
    let minimum = if state.is_some() { 4 } else { 3 };
    let mut incoming = Vec::with_capacity(2);
    for (id, block) in lowered.blocks.iter() {
        match &block.end {
            BlockEnd::Goto(dst, args) if *dst == site => {
                if incoming.len() == 2
                    || args.len() < minimum
                    || state.is_some_and(|s| !s.inputs.iter().all(|v| args.contains_key(&v.var_id)))
                    || args.iter().any(|(&dst, src)| {
                        lowered.variables[dst].ty != lowered.variables[src.var_id].ty
                    })
                {
                    return;
                }
                incoming.push((id, args));
            }
            BlockEnd::Match { info } if info.arms().iter().any(|a| a.block_id == site) => return,
            _ => {}
        }
    }
    let [(pred, args), (_, other)] = incoming.as_slice() else { return };
    if !args.keys().eq(other.keys()) {
        return;
    }
    // Cap the estimated width of the duplicated argument list.
    let mut budget = 8usize;
    for arg in &call.inputs {
        let words = db.type_size(lowered.variables[arg.var_id].ty);
        let Some(remaining) = budget.checked_sub(words) else { return };
        budget = remaining;
    }
    let pred = *pred;
    let mut names: UnorderedHashMap<_, _> =
        args.iter().map(|(&dst, src)| (dst, src.var_id)).collect();
    // Preserve other live-ins. Freshen the constructor and call results.
    for arg in &call.inputs {
        if state.is_none_or(|s| arg.var_id != s.output) {
            names.entry(arg.var_id).or_insert(arg.var_id);
        }
    }
    let mut copy = Iteration { arena: &mut lowered.variables, names, offset: 0 };
    let body = copy.rebuild_block(tail);
    let dest = &mut lowered.blocks[pred];
    dest.statements.extend(body.statements);
    dest.end = body.end;
}

/// Only duplicate small loops that advance an immutable cursor and append
/// the resulting items. The policy is shared with the specialization cost
/// heuristic, both before and after implicit parameters have been added.
/// It never substitutes for checking the tail edge in `rewrite_tail`.
pub(crate) fn append_cursor<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    lowered: &Lowered<'db>,
) -> bool {
    if lowered.blocks.len() > 10 || lowered.parameters.len() > 8 {
        return false;
    }
    let Ok(root) = lowered.blocks.root_block() else { return false };
    let BlockEnd::Match { info: MatchInfo::Extern(meter) } = &root.end else { return false };
    let [yes, _] = meter.arms.as_slice() else { return false };
    let first = &lowered.blocks[yes.block_id];
    let [Statement::StructDestructure(cursor)] = first.statements.as_slice() else { return false };
    let BlockEnd::Match { info: MatchInfo::Extern(read) } = &first.end else { return false };
    let [some, _] = read.arms.as_slice() else { return false };
    let [.., rest, _] = some.var_ids.as_slice() else { return false };
    let Some(slot) = lowered.parameters.iter().position(|&id| id == cursor.input.var_id) else {
        return false;
    };
    if meter.function != cairo_lang_semantic::corelib::core_withdraw_gas_fns(db)[0].lowered(db)
        || cursor.outputs.len() != 1
        || read.inputs.last().map(|v| v.var_id) != Some(cursor.outputs[0])
    {
        return false;
    }
    let core = ModuleHelper::core(db);
    let array = core.submodule("array");
    let reads = ["array_snapshot_pop_front", "array_snapshot_multi_pop_front"]
        .map(|name| array.extern_function_id(name));
    let append = array.extern_function_id("array_append");
    // All secondary checks must be pops. In particular, do not duplicate
    // general-purpose decoders, conditionals or arithmetic overflow trees.
    if lowered.blocks.iter().any(|(id, b)| {
        id != BlockId::root()
            && matches!(&b.end,
        BlockEnd::Match{ info } if !matches!(info, MatchInfo::Extern(m)
            if m.function.get_extern(db).is_some_and(|(id,_)| reads.contains(&id))))
    }) {
        return false;
    }
    let scalar =
        ["felt252_add", "felt252_sub", "felt252_mul"].map(|name| core.extern_function_id(name));
    let redeposit = core.submodule("gas").extern_function_id("redeposit_gas");
    lowered.blocks.iter().any(|(_, block)| {
        let [body @ .., Statement::Call(tail)] = block.statements.as_slice() else { return false };
        if tail.function.body(db) != Ok(Some(f)) {
            return false;
        }
        let Some(next) = tail.inputs.get(slot) else { return false };
        let mut advances = false;
        let mut writes = 0;
        for stmt in body {
            match stmt {
                Statement::StructConstruct(make) if make.output == next.var_id => {
                    advances = matches!(make.inputs.as_slice(), [item] if item.var_id == *rest);
                }
                Statement::Call(call) => {
                    let Some((op, _)) = call.function.get_extern(db) else { return false };
                    if call.with_coupon || call.is_specialization_base_call {
                        return false;
                    }
                    if op == append {
                        let [_, elem] = call.inputs.as_slice() else { return false };
                        if db.type_size(lowered.variables[elem.var_id].ty) != 1 {
                            return false;
                        }
                        writes += 1;
                    } else if op != redeposit && !scalar.contains(&op) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        advances && (1..=8).contains(&writes)
    })
}
