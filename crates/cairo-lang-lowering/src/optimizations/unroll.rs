//! Inline the next iteration at a single direct tail recursion site.
//! Running after implicit lowering makes every builtin and gas edge explicit.
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use crate::db::LoweringGroup;
use crate::ids::{ConcreteFunctionWithBodyId, FunctionId, SemanticFunctionIdEx};
use crate::utils::{Rebuilder, RebuilderEx};
use crate::{BlockEnd, BlockId, Lowered, MatchInfo, Statement, VariableArena, VariableId};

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

pub(super) fn pair<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) {
    if !super::loop_invariant::is_loop(db, f) || lowered.blocks.len() > 20 {
        return;
    }
    let calls = storage_calls(db);
    let storage = lowered.blocks.iter().any(|(_, b)| {
        matches!(&b.end,
        BlockEnd::Match{info:MatchInfo::Extern(m)} if calls.contains(&m.function))
    });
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
    // Inline a whole iteration only in loops with direct storage I/O.
    if !storage {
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
    let [Statement::StructConstruct(state), Statement::Call(call)] = tail.statements.as_slice()
    else {
        return;
    };
    if state.inputs.len() != 2 || !call.inputs.iter().any(|arg| arg.var_id == state.output) {
        return;
    }
    let mut incoming = Vec::with_capacity(2);
    for (id, block) in lowered.blocks.iter() {
        match &block.end {
            BlockEnd::Goto(dst, args) if *dst == site => {
                if incoming.len() == 2
                    || args.len() < 4
                    || !state.inputs.iter().all(|v| args.contains_key(&v.var_id))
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
    // Cap the estimated width of the duplicated argument list. Both
    // incoming edges already materialize at least four mapped values.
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
        if arg.var_id != state.output {
            names.entry(arg.var_id).or_insert(arg.var_id);
        }
    }
    let mut copy = Iteration { arena: &mut lowered.variables, names, offset: 0 };
    let body = copy.rebuild_block(tail);
    let dest = &mut lowered.blocks[pred];
    dest.statements.extend(body.statements);
    dest.end = body.end;
}
