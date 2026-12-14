//! Replace a repeated indexed read with an advancing immutable snapshot.
//!
//! A private loop starts at index zero. Each recursive call increments
//! that exact checked counter once. A successful read must dominate the
//! call. Neither the input cursor nor its unpacked snapshot may have any
//! other observer. Consequently the current span is always the original
//! span with precisely the first index items removed.
//!
//! Apply before a specialized caller inlines the first iteration so its
//! tail call also receives the advanced cursor. Keep the counter and both
//! success and failure continuations, including user-visible panics.
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use salsa::Database;

use super::{Origin, Target, entry_slots, iterations, priv_const_folding_info, range_steps, tail};
use crate::analysis::DefLocation;
use crate::analysis::def_site::DefSiteAnalysis;
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{
    ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, FunctionId, GeneratedFunction,
    GeneratedFunctionKey, SemanticFunctionIdEx,
};
use crate::optimizations::validate::validate;
use crate::{BlockEnd, BlockId, Lowered, MatchInfo, Statement, StatementStructConstruct, VarUsage};

struct Cursor<'db> {
    read: BlockId,
    slot: usize,
    pop: FunctionId<'db>,
}

fn rewrite<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    body: &Lowered<'db>,
) -> Option<Lowered<'db>> {
    let lib = priv_const_folding_info(db);
    let mut reads = body
        .blocks
        .iter()
        .filter_map(|(b, block)| {
            let BlockEnd::Match { info: MatchInfo::Extern(get) } = &block.end else { return None };
            let (function, args) = get.function.get_extern(db)?;
            (function == lib.array_get).then_some((b, get, args))
        })
        .peekable();
    reads.peek()?;
    let back = tail(db, f, body)?;
    let starts = entry_slots(db, f)?;
    let defs = DefSiteAnalysis::analyze(body);
    let DefLocation::Statement((tail_block, _)) = defs[back.outputs.first()?.index()]? else {
        return None;
    };
    let uses = UseSites::analyze(body);
    let preds = compute_predecessor_counts(body);
    // A popped range index starts at zero only for the core range
    // constructor proved at entry. An arbitrary IntRange can start anywhere.
    let range_indices = range_steps(db, body, back, &defs)
        .filter(|s| starts.get(s.slot) == Some(&Origin::ZeroRange))
        .map(|s| s.item)
        .collect::<Vec<_>>();
    let mut dom = None;
    let mut cursors = Vec::new();
    for (read, get, args) in reads {
        let [array, at] = get.inputs.as_slice() else { continue };
        let [hit, miss] = get.arms.as_slice() else { continue };
        if hit.var_ids.len() != 1
            || !miss.var_ids.is_empty()
            || preds[hit.block_id.0] != 1
            || uses.use_count(array.var_id) != 1
        {
            continue;
        }
        let DefLocation::Statement((origin, i)) = defs[array.var_id.index()]? else { continue };
        let Statement::StructDestructure(unpack) = &body.blocks[origin].statements[i] else {
            continue;
        };
        let span = unpack.input.var_id;
        let Some(slot) = body.parameters.iter().position(|&p| p == span) else { continue };
        let counter = body.parameters.iter().position(|&p| p == at.var_id);
        let advances = counter.is_some_and(|slot| {
            starts.get(slot) == Some(&Origin::Zero)
                && iterations(db, body, &defs, at.var_id, back.inputs[slot].var_id).is_some()
        }) || range_indices.contains(&at.var_id);
        let var = &body.variables[span];
        if unpack.outputs.as_slice() != [array.var_id]
            || back.inputs[slot].var_id != span
            || uses.use_count(span) != 2
            || var.info.copyable.is_err()
            || var.info.droppable.is_err()
            || var.ty != ModuleHelper::core(db).submodule("array").ty("Span", args.clone())
            || !advances
            || !dom
                .get_or_insert_with(|| Dominators::analyze(body))
                .dominates(hit.block_id, tail_block)
        {
            continue;
        }
        let pop = GenericFunctionId::Extern(lib.array_snapshot_pop_front)
            .concretize(db, args)
            .lowered(db);
        cursors.push(Cursor { read, slot, pop });
    }
    if cursors.is_empty() {
        return None;
    }
    let mut out = body.clone();
    let Statement::Call(mut recur) = out.blocks[tail_block].statements.pop()? else { return None };
    for Cursor { read, slot, pop } in cursors {
        let BlockEnd::Match { info: MatchInfo::Extern(get) } = &mut out.blocks[read].end else {
            return None;
        };
        let snapshot = &body.variables[get.inputs[0].var_id];
        let rest = out.variables.alloc(snapshot.clone());
        let unused = out.variables.alloc(snapshot.clone());
        get.function = pop;
        get.inputs.truncate(1);
        get.arms[0].var_ids.insert(0, rest);
        get.arms[1].var_ids.push(unused);
        let span = out.variables.alloc(body.variables[body.parameters[slot]].clone());
        let inputs = vec![VarUsage { var_id: rest, location: get.location }];
        out.blocks[tail_block]
            .statements
            .push(Statement::StructConstruct(StatementStructConstruct { inputs, output: span }));
        recur.inputs[slot].var_id = span;
    }
    out.blocks[tail_block].statements.push(Statement::Call(recur));
    validate(&out).ok()?;
    Some(out)
}

pub(crate) fn fold<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    body: &mut Lowered<'db>,
) {
    if !matches!(
        f.long(db),
        ConcreteFunctionWithBodyLongId::Generated(GeneratedFunction {
            key: GeneratedFunctionKey::Loop(_),
            ..
        })
    ) || db.optimizations().skip_const_folding()
        || !Target::get(db).cursor_pop
    {
        return;
    }
    if let Some(updated) = rewrite(db, f, body) {
        *body = updated;
    }
}
