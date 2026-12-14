//! Check a whole monotone arithmetic region at its root.
//! The failure edge is observable. Only skip a check if the final one
//! has the very same continuation with the same SSA arguments.
use std::cell::OnceCell;

use cairo_lang_defs::ids::{ModuleItemId, NamedLanguageElementId};
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{self, CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::functions::{
    GenericFunctionId, GenericFunctionWithBodyId, ImplGenericFunctionId,
};
use cairo_lang_semantic::items::imp::ImplLongId;
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector};
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};
use salsa::Database;

use super::super::priv_const_folding_info;
use super::{Operation, Target, bounded_function, names};
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{FunctionId, FunctionLongId, SemanticFunctionIdEx};
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, MatchExternInfo, MatchInfo, Statement, StatementCall, VarUsage,
    Variable, VariableId,
};

#[path = "envelope.rs"]
mod envelope;
#[path = "indexed.rs"]
pub(crate) mod indexed;
#[path = "wide_region.rs"]
mod wide;
pub(super) use wide::split as word_split;
#[path = "word_regions.rs"]
pub(crate) mod words;

/// Require the canonical core implementation and the resolved trait method.
fn implementation<'db>(
    db: &'db dyn Database,
    f: FunctionId<'db>,
    module: ModuleHelper<'db>,
    name: &str,
    method: &str,
) -> bool {
    let FunctionLongId::Semantic(id) = f.long(db) else { return false };
    let concrete = id.get_concrete(db);
    let GenericFunctionId::Impl(ImplGenericFunctionId { impl_id, function }) =
        concrete.generic_function
    else {
        return false;
    };
    let ImplLongId::Concrete(imp) = impl_id.long(db) else { return false };
    let Ok(Some(ModuleItemId::Impl(expected))) =
        db.module_item_by_name(module.id, SmolStrId::from(db, name))
    else {
        return false;
    };
    imp.impl_def_id(db) == expected
        && function.name(db) == SmolStrId::from(db, method)
        && concrete.generic_args.is_empty()
}

/// The same core panic may be inlined at several distinct source
/// locations. Match the complete closed handler modulo its two fresh
/// SSA names. The concrete function id includes the constant payload.
fn closed_panic<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    id: BlockId,
) -> Option<(crate::ids::FunctionId<'db>, cairo_lang_semantic::ConcreteVariant<'db>)> {
    let block = &lowered.blocks[id];
    let [Statement::Call(c), Statement::EnumConstruct(e)] = block.statements.as_slice() else {
        return None;
    };
    let BlockEnd::Return(values, _) = &block.end else { return None };
    let [value] = values.as_slice() else { return None };
    if !c.inputs.is_empty()
        || c.with_coupon
        || c.is_specialization_base_call
        || c.outputs.as_slice() != [e.input.var_id]
        || value.var_id != e.output
        || c.function.body(db).ok()??.base_semantic_function(db).generic_function(db)
            != GenericFunctionWithBodyId::Free(priv_const_folding_info(db).panic_with_const_felt252)
    {
        return None;
    }
    Some((c.function, e.variant))
}

/// A deduplicated failure handler may have distinct empty entry blocks.
/// Mapping to the same block is insufficient if any argument differs.
fn same_failure(lowered: &Lowered<'_>, a: BlockId, b: BlockId) -> bool {
    if a == b {
        return true;
    }
    let (x, y) = (&lowered.blocks[a], &lowered.blocks[b]);
    let (BlockEnd::Goto(f, p), BlockEnd::Goto(g, q)) = (&x.end, &y.end) else {
        return false;
    };
    x.statements.is_empty()
        && y.statements.is_empty()
        && f == g
        && p.len() == q.len()
        && p.iter().all(|(dst, src)| q.get(dst).is_some_and(|v| v.var_id == src.var_id))
}

fn checked<'a, 'db>(lowered: &'a Lowered<'db>, block: BlockId) -> Option<&'a MatchExternInfo<'db>> {
    let BlockEnd::Match { info: MatchInfo::Extern(info) } = &lowered.blocks[block].end else {
        return None;
    };
    (info.inputs.len() == 2
        && matches!(info.arms.len(), 2 | 3)
        && info.arms.iter().all(|a| a.var_ids.len() == 1))
    .then_some(info)
}

/// Each node is in execution order. An input either comes from an earlier
/// node in the region or retains the original narrow SSA operand. The
/// width is the mathematical span, in units of 1 for small unsigned
/// integers and u128::MAX for a full-width sum.
struct Node<'db> {
    block: BlockId,
    location: crate::ids::LocationId<'db>,
    inputs: [VarUsage<'db>; 2],
    deps: [Option<usize>; 2],
    width: u128,
    /// Every use of a prior result is accounted for through this node.
    closed: bool,
}

/// These existing calls may execute after what was formerly an early
/// overflow. They are total, require no implicit resources, and do not
/// observe state. Uses of a still-narrow intermediate in one of them
/// would prevent closure below, even if the result is later dropped.
fn independent<'db>(db: &'db dyn Database, stmt: &Statement<'db>) -> bool {
    match stmt {
        Statement::Const(c) => !c.boxed,
        Statement::Call(c) => super::super::total_integer(db, c),
        _ => false,
    }
}

/// Return the longest closed prefix. If every nonterminal has at least
/// one use and *all* its uses are later arithmetic inputs in this region,
/// every node has a path to the last node. With unsigned additions the
/// root dominates every summand, even if a shared node occurs twice.
/// For subtraction retain a single left spine, since x - (y - z) does
/// not imply y >= z.
fn region<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    start: BlockId,
    uses: &UseSites,
    preds: &[usize],
    op: Operation,
    max: u128,
) -> Option<Vec<Node<'db>>> {
    // Bound repeated searches in a long run of unrelated additions.
    // Ordinary linear chains close after each operation.
    const MAX_OPEN: usize = 64;
    let unit = if max == u128::MAX { 1 } else { max };
    let first = checked(lowered, start)?;
    let mut block = start;
    let mut producers = UnorderedHashMap::<VariableId, usize>::default();
    let mut nodes = Vec::<Node<'db>>::new();
    let mut pending = 0usize;
    let mut closed = 0;
    while let Some(current) = checked(lowered, block) {
        if current.function != first.function
            || first.arms.len() != current.arms.len()
            || first.arms[1..].iter().zip(&current.arms[1..]).any(|(a, b)| {
                uses.use_count(b.var_ids[0]) != 0
                    || !(same_failure(lowered, a.block_id, b.block_id)
                        || (first.arms.len() == 3
                            && closed_panic(db, lowered, a.block_id)
                                .is_some_and(|h| Some(h) == closed_panic(db, lowered, b.block_id))))
            })
        {
            break;
        }
        let mut inputs = [current.inputs[0], current.inputs[1]];
        let mut deps = inputs.map(|input| producers.get(&input.var_id).copied());
        if op == Operation::Sub && deps != [nodes.len().checked_sub(1), None] {
            break;
        }
        // Preserve the old materialization order when a sum has a single
        // widened operand. Sierra can use an immediate on the right.
        if op == Operation::Add && deps[0].is_none() && deps[1].is_some() {
            inputs.swap(0, 1);
            deps.swap(0, 1);
        }
        let [a, b] = deps.map(|idx| idx.map_or(unit, |i| nodes[i].width));
        let Some(width) = a.checked_add(b) else { break };
        // Limit repeated unsuccessful searches for a typed subtotal on
        // full-width chains. A longer chain can be processed in sections.
        if max == u128::MAX && (width > wide::MAX_LEAVES || nodes.len() == 256) {
            break;
        }
        pending = pending.checked_sub(deps.iter().flatten().count())?;
        let ok = &current.arms[0];
        let value = ok.var_ids[0];
        producers.insert(value, nodes.len());
        nodes.push(Node {
            block,
            location: current.location,
            inputs,
            deps,
            width,
            closed: pending == 0,
        });
        if pending == 0 {
            closed = nodes.len();
        }
        let count = uses.use_count(value);
        let next = ok.block_id;
        if count == 0
            || nodes.len() - closed >= MAX_OPEN
            || next.0 <= block.0
            || preds[next.0] != 1
            || !lowered.blocks[next].statements.iter().all(|s| independent(db, s))
        {
            break;
        }
        pending = pending.checked_add(count)?;
        block = next;
    }
    nodes.truncate(closed);
    Some(nodes)
}

/// The complete interval must fit one directional downcast. In particular,
/// u128 inputs cannot be handled by this plan. Retain negative lower bounds
/// for subtraction instead of wrapping the intermediate back to unsigned.
fn bounds(op: Operation, max: u128, width: u128) -> Option<(BigInt, BigInt)> {
    if width < max.checked_mul(2)? {
        return None;
    }
    match op {
        Operation::Add => Some((0.into(), width.into())),
        Operation::Sub => Some((-BigInt::from(width.checked_sub(max)?), max.into())),
        Operation::Mul => None,
    }
}

fn fuse<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    start: BlockId,
    uses: &UseSites,
    preds: &[usize],
    defs: &OnceCell<DefSites>,
    covered: &mut [bool],
) -> Option<()> {
    let first = checked(lowered, start)?;
    let (id, args) = first.function.get_extern(db)?;
    if !args.is_empty() || uses.use_count(first.arms[1].var_ids[0]) != 0 {
        return None;
    }
    let lib = priv_const_folding_info(db);
    let (op, signed) = match first.arms.len() {
        2 if lib.uadd_fns.contains(&id) => (Operation::Add, false),
        2 if lib.usub_fns.contains(&id) => (Operation::Sub, false),
        3 if lib.iadd_fns.contains(&id) => (Operation::Add, true),
        3 if lib.isub_fns.contains(&id) => (Operation::Sub, true),
        _ => return None,
    };
    let ty = lowered.variables[first.inputs[0].var_id].ty;
    let range = lib.type_value_ranges.get(&ty)?;
    let max = range.max.to_u128()?;
    if signed {
        // Keep both directional failure arms. Try the tighter spine
        // certificate before the nonnegative subtotal on a general DAG.
        let nodes = region(db, lowered, start, uses, preds, op, u128::MAX)?;
        if nodes.len() < 2
            || range.min.sign() != num_bigint::Sign::Minus
            || Target::get(db).max_materializations > 2
        {
            return None;
        }
        let defs = defs.get_or_init(|| DefSiteAnalysis::analyze(lowered));
        if envelope::fuse(db, lowered, &nodes, op, defs, covered).is_some() {
            return Some(());
        }
        return wide::fuse(db, lowered, &nodes, op, defs, covered);
    }
    if !range.min.is_zero() {
        return None;
    }
    let nodes = region(db, lowered, start, uses, preds, op, max)?;
    if max == u128::MAX {
        if nodes.len() < 2 || ty != db.core_info().u128 {
            return None;
        }
        let defs = defs.get_or_init(|| DefSiteAnalysis::analyze(lowered));
        return wide::fuse(db, lowered, &nodes, op, defs, covered);
    }
    if !Target::get(db).prefers_fusion(op, nodes.len()) {
        return None;
    }
    let mut end = checked(lowered, nodes.last()?.block)?.clone();
    let (helper, name) = names(op);
    let mut edits = Vec::with_capacity(nodes.len());
    let mut results = Vec::<VariableId>::with_capacity(nodes.len());
    for node in &nodes {
        let (low, high) = bounds(op, max, node.width)?;
        let result = bounded_int_ty(db, low, high);
        let mut inputs = node.inputs;
        for (input, producer) in inputs.iter_mut().zip(node.deps) {
            if let Some(i) = producer {
                input.var_id = results[i];
            }
        }
        let args = inputs.map(|v| GenericArgumentId::Type(lowered.variables[v.var_id].ty)).to_vec();
        let function = bounded_function(db, helper, name, args, &[("Result", result)])?;
        let location = node.location;
        let var_id = lowered.variables.alloc(Variable::with_default_context(db, result, location));
        edits.push(Statement::Call(StatementCall {
            function,
            inputs: inputs.to_vec(),
            outputs: vec![var_id],
            location,
            with_coupon: false,
            is_specialization_base_call: false,
        }));
        results.push(var_id);
    }
    let root = *results.last()?;
    let from = lowered.variables[root].ty;
    let args = [from, ty].map(GenericArgumentId::Type).to_vec();
    end.function = db.core_info().downcast_fn.concretize(db, args).lowered(db);
    end.inputs = vec![VarUsage { var_id: root, location: end.location }];
    end.arms[0].arm_selector = MatchArmSelector::VariantId(corelib::option_some_variant(db, ty));
    end.arms[1].arm_selector = MatchArmSelector::VariantId(corelib::option_none_variant(db, ty));
    end.arms[1].var_ids.clear();
    for (node, stmt) in nodes.iter().zip(edits) {
        lowered.blocks[node.block].statements.push(stmt);
    }
    connect(lowered, &nodes, end, covered);
    Some(())
}

fn connect<'db>(
    lowered: &mut Lowered<'db>,
    nodes: &[Node<'db>],
    end: MatchExternInfo<'db>,
    covered: &mut [bool],
) {
    let mut tail = BlockEnd::Match { info: MatchInfo::Extern(end) };
    for node in nodes.iter().rev() {
        covered[node.block.0] = true;
        lowered.blocks[node.block].end = tail;
        tail = BlockEnd::Goto(node.block, Default::default());
    }
}

/// Run after block deduplication and before implicit range-check arguments.
pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    if db.optimizations().skip_const_folding() || lowered.blocks.len() < 5 {
        return;
    }
    envelope::mixed::fold(db, lowered);
    let lib = priv_const_folding_info(db);
    let starts = lowered
        .blocks
        .iter()
        .filter_map(|(b, _)| {
            let info = checked(lowered, b)?;
            let (id, _) = info.function.get_extern(db)?;
            ((lib.uadd_fns.contains(&id)
                || lib.usub_fns.contains(&id)
                || lib.iadd_fns.contains(&id)
                || lib.isub_fns.contains(&id))
                && checked(lowered, info.arms[0].block_id)
                    .is_some_and(|next| next.function == info.function))
            .then_some(b)
        })
        .collect::<Vec<_>>();
    if starts.is_empty() {
        return;
    }
    let uses = UseSites::analyze(lowered);
    let preds = compute_predecessor_counts(lowered);
    let defs = OnceCell::new();
    let mut covered = vec![false; lowered.blocks.len()];
    let mut proposed = lowered.clone();
    let mut changed = false;
    for b in starts {
        if !covered[b.0] && fuse(db, &mut proposed, b, &uses, &preds, &defs, &mut covered).is_some()
        {
            changed = true;
        }
    }
    if changed {
        reorganize_blocks(&mut proposed);
        if validate(&proposed).is_ok() {
            *lowered = proposed;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_signed_bounds_and_policy() {
        let full = Target::SIERRA;
        let expensive = Target { max_materializations: 4, ..full };
        for op in [Operation::Add, Operation::Sub] {
            assert!(!full.prefers_fusion(op, 1));
            assert!(full.prefers_fusion(op, 2));
            assert!(!expensive.prefers_fusion(op, 12));
            assert!(!Target { downcast: false, ..full }.prefers_fusion(op, 12));
            assert!(bounds(op, u128::MAX, u128::MAX).is_none());
            assert!(bounds(op, 255, 509).is_none());
        }
        assert!(!Target { bounded_sub: false, ..full }.prefers_fusion(Operation::Sub, 2));
        assert!(!Target { bounded_add: false, ..full }.prefers_fusion(Operation::Add, 2));
        assert_eq!(bounds(Operation::Sub, 255, 1020), Some(((-765).into(), 255.into())));
        assert_eq!(bounds(Operation::Add, 255, 1020), Some((0.into(), 1020.into())));
    }
}

#[cfg(test)]
#[path = "region_test.rs"]
mod region_test;
