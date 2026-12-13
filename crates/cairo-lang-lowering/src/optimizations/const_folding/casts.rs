//! Carry a typed witness across a conversion to felt252. The field itself
//! is never assigned a signed or unsigned range. A witness comes either
//! from a dominating conversion statement or from a dominating success
//! payload for the identical SSA input.
use cairo_lang_semantic::GenericArgumentId;
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::items::constant::TypeRange;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use super::{ConstFoldingLibfuncInfo, priv_const_folding_info};
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::ids::SemanticFunctionIdEx;
use crate::optimizations::OptimizationTarget;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, MatchExternInfo, MatchInfo, Statement, StatementCall, VarRemapping,
    VarUsage, VariableId,
};

#[derive(Clone, Copy)]
struct Check {
    success: BlockId,
    failure: BlockId,
    payload: VariableId,
}

type Edit<'db> = (Option<Statement<'db>>, BlockEnd<'db>);

fn includes(outer: &TypeRange, inner: &TypeRange) -> bool {
    outer.min <= inner.min && inner.max <= outer.max
}

struct Site<'a, 'db> {
    db: &'db dyn Database,
    lib: &'a ConstFoldingLibfuncInfo<'db>,
    lowered: &'a Lowered<'db>,
    info: &'a MatchExternInfo<'db>,
    check: Check,
    split: bool,
    target: OptimizationTarget,
}

impl<'db> Site<'_, 'db> {
    fn success(&self, source: VariableId) -> Option<Edit<'db>> {
        let dest = self.check.payload;
        let src = &self.lowered.variables[source];
        let ty = self.lowered.variables[dest].ty;
        if src.info.copyable.is_err() || src.info.droppable.is_err() {
            return None;
        }
        let arg = VarUsage { var_id: source, location: self.info.location };
        if src.ty == ty {
            // Also handles ContractAddress and ClassHash. Neither is an
            // integer type accepted by Sierra's generic upcast.
            let mut remap = VarRemapping::default();
            remap.insert(dest, arg);
            return Some((None, BlockEnd::Goto(self.check.success, remap)));
        }
        let from = self.lib.type_value_ranges.get(&src.ty)?;
        let to = self.lib.type_value_ranges.get(&ty)?;
        // The generic libfunc accepts these ten primitive integer types,
        // not the address wrappers or u256. The embedded interval
        // [-2^127, 2^128) is injective modulo the Cairo field prime.
        if !self.lib.type_info.contains_key(&src.ty)
            || !self.lib.type_info.contains_key(&ty)
            || from.max.bits() > 128
            || to.max.bits() > 128
        {
            return None;
        }
        let db = self.db;
        let args = [src.ty, ty].map(GenericArgumentId::Type).to_vec();
        if includes(to, from) {
            let call = StatementCall {
                function: db.core_info().upcast_fn.concretize(db, args).lowered(db),
                inputs: vec![arg],
                outputs: vec![dest],
                with_coupon: false,
                location: self.info.location,
                is_specialization_base_call: false,
            };
            return Some((
                Some(Statement::Call(call)),
                BlockEnd::Goto(self.check.success, Default::default()),
            ));
        }
        // A split's wide arm returns high and low. Never replace it with
        // the empty error payload of a checked cast. Integer downcasts
        // need just one check on overflow, and at most two on success.
        if self.split || !self.target.downcast {
            return None;
        }
        let mut narrowed = self.info.clone();
        narrowed.function = db.core_info().downcast_fn.concretize(db, args).lowered(db);
        narrowed.inputs = vec![arg];
        Some((None, BlockEnd::Match { info: MatchInfo::Extern(narrowed) }))
    }

    fn failure(&self, prior: VariableId) -> Option<Edit<'db>> {
        if self.split {
            return None;
        }
        let from = self.lowered.variables[prior].ty;
        let to = self.lowered.variables[self.check.payload].ty;
        let ranges = &self.lib.type_value_ranges;
        // Interval inclusion implies inclusion of images even for a
        // signed domain, whose canonical field values wrap at zero.
        if !includes(ranges.get(&from)?, ranges.get(&to)?) {
            return None;
        }
        Some((None, BlockEnd::Goto(self.check.failure, Default::default())))
    }
}

/// Index the prefix ending at the latest conversion site. A record may
/// be serialized entirely before its first field is checked. Requiring
/// local definitions would then hide every witness after that first test.
#[derive(Default)]
struct Embeddings {
    next: usize,
    sources: UnorderedHashMap<VariableId, (BlockId, VariableId)>,
}

impl Embeddings {
    fn find<'db>(
        &mut self,
        site: &Site<'_, 'db>,
        id: BlockId,
        input: VariableId,
        dominance: &mut Option<Dominators>,
    ) -> Option<VariableId> {
        for block in (self.next..=id.0).map(BlockId) {
            for stmt in &site.lowered.blocks[block].statements {
                let Statement::Call(c) = stmt else { continue };
                let [arg] = c.inputs.as_slice() else { continue };
                let &[out] = c.outputs.as_slice() else { continue };
                if !c.with_coupon
                    && !c.is_specialization_base_call
                    && site.lowered.variables[out].ty == site.lib.felt252
                    && c.function
                        .get_extern(site.db)
                        .is_some_and(|(op, _)| site.lib.upcast_fns.contains(&op))
                {
                    self.sources.insert(out, (block, arg.var_id));
                }
            }
        }
        self.next = id.0 + 1;
        let &(block, source) = self.sources.get(&input)?;
        (block == id
            || dominance
                .get_or_insert_with(|| Dominators::analyze(site.lowered))
                .dominates(block, id))
        .then_some(source)
    }
}

/// Use the original topological graph for all proofs. Commit edits together,
/// then expose the narrower operands to checked arithmetic and CSE.
pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    if lowered.blocks.len() < 3 {
        return;
    }
    let lib = priv_const_folding_info(db);
    let target = OptimizationTarget::get(db);
    if !target.upcast {
        return;
    }

    let mut checks = UnorderedHashMap::<VariableId, Vec<Check>>::default();
    let mut embeddings = Embeddings::default();
    let mut incoming = None;
    let mut dominance = None;
    let mut changes = Vec::new();
    for (id, block) in lowered.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        let [input] = info.inputs.as_slice() else { continue };
        if lowered.variables[input.var_id].ty != lib.felt252 {
            continue;
        }
        let Some((func, _)) = info.function.get_extern(db) else { continue };
        let split = func == lib.u128s_from_felt252;
        if !split && lib.downcast_fns.get(&func) != Some(&false) {
            continue;
        }
        let [ok, err] = info.arms.as_slice() else { continue };
        let &[payload] = ok.var_ids.as_slice() else { continue };
        let ty = lowered.variables[payload].ty;
        if !lib.type_value_ranges.contains_key(&ty)
            || (split && (ty != lib.u128 || err.var_ids.len() != 2))
            || (!split && !err.var_ids.is_empty())
        {
            continue;
        }
        let check = Check { success: ok.block_id, failure: err.block_id, payload };
        // Defining a successful payload here must dominate all of its uses.
        let pred = incoming.get_or_insert_with(|| compute_predecessor_counts(lowered));
        if pred[check.success.0] != 1 {
            continue;
        }
        let site = Site { db, lib, lowered, info, check, split, target };
        let history = checks.entry(input.var_id).or_default();
        let edit = embeddings
            .find(&site, id, input.var_id, &mut dominance)
            .and_then(|source| site.success(source))
            .or_else(|| {
                // Bound lookup cost even with many mutually exclusive arms.
                history.iter().rev().take(8).find_map(|prior| {
                    let dom = dominance.get_or_insert_with(|| Dominators::analyze(lowered));
                    let proven = |arm: BlockId| pred[arm.0] == 1 && dom.dominates(arm, id);
                    if proven(prior.success) {
                        site.success(prior.payload)
                    } else if proven(prior.failure) {
                        site.failure(prior.payload)
                    } else {
                        None
                    }
                })
            });
        // An equivalent directional guard still carries a fresh witness.
        if !matches!(edit, Some((_, BlockEnd::Goto(..)))) {
            history.push(check);
        }
        if let Some((stmt, end)) = edit {
            changes.push((id, stmt, end));
        }
    }
    if changes.is_empty() {
        return;
    }
    for (id, stmt, end) in changes {
        if let Some(stmt) = stmt {
            lowered.blocks[id].statements.push(stmt);
        }
        lowered.blocks[id].end = end;
    }
    reorganize_blocks(lowered);
}
