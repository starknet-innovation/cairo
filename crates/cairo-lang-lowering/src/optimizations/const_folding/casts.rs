//! Carry a typed witness across a conversion to felt252. The field itself
//! is never assigned a signed or unsigned range. A witness comes either
//! from an actual conversion in this block or from a dominating success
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
    /// Only one conversion ends a block, so a reverse scan visits each
    /// statement at most once across all candidates in the function.
    fn local(&self, id: BlockId, input: VariableId) -> Option<Edit<'db>> {
        for stmt in self.lowered.blocks[id].statements.iter().rev() {
            let Statement::Call(call) = stmt else { continue };
            if call.outputs.as_slice() != [input] {
                continue;
            }
            let [arg] = call.inputs.as_slice() else { return None };
            if call.with_coupon || call.is_specialization_base_call {
                return None;
            }
            let (op, _) = call.function.get_extern(self.db)?;
            if self.lib.upcast_fns.contains(&op) {
                return self.success(arg.var_id);
            }
            return None;
        }
        None
    }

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
        let edit = site.local(id, input.var_id).or_else(|| {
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
