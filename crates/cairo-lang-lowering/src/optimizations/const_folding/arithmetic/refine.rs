//! On the underflow edge of an unsigned comparison, a directional downcast
//! can check the same predicate and return a typed copy of the input. Only
//! commit the change when an arithmetic rewrite consumes that copy.
use cairo_lang_semantic::corelib::{self, CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector};
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_traits::ToPrimitive;
use salsa::Database;

use super::ConstFoldingContext;
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::blocks::Blocks;
use crate::ids::SemanticFunctionIdEx;
use crate::{
    BlockEnd, BlockId, Lowered, MatchArm, MatchExternInfo, MatchInfo, Statement, VarUsage,
    Variable, VariableId,
};

#[derive(Default)]
pub(super) struct Guards<'db> {
    analysis: Option<(UseSites, Dominators, Vec<usize>)>,
    plans: Vec<(BlockId, VarUsage<'db>, VarUsage<'db>)>,
    scopes: UnorderedHashMap<BlockId, Vec<usize>>,
    installed: Vec<VariableId>,
}

impl<'db> Guards<'db> {
    pub(super) fn analyze(db: &'db dyn Database, lowered: &Lowered<'db>) -> Self {
        let lib = super::super::priv_const_folding_info(db);
        let mut this = Self::default();
        let mut literals = vec![false; lowered.variables.len()];
        for (_, block) in lowered.blocks.iter() {
            for stmt in &block.statements {
                if let Statement::Const(c) = stmt
                    && !c.boxed
                {
                    literals[c.output.index()] = true;
                }
            }
            if let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end
                && info.function.get_extern(db).is_some_and(|(id, _)| lib.usub_fns.contains(&id))
                && info.inputs.iter().any(|x| literals[x.var_id.index()])
            {
                this.analysis = Some((
                    UseSites::analyze(lowered),
                    Dominators::analyze(lowered),
                    compute_predecessor_counts(lowered),
                ));
                break;
            }
        }
        this
    }

    /// Only called for a surviving core unsigned overflowing subtraction.
    pub(super) fn record(
        &mut self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        id: BlockId,
        info: &MatchExternInfo<'db>,
    ) -> Option<()> {
        let (uses, dom, preds) = self.analysis.as_ref()?;
        let [ok, err] = info.arms.as_slice() else { return None };
        let [a, b] = info.inputs.as_slice() else { return None };
        let ty = ctx.variables[a.var_id].ty;
        let full = ctx.unsigned_interval(ty)?;
        if full.lo != 0
            || ty != ctx.variables[b.var_id].ty
            || preds[err.block_id.0] != 1
            || err.block_id.0 <= id.0
            || ok.var_ids.len() != 1
            || err.var_ids.len() != 1
            || uses.use_count(ok.var_ids[0]) != 0
            || uses.use_count(err.var_ids[0]) != 0
        {
            return None;
        }
        let (wide, lo, hi) = match (ctx.as_int(a.var_id), ctx.as_int(b.var_id)) {
            (None, Some(k)) => (*a, 0, k.to_u128()?.checked_sub(1)?),
            (Some(k), None) => (*b, k.to_u128()?.checked_add(1)?, full.hi),
            _ => return None,
        };
        if lo > hi || hi > full.hi || ctx.widened_from.contains_key(&wide.var_id) {
            return None;
        }
        let idx = self.plans.len();
        let mut referenced = false;
        for (site, _) in uses.use_locs(wide.var_id) {
            let consumer = site.block();
            if consumer.0 > id.0 && dom.dominates(err.block_id, consumer) {
                referenced = true;
                self.scopes.entry(consumer).or_default().push(idx);
            }
        }
        if !referenced {
            return None;
        }
        let narrow = bounded_int_ty(ctx.db, lo.into(), hi.into());
        let var_id =
            ctx.variables.alloc(Variable::with_default_context(ctx.db, narrow, info.location));
        self.plans.push((id, wide, VarUsage { var_id, location: info.location }));
        Some(())
    }

    /// Scoped overrides never enter the incoming-edge analysis. Derived
    /// arithmetic outputs have fresh SSA IDs and can outlive the override.
    pub(super) fn enter(&mut self, ctx: &mut ConstFoldingContext<'db, '_>, block: BlockId) {
        if let Some(indices) = self.scopes.get(&block) {
            for &idx in indices.iter().rev() {
                let (_, wide, narrow) = self.plans[idx];
                if !ctx.widened_from.contains_key(&wide.var_id) {
                    ctx.widened_from.insert(wide.var_id, narrow);
                    self.installed.push(wide.var_id);
                }
            }
        }
    }

    pub(super) fn leave(&mut self, ctx: &mut ConstFoldingContext<'db, '_>) {
        for v in self.installed.drain(..) {
            ctx.widened_from.remove(&v);
        }
    }

    pub(super) fn finish(self, ctx: &ConstFoldingContext<'db, '_>, blocks: &mut Blocks<'db>) {
        if self.plans.is_empty() {
            return;
        }
        let db = ctx.db;
        let mut needed = vec![false; ctx.variables.len()];
        for (_, block) in blocks.iter() {
            for input in block.statements.iter().flat_map(Statement::inputs) {
                needed[input.var_id.index()] = true;
            }
        }
        for (id, wide, narrow) in self.plans {
            if !needed[narrow.var_id.index()] {
                continue;
            }
            let BlockEnd::Match { info: MatchInfo::Extern(info) } = &mut blocks[id].end else {
                unreachable!()
            };
            let ty = ctx.variables[narrow.var_id].ty;
            let args = [ctx.variables[wide.var_id].ty, ty].map(GenericArgumentId::Type).to_vec();
            info.function = db.core_info().downcast_fn.concretize(db, args).lowered(db);
            info.inputs = vec![wide];
            info.arms = vec![
                MatchArm {
                    arm_selector: MatchArmSelector::VariantId(corelib::option_some_variant(db, ty)),
                    block_id: info.arms[1].block_id,
                    var_ids: vec![narrow.var_id],
                },
                MatchArm {
                    arm_selector: MatchArmSelector::VariantId(corelib::option_none_variant(db, ty)),
                    block_id: info.arms[0].block_id,
                    var_ids: vec![],
                },
            ];
        }
    }
}
