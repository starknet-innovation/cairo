//! Refine both arms of an unsigned comparison. A directional downcast
//! suffices for one live witness. A two-way constraint can produce both
//! witnesses for the same single range check per path.
use cairo_lang_semantic::corelib::{self, CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector};
use cairo_lang_utils::Intern;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_traits::ToPrimitive;
use salsa::Database;

use super::ConstFoldingContext;
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::blocks::Blocks;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::{
    BlockEnd, BlockId, Lowered, MatchArm, MatchExternInfo, MatchInfo, Statement, VarUsage,
    Variable, VariableId,
};

struct Plan<'db> {
    block: BlockId,
    source: VarUsage<'db>,
    targets: [BlockId; 2],
    outputs: [VariableId; 2],
    constrain: Option<FunctionId<'db>>,
}

#[derive(Default)]
pub(super) struct Guards<'db> {
    analysis: Option<(UseSites, Dominators, Vec<usize>)>,
    plans: Vec<Plan<'db>>,
    scopes: UnorderedHashMap<BlockId, Vec<(VariableId, VarUsage<'db>)>>,
    installed: Vec<(VariableId, Option<VarUsage<'db>>)>,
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
        demand: &mut super::Demand,
    ) -> Option<()> {
        let (uses, dom, preds) = self.analysis.as_ref()?;
        let [ok, err] = info.arms.as_slice() else { return None };
        let [a, b] = info.inputs.as_slice() else { return None };
        if ctx.variables[a.var_id].ty != ctx.variables[b.var_id].ty
            || info.arms.iter().any(|arm| {
                preds[arm.block_id.0] != 1
                    || arm.block_id.0 <= id.0
                    || arm.var_ids.len() != 1
                    || uses.use_count(arm.var_ids[0]) != 0
            })
        {
            return None;
        }
        // 'a - b' underflows precisely on a < b. For a literal left
        // operand k the low values of b take the non-underflow arm.
        let (wide, boundary, targets) = match (ctx.as_int(a.var_id), ctx.as_int(b.var_id)) {
            (None, Some(k)) => (*a, k.to_u128()?, [err.block_id, ok.block_id]),
            (Some(k), None) => (*b, k.to_u128()?.checked_add(1)?, [ok.block_id, err.block_id]),
            _ => return None,
        };
        let source = ctx.widened_from.get(&wide.var_id).copied().unwrap_or(wide);
        let input = ctx.variables[source.var_id].ty;
        let ranges = ctx.unsigned_interval(input)?.partition(boundary)?;
        let mut sites = [Vec::new(), Vec::new()];
        for (site, _) in uses.use_locs(wide.var_id) {
            let consumer = site.block();
            if consumer.0 <= id.0 {
                continue;
            }
            for i in 0..2 {
                if dom.dominates(targets[i], consumer) && sites[i].last() != Some(&consumer) {
                    sites[i].push(consumer);
                }
            }
        }
        let target = super::Target::get(ctx.db);
        let enabled = target.witnesses(sites.each_ref().map(Vec::len));
        for (side, allowed) in sites.iter_mut().zip(enabled) {
            if !allowed {
                side.clear();
            }
        }
        if !enabled.contains(&true) {
            return None;
        }
        let db = ctx.db;
        let types = ranges.map(|r| bounded_int_ty(db, r.lo.into(), r.hi.into()));
        let constrain = if !target.downcast || enabled == [true, true] {
            let value = ConstValue::Int(boundary.into(), ctx.felt252).intern(db);
            let args = vec![GenericArgumentId::Type(input), GenericArgumentId::Constant(value)];
            Some(super::bounded_function(
                db,
                "ConstrainHelper",
                "bounded_int_constrain",
                args,
                &[("LowT", types[0]), ("HighT", types[1])],
            )?)
        } else {
            None
        };
        let outputs = types
            .map(|ty| ctx.variables.alloc(Variable::with_default_context(db, ty, info.location)));
        for (var_id, blocks) in outputs.into_iter().zip(sites) {
            demand.link(var_id, source.var_id);
            let narrowed = VarUsage { var_id, location: info.location };
            for block in blocks {
                self.scopes.entry(block).or_default().push((wide.var_id, narrowed));
            }
        }
        self.plans.push(Plan { block: id, source, targets, outputs, constrain });
        Some(())
    }

    /// The most deeply nested dominating comparison refines its parent.
    /// Restore earlier evidence before analyzing the next block's incoming
    /// edges. Results defined inside the region retain their own SSA IDs.
    pub(super) fn enter(&mut self, ctx: &mut ConstFoldingContext<'db, '_>, block: BlockId) {
        if let Some(bindings) = self.scopes.get(&block) {
            for &(wide, narrow) in bindings {
                self.installed.push((wide, ctx.widened_from.insert(wide, narrow)));
            }
        }
    }

    pub(super) fn leave(&mut self, ctx: &mut ConstFoldingContext<'db, '_>) {
        for (var, old) in self.installed.drain(..).rev() {
            if let Some(value) = old {
                ctx.widened_from.insert(var, value);
            } else {
                ctx.widened_from.remove(&var);
            }
        }
    }

    pub(super) fn finish(
        self,
        ctx: &ConstFoldingContext<'db, '_>,
        blocks: &mut Blocks<'db>,
        needed: &[bool],
    ) {
        let db = ctx.db;
        for Plan { block, source, targets, outputs, constrain } in self.plans {
            let BlockEnd::Match { info: MatchInfo::Extern(info) } = &mut blocks[block].end else {
                unreachable!()
            };
            let [low, high] = outputs.map(|out| ctx.variables[out].ty);
            let arm = |i: usize, selector, live| MatchArm {
                arm_selector: MatchArmSelector::VariantId(selector),
                block_id: targets[i],
                var_ids: if live { vec![outputs[i]] } else { vec![] },
            };
            match outputs.map(|out| needed[out.index()]) {
                [false, false] => continue,
                live if live == [true, true] || !super::Target::get(db).downcast => {
                    info.function = constrain.expect("two-way witness was planned");
                    info.arms = vec![
                        arm(0, corelib::result_ok_variant(db, low, high), true),
                        arm(1, corelib::result_err_variant(db, low, high), true),
                    ];
                }
                [_, use_high] => {
                    let i = usize::from(use_high);
                    let ty = [low, high][i];
                    let args =
                        [ctx.variables[source.var_id].ty, ty].map(GenericArgumentId::Type).to_vec();
                    info.function = db.core_info().downcast_fn.concretize(db, args).lowered(db);
                    info.arms = vec![
                        arm(i, corelib::option_some_variant(db, ty), true),
                        arm(1 - i, corelib::option_none_variant(db, ty), false),
                    ];
                }
            }
            info.inputs = vec![source];
        }
    }
}
