//! Move a checked conversion back through a tree of single-use unsigned joins.
//! Collect a complete plan without touching the IR. Every edge must supply a
//! typed proof of inclusion, an exact literal, or another proven join.
use std::rc::Rc;

use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::items::constant::{ConstValue, TypeRange};
use cairo_lang_semantic::{GenericArgumentId, TypeId};
use cairo_lang_utils::Intern;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_bigint::BigInt;
use num_traits::Zero;
use salsa::Database;

use super::{VarInfo, priv_const_folding_info};
use crate::analysis::use_sites::UseSites;
use crate::ids::SemanticFunctionIdEx;
use crate::{
    BlockEnd, BlockId, Lowered, MatchInfo, Statement, StatementCall, StatementConst, VarUsage,
    VariableId,
};

enum Source<'db> {
    Narrow(VarUsage<'db>, TypeId<'db>),
    Literal(BigInt),
    /// Index in the plan. Each internal join produces a new typed SSA value.
    Join(usize),
}

struct Edge<'db> {
    pred: BlockId,
    wide: VariableId,
    destination: usize,
    source: Source<'db>,
}

struct Analysis<'a, 'db> {
    db: &'db dyn Database,
    incoming: UnorderedHashMap<BlockId, Vec<BlockId>>,
    origins: &'a UnorderedHashMap<VariableId, VarUsage<'db>>,
    facts: &'a UnorderedHashMap<VariableId, Rc<VarInfo<'db>>>,
}

impl<'db> Analysis<'_, 'db> {
    fn plan(
        &self,
        lowered: &Lowered<'db>,
        uses: &UseSites,
        root: BlockId,
        input: VariableId,
        range: &TypeRange,
    ) -> Option<Vec<Edge<'db>>> {
        let lib = priv_const_folding_info(self.db);
        let mut pending = vec![(root, input)];
        let mut edges = vec![];
        // A worklist bounds stack use for deeply nested selections. SSA and the
        // single-consumer condition prevent a shared subtree being rewritten twice.
        let mut index = 0;
        while index < pending.len() {
            let (id, wide) = pending[index];
            if uses.use_count(wide) != 1 {
                return None;
            }
            for &pred in self.incoming.get(&id)? {
                if pred.0 >= id.0 {
                    return None;
                }
                let BlockEnd::Goto(_, remap) = &lowered.blocks[pred].end else { return None };
                let value = remap.get(&wide)?.var_id;
                let source = if let Some(&src) = self.origins.get(&value) {
                    let from = lowered.variables[src.var_id].ty;
                    let bound = lib.type_value_ranges.get(&from)?;
                    if !bound.min.is_zero() || bound.max > range.max {
                        return None;
                    }
                    Source::Narrow(src, from)
                } else if let Some(VarInfo::Const(c)) = self.facts.get(&value).map(Rc::as_ref) {
                    let ConstValue::Int(n, _) = c.long(self.db) else { return None };
                    if n < &range.min || n > &range.max {
                        return None;
                    }
                    Source::Literal(n.clone())
                } else {
                    pending.push((pred, value));
                    Source::Join(pending.len() - 1)
                };
                edges.push(Edge { pred, wide, destination: index, source });
            }
            index += 1;
        }
        Some(edges)
    }
}

pub(super) fn fold<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    origins: &UnorderedHashMap<VariableId, VarUsage<'db>>,
    facts: &UnorderedHashMap<VariableId, Rc<VarInfo<'db>>>,
) {
    let lib = priv_const_folding_info(db);
    let mut analysis = Analysis { db, incoming: Default::default(), origins, facts };
    let mut uses = None;
    for id in (0..lowered.blocks.len()).map(BlockId) {
        let block = &lowered.blocks[id];
        if let BlockEnd::Goto(target, _) = &block.end {
            analysis.incoming.entry(*target).or_default().push(id);
            continue;
        }
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        if !analysis.incoming.contains_key(&id) {
            continue;
        }
        let Some((func, _)) = info.function.get_extern(db) else { continue };
        if lib.downcast_fns.get(&func) != Some(&false) {
            continue;
        }
        let wide = info.inputs[0].var_id;
        let dst = info.arms[0].var_ids[0];
        let success = info.arms[0].block_id;
        let location = info.location;
        let ty = lowered.variables[dst].ty;
        let Some(range) = lib.type_value_ranges.get(&ty) else { continue };
        if !range.min.is_zero() || range.max.bits() > 128 {
            continue;
        }
        let uses = uses.get_or_insert_with(|| UseSites::analyze(lowered));
        let Some(edges) = analysis.plan(lowered, uses, id, wide, range) else { continue };
        let mut slots = vec![dst];
        for Edge { pred, wide, destination, source } in edges {
            let block = &mut lowered.blocks[pred];
            let BlockEnd::Goto(_, remap) = &mut block.end else { unreachable!() };
            remap.swap_remove(&wide);
            let mut fresh = || lowered.variables.alloc(lowered.variables[dst].clone());
            let value = match source {
                Source::Narrow(src, from) if from == ty => src,
                Source::Narrow(src, from) => {
                    let args = [from, ty].map(GenericArgumentId::Type).to_vec();
                    let function = db.core_info().upcast_fn.concretize(db, args).lowered(db);
                    let var_id = fresh();
                    block.statements.push(Statement::Call(StatementCall {
                        function,
                        inputs: vec![src],
                        outputs: vec![var_id],
                        location,
                        with_coupon: false,
                        is_specialization_base_call: false,
                    }));
                    VarUsage { var_id, location }
                }
                Source::Literal(value) => {
                    let var_id = fresh();
                    let c = ConstValue::Int(value, ty).intern(db);
                    block.statements.push(Statement::Const(StatementConst::new_flat(c, var_id)));
                    VarUsage { var_id, location }
                }
                Source::Join(index) => {
                    debug_assert_eq!(slots.len(), index);
                    let var_id = fresh();
                    slots.push(var_id);
                    VarUsage { var_id, location }
                }
            };
            remap.insert(slots[destination], value);
        }
        lowered.blocks[id].end = BlockEnd::Goto(success, Default::default());
    }
}
