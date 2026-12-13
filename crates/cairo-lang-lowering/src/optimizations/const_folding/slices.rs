//! A successful slice carries its exact requested length. Its payload is
//! tracked only when all offsets into an immutable local array are known.

use std::rc::Rc;

use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use cairo_lang_utils::unordered_hash_set::UnorderedHashSet;
use num_traits::ToPrimitive;

use super::array_facts::Window;
use super::{ConstFoldingContext, VarInfo};
use crate::optimizations::OptimizationTarget;
use crate::{
    BlockEnd, MatchExternInfo, Statement, StatementCall, VarRemapping, VarUsage, VariableId,
};

#[derive(Default)]
pub(super) struct Lengths<'db> {
    // Key by SSA *output*. Indexing measurements by the input snapshot could
    // accidentally reuse a length defined in a non-dominating sibling block.
    measured: UnorderedHashMap<VariableId, VariableId>,
    sliced: UnorderedHashMap<VariableId, VarUsage<'db>>,
    local: UnorderedHashSet<Window>,
}

impl<'db> Lengths<'db> {
    pub(super) fn has_local(&self) -> bool {
        !self.local.is_empty()
    }

    pub(super) fn reader_extent(&self, arg: &VarInfo<'db>) -> Option<usize> {
        let VarInfo::Struct(members) = arg else { return None };
        let [Some(item)] = members.as_slice() else { return None };
        let VarInfo::Snapshot(snapshot) = item.as_ref() else { return None };
        let VarInfo::Array(view) = snapshot.as_ref() else { return None };
        self.local.contains(view).then(|| view.len())
    }
}

impl<'db> ConstFoldingContext<'db, '_> {
    fn window(&self, source: VariableId) -> Option<Window> {
        let VarInfo::Snapshot(payload) = self.var_info.get(&source)?.as_ref() else { return None };
        let VarInfo::Array(window) = payload.as_ref() else { return None };
        Some(*window)
    }

    pub(super) fn array_length(&mut self, call: &StatementCall<'db>) -> Option<Statement<'db>> {
        let [source] = call.inputs.as_slice() else { return None };
        let &[output] = call.outputs.as_slice() else { return None };
        if let Some(view) = self.window(source.var_id) {
            let size = view.len();
            return Some(self.propagate_const_and_get_statement(size.into(), output));
        }
        if !OptimizationTarget::get(self.db).cursor_pop {
            return None;
        }
        self.lengths.measured.insert(output, source.var_id);
        if let Some(&size) = self.lengths.sliced.get(&source.var_id) {
            if let Some(value) = self.as_int(size.var_id) {
                return Some(self.propagate_const_and_get_statement(value.clone(), output));
            }
            self.var_info.insert(output, VarInfo::Var(size).into());
        }
        None
    }

    pub(super) fn slice(&mut self, info: &MatchExternInfo<'db>) -> Option<BlockEnd<'db>> {
        let [source, start, size] = info.inputs.as_slice() else { return None };
        let [hit, miss] = info.arms.as_slice() else { return None };
        let &[output] = hit.var_ids.as_slice() else { return None };
        if !miss.var_ids.is_empty()
            || !OptimizationTarget::get(self.db).cursor_pop
            || self.variables[output].ty != self.variables[source.var_id].ty
        {
            return None;
        }
        self.lengths.sliced.insert(output, *size);
        let start = self.as_int(start.var_id)?.to_usize()?;
        let identity = || {
            BlockEnd::Goto(
                hit.block_id,
                VarRemapping { remapping: FromIterator::from_iter([(output, *source)]) },
            )
        };
        if start == 0
            && (self.lengths.measured.get(&size.var_id) == Some(&source.var_id)
                || self.lengths.sliced.get(&source.var_id).is_some_and(|v| v.var_id == size.var_id))
        {
            return Some(identity());
        }
        let size = self.as_int(size.var_id)?.to_usize()?;
        let view = self.window(source.var_id)?;
        let Some(sub) = view.slice(start, size) else {
            return Some(BlockEnd::Goto(miss.block_id, Default::default()));
        };
        if (1..=super::cursor::local::MAX_LOCAL_READS).contains(&size)
            && self.array_facts.elements(sub).iter().all(Option::is_some)
        {
            self.lengths.local.insert(sub);
        }
        self.var_info.insert(output, Rc::new(VarInfo::Array(sub)).wrap_with_snapshots(1));
        (sub == view).then(identity)
    }
}
