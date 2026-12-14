//! A late guard decision can leave a constructor feeding a match, with
//! no remaining constant folding pass. Forward the actual payload once.
//! Never skip intervening statements or duplicate a shared construction.
use cairo_lang_semantic::MatchArmSelector;
use cairo_lang_semantic::corelib::{core_bool_enum, unit_ty};
use cairo_lang_semantic::helper::ModuleHelper;
use salsa::Database;

use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::ids::SemanticFunctionIdEx;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{BlockEnd, Lowered, MatchInfo, Statement, VarRemapping};

pub(super) fn close<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let mut sites = None;
    let mut edits = vec![];
    for (id, block) in lowered.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Enum(info) } = &block.end else { continue };
        let (value, invert) = match block.statements.as_slice() {
            [.., Statement::EnumConstruct(value)] if value.output == info.input.var_id => {
                (value, false)
            }
            [.., Statement::EnumConstruct(value), Statement::Call(call)]
                if call.inputs.len() == 1
                    && call.inputs[0].var_id == value.output
                    && call.outputs.as_slice() == [info.input.var_id]
                    && !call.with_coupon
                    && !call.is_specialization_base_call
                    && info.arms.len() == 2
                    && info.concrete_enum_id == core_bool_enum(db)
                    && call.function
                        == ModuleHelper::core(db)
                            .function_id("bool_not_impl", vec![])
                            .lowered(db) =>
            {
                (value, true)
            }
            _ => continue,
        };
        let (uses, preds) = sites.get_or_insert_with(|| {
            (UseSites::analyze(lowered), compute_predecessor_counts(lowered))
        });
        let tag = &value.variant;
        if tag.concrete_enum_id != info.concrete_enum_id
            || uses.use_count(value.output) != 1
            || uses.use_count(info.input.var_id) != 1
            || !info.arms.get(tag.idx).is_some_and(
                |arm| matches!(&arm.arm_selector,MatchArmSelector::VariantId(v) if v==tag),
            )
        {
            continue;
        }
        // Only core bool is inverted. Both variants carry unit.
        let index = tag.idx ^ usize::from(invert);
        let arm = &info.arms[index];
        let [out] = arm.var_ids.as_slice() else { continue };
        if arm.block_id.0 <= id.0
            || preds[arm.block_id.0] != 1
            || lowered.variables[*out].ty != lowered.variables[value.input.var_id].ty
            || !matches!(&arm.arm_selector,MatchArmSelector::VariantId(v) if v.idx == index && v.concrete_enum_id == info.concrete_enum_id)
        {
            continue;
        }
        let mut args = VarRemapping::default();
        let mut keep = block.statements.len() - 1 - usize::from(invert);
        // A now-dead Boolean payload can hide two identical continuations.
        // Drop only the adjacent, single-use core unit constructor. Even a
        // unit-valued call must stay, as it can fail or perform effects.
        if let Some(Statement::StructConstruct(unit)) = block.statements[..keep].last()
            && unit.inputs.is_empty()
            && unit.output == value.input.var_id
            && uses.use_count(unit.output) == 1
            && uses.use_count(*out) == 0
            && info.concrete_enum_id == core_bool_enum(db)
            && lowered.variables[unit.output].ty == unit_ty(db)
        {
            keep -= 1;
        } else {
            args.insert(*out, value.input);
        }
        edits.push((id, BlockEnd::Goto(arm.block_id, args), keep));
    }
    if !edits.is_empty() {
        for (id, end, n) in edits {
            let block = &mut lowered.blocks[id];
            block.end = end;
            block.statements.truncate(n);
        }
        reorganize_blocks(lowered);
    }
}
