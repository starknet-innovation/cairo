//! Exact dynamic frames. Equality to a measured u32 length establishes
//! representability, prefix validity and complete consumption together.
//! Require the three rejected inputs to return the same pure value.
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::{ConcreteVariant, MatchArmSelector, TypeId, corelib};
use num_traits::Zero;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::ids::SemanticFunctionIdEx;
use crate::optimizations::OptimizationTarget;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, MatchArm, MatchExternInfo, MatchInfo, Statement, StatementCall,
    VarRemapping, VarUsage, Variable, VariableId,
};

#[derive(PartialEq)]
enum Constructor<'db> {
    Struct(TypeId<'db>, Vec<VariableId>),
    Variant(ConcreteVariant<'db>),
}

/// Follow only pure constructor chains starting at an empty tuple or
/// struct. Compare all variants and any state threaded alongside a result
/// by exact SSA identity, including the order of non-copyable values.
/// Refuse joins that remap any of that state. This also accepts loops
/// carrying an unchanged cursor and accumulator through every rejection.
fn rejection<'db>(lowered: &Lowered<'db>, mut id: BlockId) -> Option<Vec<Constructor<'db>>> {
    let mut result = Vec::new();
    let mut last = None;
    // This is a profitability guard, not an upper bound on legal programs.
    for _ in 0..8 {
        let block = &lowered.blocks[id];
        for stmt in &block.statements {
            if result.len() >= 8 {
                return None;
            }
            match stmt {
                Statement::StructConstruct(s) => {
                    let state = match s.inputs.as_slice() {
                        [] if last.is_none() => vec![],
                        [state @ .., arg] if last == Some(arg.var_id) && state.len() <= 8 => {
                            state.iter().map(|v| v.var_id).collect()
                        }
                        _ => return None,
                    };
                    result.push(Constructor::Struct(lowered.variables[s.output].ty, state));
                    last = Some(s.output);
                }
                Statement::EnumConstruct(s) if last == Some(s.input.var_id) => {
                    result.push(Constructor::Variant(s.variant));
                    last = Some(s.output);
                }
                _ => return None,
            }
        }
        match &block.end {
            BlockEnd::Goto(target, args) => {
                match args.len() {
                    0 => {}
                    1 => {
                        let (&to, from) = args.iter().next()?;
                        if last != Some(from.var_id) {
                            return None;
                        }
                        last = Some(to);
                    }
                    _ => return None,
                }
                id = *target;
            }
            BlockEnd::Return(args, _) => {
                let [ret] = args.as_slice() else { return None };
                return (last == Some(ret.var_id)).then_some(result);
            }
            _ => return None,
        }
    }
    None
}

struct Plan<'db> {
    cast: BlockId,
    slice: BlockId,
    test: BlockId,
    success: BlockId,
    failure: BlockId,
    header: VarUsage<'db>,
    source: VarUsage<'db>,
    front: VariableId,
    len: VarUsage<'db>,
}

fn plan<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    id: BlockId,
    facts: &mut Option<(Vec<usize>, UseSites)>,
) -> Option<Plan<'db>> {
    let BlockEnd::Match { info: MatchInfo::Extern(cast) } = &lowered.blocks[id].end else {
        return None;
    };
    let [header] = cast.inputs.as_slice() else { return None };
    let [ok, bad] = cast.arms.as_slice() else { return None };
    let &[n] = ok.var_ids.as_slice() else { return None };
    let lib = priv_const_folding_info(db);
    if !bad.var_ids.is_empty()
        || lowered.variables[n].ty != lib.u32
        || lowered.variables[header.var_id].ty != lib.felt252
        || cast.function.get_extern(db)?.0
            != ModuleHelper::core(db)
                .submodule("integer")
                .extern_function_id("u32_try_from_felt252")
    {
        return None;
    }
    let block = &lowered.blocks[ok.block_id];
    let [Statement::Const(zero)] = block.statements.as_slice() else { return None };
    let BlockEnd::Match { info: MatchInfo::Extern(slice) } = &block.end else { return None };
    let [src, start, width] = slice.inputs.as_slice() else { return None };
    let [hit, short] = slice.arms.as_slice() else { return None };
    let &[front] = hit.var_ids.as_slice() else { return None };
    if zero.boxed
        || zero.output != start.var_id
        || !zero.value.to_int(db)?.is_zero()
        || width.var_id != n
        || !short.var_ids.is_empty()
        || slice.function.get_extern(db)?.0 != lib.array_slice
    {
        return None;
    }
    let body = &lowered.blocks[hit.block_id];
    let [Statement::Call(measure)] = body.statements.as_slice() else { return None };
    let BlockEnd::Match { info: MatchInfo::Extern(test) } = &body.end else { return None };
    let [len, split] = test.inputs.as_slice() else { return None };
    let [extra, full] = test.arms.as_slice() else { return None };
    if !extra.var_ids.is_empty()
        || !full.var_ids.is_empty()
        || split.var_id != n
        || !lib.eq_fns.contains(&test.function.get_extern(db)?.0)
        || measure.with_coupon
        || measure.is_specialization_base_call
        || measure.function.get_extern(db)?.0 != lib.array_len
        || !matches!(measure.inputs.as_slice(),[xs] if xs.var_id==src.var_id)
        || measure.outputs.as_slice() != [len.var_id]
    {
        return None;
    }
    let (incoming, uses) = facts
        .get_or_insert_with(|| (compute_predecessor_counts(lowered), UseSites::analyze(lowered)));
    if [ok, hit, bad, full].iter().any(|arm| incoming[arm.block_id.0] != 1)
        || uses.use_count(n) != 2
        || uses.use_count(zero.output) != 1
        || uses.use_count(len.var_id) != 1
    {
        return None;
    }
    let rejected = rejection(lowered, bad.block_id)?;
    if rejected != rejection(lowered, short.block_id)?
        || rejected != rejection(lowered, extra.block_id)?
    {
        return None;
    }
    Some(Plan {
        cast: id,
        slice: ok.block_id,
        test: hit.block_id,
        success: full.block_id,
        failure: bad.block_id,
        header: *header,
        source: *src,
        front,
        len: *len,
    })
}

fn apply<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>, p: Plan<'db>) {
    let core = ModuleHelper::core(db);
    let ty = lowered.variables[p.header.var_id].ty;
    let location = p.header.location;
    let mut fresh = |ty| lowered.variables.alloc(Variable::with_default_context(db, ty, location));
    let wide = fresh(ty);
    let difference = fresh(ty);
    let nz = fresh(corelib::core_nonzero_ty(db, ty));
    let usage = |var_id| VarUsage { var_id, location };
    let call = |function, inputs, out| {
        Statement::Call(StatementCall {
            function,
            inputs,
            outputs: vec![out],
            location,
            with_coupon: false,
            is_specialization_base_call: false,
        })
    };
    let measurement = lowered.blocks[p.test].statements.pop().unwrap();
    let cast = &mut lowered.blocks[p.cast];
    cast.statements.extend([
        measurement,
        call(
            core.submodule("integer").function_id("u32_to_felt252", vec![]).lowered(db),
            vec![p.len],
            wide,
        ),
        call(
            core.function_id("felt252_sub", vec![]).lowered(db),
            vec![p.header, usage(wide)],
            difference,
        ),
    ]);
    let zero = MatchArmSelector::VariantId(corelib::jump_nz_zero_variant(db, ty));
    let nonzero = MatchArmSelector::VariantId(corelib::jump_nz_nonzero_variant(db, ty));
    cast.end = BlockEnd::Match {
        info: MatchInfo::Extern(MatchExternInfo {
            function: corelib::core_felt252_is_zero(db).lowered(db),
            inputs: vec![usage(difference)],
            location,
            arms: vec![
                MatchArm { arm_selector: zero, block_id: p.slice, var_ids: vec![] },
                MatchArm { arm_selector: nonzero, block_id: p.failure, var_ids: vec![nz] },
            ],
        }),
    };
    let slice = &mut lowered.blocks[p.slice];
    slice.statements.clear();
    slice.end = BlockEnd::Goto(
        p.success,
        VarRemapping { remapping: FromIterator::from_iter([(p.front, p.source)]) },
    );
}

pub(super) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    if !OptimizationTarget::get(db).exact_frame {
        return;
    }
    let mut facts = None;
    let edits: Vec<_> =
        lowered.blocks.iter().filter_map(|(id, _)| plan(db, lowered, id, &mut facts)).collect();
    if edits.is_empty() {
        return;
    }
    for edit in edits {
        apply(db, lowered, edit)
    }
    reorganize_blocks(lowered);
}
