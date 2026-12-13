//! Eliminate the redundant credit in a closed debit-first transfer loop.
//!
//! At every successful prefix, remaining + spent = initial. If the next
//! debit succeeds, spent + amount <= initial, so its credit cannot fail.
//! Keep each debit and recover the credit once when the loop returns.
//! Analysis and edits to both units share one query before metering,
//! inlining and specialization. The source borrow check is unchanged.
use cairo_lang_defs::ids::{ModuleItemId, NamedLanguageElementId};
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::{ConstValue, ConstValueId};
use cairo_lang_semantic::items::functions::{GenericFunctionId, ImplGenericFunctionId};
use cairo_lang_semantic::items::imp::ImplLongId;
use cairo_lang_semantic::items::module::ModuleSemantic;
use num_traits::Zero;
use salsa::Database;

use super::{Kind, canonical, narrow, wrapper};
use crate::db::LoweringGroup;
use crate::ids::{
    ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, FunctionId, FunctionLongId,
    GeneratedFunction, GeneratedFunctionKey,
};
use crate::optimizations::validate::validate;
use crate::{
    BlockEnd, BlockId, Lowered, LoweringStage, MatchInfo, Statement, StatementCall, StatementConst,
    VarUsage, VariableId,
};

fn plain(call: &StatementCall<'_>) -> bool {
    !call.with_coupon && !call.is_specialization_base_call
}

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

/// Recognize the two assignment forwarding layers by identity and body.
/// Confirm the resolved operator, including the installed panic wrapper.
fn operator<'db>(
    db: &'db dyn Database,
    call: &StatementCall<'db>,
    kind: Kind,
) -> Option<FunctionId<'db>> {
    let mut f = call.function;
    let names = match kind {
        Kind::Debit => [("DeprecatedSubAssign", "sub_assign"), ("SubEqImpl", "sub_eq")],
        Kind::Sum => [("DeprecatedAddAssign", "add_assign"), ("AddEqImpl", "add_eq")],
    };
    let core = ModuleHelper::core(db);
    if call.outputs.len() == 2 {
        for (index, (name, method)) in names.into_iter().enumerate() {
            let module = if index == 0 {
                core.submodule("ops").submodule("arith")
            } else {
                core.submodule("integer").submodule("op_eq_by_op")
            };
            if !implementation(db, f, module, name, method) {
                return None;
            }
            let body = db.lowered_body(f.body(db).ok()??, LoweringStage::Monomorphized).ok()?;
            if body.blocks.len() != 1 {
                return None;
            }
            let block = &body.blocks[BlockId::root()];
            let [Statement::Call(inner), rest @ ..] = block.statements.as_slice() else {
                return None;
            };
            let BlockEnd::Return(ret, _) = &block.end else { return None };
            if !plain(inner)
                || !inner.inputs.iter().map(|x| x.var_id).eq(body.parameters.iter().copied())
            {
                return None;
            }
            let [a, b] = ret.as_slice() else { return None };
            match (index, rest) {
                (0, []) if inner.outputs.as_slice() == [a.var_id, b.var_id] => (),
                (1, [Statement::StructConstruct(unit)])
                    if inner.outputs.as_slice() == [a.var_id]
                        && unit.inputs.is_empty()
                        && unit.output == b.var_id => {}
                _ => return None,
            }
            f = inner.function;
        }
    } else if call.outputs.len() != 1 {
        return None;
    }
    if canonical(db, f)? != kind {
        return None;
    }
    wrapper(db, f, kind)?;
    Some(f)
}

fn zero<'db>(
    db: &'db dyn Database,
    stmt: &Statement<'db>,
    id: VariableId,
) -> Option<ConstValueId<'db>> {
    let Statement::Const(c) = stmt else { return None };
    let ConstValue::Struct(xs, ty) = c.value.long(db) else { return None };
    (!c.boxed
        && c.output == id
        && *ty == db.core_info().u256
        && xs.len() == 2
        && xs.iter().all(|x| x.to_int(db).is_some_and(Zero::is_zero)))
    .then_some(c.value)
}

/// No hidden callers. Require one generated unit and exactly one external
/// entry into it. The only other edge must be its own direct tail call.
fn entry<'db>(
    db: &'db dyn Database,
    main: &Lowered<'db>,
) -> Option<(BlockId, usize, ConcreteFunctionWithBodyId<'db>, ConstValueId<'db>)> {
    let mut entry = None;
    for (b, block) in main.blocks.iter() {
        for (i, s) in block.statements.iter().enumerate() {
            let Statement::Call(call) = s else { continue };
            if !matches!(
                call.function.long(db),
                FunctionLongId::Generated(GeneratedFunction {
                    key: GeneratedFunctionKey::Loop(_),
                    ..
                })
            ) {
                continue;
            }
            let [_, opening, spent] = call.inputs.as_slice() else { return None };
            if entry.is_some()
                || !plain(call)
                || call.outputs.len() != 4
                || opening.var_id == spent.var_id
                || main.variables[opening.var_id].ty != db.core_info().u256
            {
                return None;
            }
            let value = block.statements[..i].iter().find_map(|s| zero(db, s, spent.var_id))?;
            entry = Some((b, i, call.function.body(db).ok()??, value));
        }
    }
    entry
}

fn rewrite_loop<'db>(
    db: &'db dyn Database,
    id: ConcreteFunctionWithBodyId<'db>,
    body: &mut Lowered<'db>,
    initial_credit: ConstValueId<'db>,
) -> Option<FunctionId<'db>> {
    if body.blocks.len() != 3 || body.variables.iter().any(|(_, v)| v.info.droppable.is_err()) {
        return None;
    }
    let &[iter, balance, spent] = body.parameters.as_slice() else { return None };
    if [balance, spent].iter().any(|&x| body.variables[x].ty != db.core_info().u256) {
        return None;
    }
    let root = &body.blocks[BlockId::root()];
    let [Statement::Call(next)] = root.statements.as_slice() else { return None };
    let BlockEnd::Match { info: MatchInfo::Enum(branch) } = &root.end else { return None };
    let [some, none] = branch.arms.as_slice() else { return None };
    let [snapshot] = some.var_ids.as_slice() else { return None };
    let &[rest, tag] = next.outputs.as_slice() else { return None };
    if !plain(next)
        || next.inputs.len() != 1
        || next.inputs[0].var_id != iter
        || tag != branch.input.var_id
        || some.block_id == none.block_id
        || !implementation(
            db,
            next.function,
            ModuleHelper::core(db).submodule("array"),
            "SpanIterator",
            "next",
        )
    {
        return None;
    }
    let empty = none.block_id;
    let exit = &body.blocks[empty];
    let [Statement::StructConstruct(unit)] = exit.statements.as_slice() else { return None };
    let BlockEnd::Return(ret, _) = &exit.end else { return None };
    if !unit.inputs.is_empty()
        || !ret.iter().map(|v| v.var_id).eq([rest, balance, spent, unit.output])
    {
        return None;
    }

    let b = some.block_id;
    let block = &body.blocks[b];
    let [
        Statement::Desnap(read),
        cast @ ..,
        Statement::Call(debit),
        Statement::Call(credit),
        Statement::Call(tail),
    ] = block.statements.as_slice()
    else {
        return None;
    };
    let BlockEnd::Return(ret, _) = &block.end else { return None };
    if read.input.var_id != *snapshot
        || !plain(debit)
        || !plain(credit)
        || !plain(tail)
        || tail.function != id.function_id(db).ok()?
        || !ret.iter().map(|v| v.var_id).eq(tail.outputs.iter().copied())
    {
        return None;
    }
    let amount = match cast {
        [] if body.variables[read.output].ty == db.core_info().u256 => read.output,
        [Statement::Call(convert)]
            if narrow::conversion(db, body, convert)?.var_id == read.output =>
        {
            convert.outputs[0]
        }
        _ => return None,
    };
    let original = operator(db, debit, Kind::Debit)?;
    operator(db, credit, Kind::Sum)?;
    if !debit.inputs.iter().map(|v| v.var_id).eq([balance, amount])
        || !credit.inputs.iter().map(|v| v.var_id).eq([spent, amount])
        || !tail.inputs.iter().map(|v| v.var_id).eq([rest, debit.outputs[0], credit.outputs[0]])
    {
        return None;
    }
    let before = credit.inputs[0];
    let statements = &mut body.blocks[b].statements;
    statements.remove(statements.len() - 2);
    let Statement::Call(tail) = statements.last_mut()? else { return None };
    tail.inputs[2] = before;
    // This private result is unused by the caller. Recreate its initial
    // value at the exit to let trim_unused_params remove both carried
    // limbs of the dead accumulator from every recursive call.
    let zero = body.variables.alloc(body.variables[spent].clone());
    let exit = &mut body.blocks[empty];
    exit.statements.push(Statement::Const(StatementConst::new_flat(initial_credit, zero)));
    let BlockEnd::Return(ret, _) = &mut exit.end else { return None };
    ret[2].var_id = zero;
    Some(original)
}

/// The pair is validated atomically. A rejected match leaves both units
/// unchanged, including when a specialization inlines either callee.
#[salsa::tracked(returns(ref))]
fn proposed<'db>(
    db: &'db dyn Database,
    id: ConcreteFunctionWithBodyId<'db>,
) -> Option<(Lowered<'db>, Lowered<'db>)> {
    let ConcreteFunctionWithBodyLongId::Generated(GeneratedFunction {
        parent,
        key: GeneratedFunctionKey::Loop(_),
    }) = id.long(db)
    else {
        return None;
    };
    let parent = ConcreteFunctionWithBodyId::from_semantic(db, *parent);
    let raw = db
        .priv_function_with_body_multi_lowering(parent.generic(db)?.base_semantic_function(db))
        .ok()?;
    if raw.generated_lowerings.len() != 1 {
        return None;
    }
    let main = db.lowered_body(parent, LoweringStage::Monomorphized).ok()?;
    let (b, i, generated, initial_credit) = entry(db, main)?;
    if generated != id {
        return None;
    }
    let mut body = db.lowered_body(id, LoweringStage::Monomorphized).ok()?.clone();
    let debit = rewrite_loop(db, id, &mut body, initial_credit)?;
    let mut caller = main.clone();
    let statements = &mut caller.blocks[b].statements;
    let Statement::Call(call) = &mut statements[i] else { return None };
    let spent = call.outputs[2];
    let location = call.location;
    let balance = VarUsage { var_id: call.outputs[1], location };
    let opening = call.inputs[1];
    let unused = caller.variables[spent].clone();
    call.outputs[2] = caller.variables.alloc(unused);
    statements.insert(
        i + 1,
        Statement::Call(StatementCall {
            function: debit,
            inputs: vec![opening, balance],
            outputs: vec![spent],
            location,
            with_coupon: false,
            is_specialization_base_call: false,
        }),
    );
    validate(&caller).ok()?;
    validate(&body).ok()?;
    Some((caller, body))
}

pub(crate) fn fold<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) {
    if db.optimizations().skip_const_folding() {
        return;
    }
    match f.long(db) {
        ConcreteFunctionWithBodyLongId::Semantic(_) => {
            if let Some((_, _, id, _)) = entry(db, lowered)
                && id.base_semantic_function(db) == f.base_semantic_function(db)
                && let Some((main, _)) = proposed(db, id)
            {
                *lowered = main.clone();
            }
        }
        ConcreteFunctionWithBodyLongId::Generated(GeneratedFunction {
            key: GeneratedFunctionKey::Loop(_),
            ..
        }) => {
            if lowered.parameters.len() == 3
                && lowered.variables[lowered.parameters[1]].ty == db.core_info().u256
                && let Some((_, body)) = proposed(db, f)
            {
                *lowered = body.clone();
            }
        }
        _ => (),
    }
}
