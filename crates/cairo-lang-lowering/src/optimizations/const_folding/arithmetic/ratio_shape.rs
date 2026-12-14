//! Describe a ratio from the resolved, monomorphized body. No helper
//! names, source spelling or parameter names are part of the contract.
//! Traverse every instruction on the proven-success path. Even a single
//! extra statement, projection or changed argument invalidates a match.
use cairo_lang_defs::ids::{ModuleItemId, NamedLanguageElementId};
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{self, CorelibSemantic};
use cairo_lang_semantic::items::functions::{GenericFunctionId, ImplGenericFunctionId};
use cairo_lang_semantic::items::imp::ImplLongId;
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeId, TypeLongId};
use cairo_lang_utils::Intern;
use salsa::Database;

use super::Rounding;
use crate::db::LoweringGroup;
use crate::ids::{FunctionId, FunctionLongId, SemanticFunctionIdEx};
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, LoweringStage, MatchInfo, Statement, StatementCall, VariableId,
};

pub(super) fn core_method<'db>(
    db: &'db dyn Database,
    f: FunctionId<'db>,
    imp: &str,
    method: &str,
) -> Option<()> {
    let FunctionLongId::Semantic(id) = f.long(db) else { return None };
    let concrete = id.get_concrete(db);
    let GenericFunctionId::Impl(ImplGenericFunctionId { impl_id, function }) =
        concrete.generic_function
    else {
        return None;
    };
    if !concrete.generic_args.is_empty() || function.name(db) != SmolStrId::from(db, method) {
        return None;
    }
    let ImplLongId::Concrete(implementation) = impl_id.long(db) else { return None };
    let path: &[&str] = match imp {
        "WideMulU128" => &["num", "traits", "ops", "widemul"],
        "DivImpl" => &["integer", "by_div_rem"],
        _ => &["integer"],
    };
    let mut module = db.core_module();
    for name in path {
        module = corelib::get_submodule(db, module, SmolStrId::from(db, *name))?;
    }
    let expected = |module, name| db.module_item_by_name(module, SmolStrId::from(db, name)).ok()?;
    if expected(module, imp)? != ModuleItemId::Impl(implementation.impl_def_id(db)) {
        return None;
    }
    let args = &implementation.long(db).generic_args;
    if imp != "DivImpl" {
        return args.is_empty().then_some(());
    }
    // DivImpl is generic over the arithmetic and conversion themselves.
    // The Drop argument is a marker without a method.
    let [GenericArgumentId::Type(word), rem, nz, GenericArgumentId::Impl(_)] = args.as_slice()
    else {
        return None;
    };
    if *word != db.core_info().u256 || function != db.core_info().div_fn {
        return None;
    }
    let module = corelib::get_submodule(db, db.core_module(), SmolStrId::from(db, "integer"))?;
    for (arg, name) in [(rem, "U256DivRem"), (nz, "U256TryIntoNonZero")] {
        let GenericArgumentId::Impl(id) = arg else { return None };
        let ImplLongId::Concrete(imp) = id.long(db) else { return None };
        if !imp.long(db).generic_args.is_empty()
            || expected(module, name)? != ModuleItemId::Impl(imp.impl_def_id(db))
        {
            return None;
        }
    }
    Some(())
}

fn body<'db>(db: &'db dyn Database, f: FunctionId<'db>) -> Option<Lowered<'db>> {
    let mut body =
        db.lowered_body(f.body(db).ok()??, LoweringStage::PreOptimizations).ok()?.clone();
    if body.blocks.is_empty() {
        return None;
    }
    reorganize_blocks(&mut body);
    Some(body)
}

/// Reject anything except a single actual upcast. Caller-side calls are
/// retained, even when their source is the new narrower price operand.
pub(super) fn widen<'db>(
    db: &'db dyn Database,
    f: FunctionId<'db>,
    from: TypeId<'db>,
) -> Option<()> {
    let args = [from, db.core_info().u128].map(GenericArgumentId::Type).to_vec();
    let cast = db.core_info().upcast_fn.concretize(db, args).lowered(db);
    if f == cast {
        return Some(());
    }
    let body = body(db, f)?;
    let [x] = body.parameters.as_slice() else { return None };
    let root = &body.blocks[BlockId::root()];
    let [Statement::Call(call)] = root.statements.as_slice() else { return None };
    let BlockEnd::Return(ret, _) = &root.end else { return None };
    (call.function == cast && ret.len() == 1 && result(call, &[*x])? == ret[0].var_id).then_some(())
}

pub(super) fn result(call: &StatementCall<'_>, args: &[VariableId]) -> Option<VariableId> {
    let [id] = call.outputs.as_slice() else { return None };
    (!call.with_coupon
        && !call.is_specialization_base_call
        && call.inputs.iter().map(|v| v.var_id).eq(args.iter().copied()))
    .then_some(*id)
}

fn success<'db>(
    db: &'db dyn Database,
    ty: TypeId<'db>,
) -> cairo_lang_semantic::ConcreteVariant<'db> {
    corelib::get_core_enum_concrete_variant(
        db,
        SmolStrId::from(db, "PanicResult"),
        vec![GenericArgumentId::Type(TypeLongId::Tuple(vec![ty]).intern(db))],
        SmolStrId::from(db, "Ok"),
    )
}

pub(super) fn projection<'db>(
    db: &'db dyn Database,
    body: &Lowered<'db>,
    current: BlockId,
    value: VariableId,
    ty: TypeId<'db>,
) -> Option<(BlockId, VariableId, VariableId)> {
    let BlockEnd::Match { info: MatchInfo::Enum(end) } = &body.blocks[current].end else {
        return None;
    };
    let [ok, _] = end.arms.as_slice() else { return None };
    let [tuple] = ok.var_ids.as_slice() else { return None };
    let next = ok.block_id;
    if end.input.var_id != value
        || next.0 <= current.0
        || ok.arm_selector != MatchArmSelector::VariantId(success(db, ty))
    {
        return None;
    }
    let Statement::StructDestructure(project) = body.blocks[next].statements.first()? else {
        return None;
    };
    let [out] = project.outputs.as_slice() else { return None };
    (project.input.var_id == *tuple && body.variables[*out].ty == ty)
        .then_some((next, *tuple, *out))
}

fn returns<'db>(
    db: &'db dyn Database,
    body: &Lowered<'db>,
    block: BlockId,
    tail: &[Statement<'db>],
    result: VariableId,
) -> Option<()> {
    let [Statement::StructConstruct(pack), Statement::EnumConstruct(wrap)] = tail else {
        return None;
    };
    let BlockEnd::Return(ret, _) = &body.blocks[block].end else { return None };
    (pack.inputs.len() == 1
        && pack.inputs[0].var_id == result
        && wrap.input.var_id == pack.output
        && wrap.variant == success(db, body.variables[result].ty)
        && ret.len() == 1
        && ret[0].var_id == wrap.output)
        .then_some(())
}

/// When 0 < d and x+d fits, all three checked calls in (x+d-1)/d
/// succeed. Only then can the error continuations be unreachable.
fn ceiling<'db>(db: &'db dyn Database, f: FunctionId<'db>) -> Option<()> {
    let body = body(db, f)?;
    let [x, d] = body.parameters.as_slice() else { return None };
    let word = db.core_info().u256;
    let root = BlockId::root();
    let [Statement::Call(add)] = body.blocks[root].statements.as_slice() else { return None };
    core_method(db, add.function, "U256Add", "add")?;
    let (a, _, sum) = projection(db, &body, root, result(add, &[*x, *d])?, word)?;
    let [_, Statement::Call(one), Statement::Call(sub)] = body.blocks[a].statements.as_slice()
    else {
        return None;
    };
    core_method(db, one.function, "U256One", "one")?;
    core_method(db, sub.function, "U256Sub", "sub")?;
    let (b, _, numerator) =
        projection(db, &body, a, result(sub, &[sum, result(one, &[])?])?, word)?;
    let [_, Statement::Call(div)] = body.blocks[b].statements.as_slice() else { return None };
    core_method(db, div.function, "DivImpl", "div")?;
    let (c, _, q) = projection(db, &body, b, result(div, &[numerator, *d])?, word)?;
    returns(db, &body, c, &body.blocks[c].statements[1..], q)
}

/// Recognize WideMulU128, unsigned extension of the divisor, direct
/// division or its checked ceiling variant, then TryInto<u128>.
/// Return the checked floor operation when present. A valid ceiling
/// plan has no direct floor divisor check at its caller.
pub(super) fn rounding<'db>(db: &'db dyn Database, f: FunctionId<'db>) -> Option<Rounding<'db>> {
    let body = body(db, f)?;
    let [x, y, d] = body.parameters.as_slice() else { return None };
    let root = BlockId::root();
    let [Statement::Call(product), Statement::Call(extend), Statement::Call(div)] =
        body.blocks[root].statements.as_slice()
    else {
        return None;
    };
    core_method(db, product.function, "WideMulU128", "wide_mul")?;
    core_method(db, extend.function, "U128IntoU256", "into")?;
    let args = [result(product, &[*x, *y])?, result(extend, &[*d])?];
    let rounding = if core_method(db, div.function, "DivImpl", "div").is_some() {
        Rounding::Floor(div.function)
    } else {
        ceiling(db, div.function)?;
        Rounding::Ceiling
    };
    let (next, _, q) = projection(db, &body, root, result(div, &args)?, db.core_info().u256)?;
    let [_, Statement::Call(cast), tail @ ..] = body.blocks[next].statements.as_slice() else {
        return None;
    };
    core_method(db, cast.function, "U256TryIntoU128", "try_into")?;
    returns(db, &body, next, tail, result(cast, &[q])?)?;
    Some(rounding)
}

/// Exact failure packet of the installed DivImpl. The caller has
/// already checked the complete floor-division shape. Require its
/// inner divisor conversion and literal passed to Option::expect.
pub(super) fn zero_message<'db>(
    db: &'db dyn Database,
    f: FunctionId<'db>,
) -> Option<cairo_lang_semantic::items::constant::ConstValueId<'db>> {
    core_method(db, f, "DivImpl", "div")?;
    let division = body(db, f)?;
    let [_, denominator] = division.parameters.as_slice() else { return None };
    let [Statement::Call(convert), Statement::Const(code), Statement::Call(expect)] =
        division.blocks[BlockId::root()].statements.as_slice()
    else {
        return None;
    };
    core_method(db, convert.function, "U256TryIntoNonZero", "try_into")?;
    let input = result(convert, &[*denominator])?;
    result(expect, &[input, code.output])?;
    if code.boxed || division.variables[code.output].ty != db.core_info().felt252 {
        return None;
    }
    let FunctionLongId::Semantic(id) = expect.function.long(db) else { return None };
    let concrete = id.get_concrete(db);
    let GenericFunctionId::Impl(ImplGenericFunctionId { impl_id, function }) =
        concrete.generic_function
    else {
        return None;
    };
    let ImplLongId::Concrete(imp) = impl_id.long(db) else { return None };
    let option = corelib::get_submodule(db, db.core_module(), SmolStrId::from(db, "option"))?;
    let expected =
        db.module_item_by_name(option, SmolStrId::from(db, "OptionTraitImpl")).ok()??;
    (expected == ModuleItemId::Impl(imp.impl_def_id(db))
        && function.name(db) == SmolStrId::from(db, "expect"))
    .then_some(code.value)
}
