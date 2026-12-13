//! The core i128 multiply is implemented by signed magnitude conversion,
//! a u128 wide product, a high-limb test, then a sign-dependent narrowing.
//! Only invoke the shortcut for the canonical operator with a proven bound
//! and a single-use panic envelope. Keep all other calls and projections.
use cairo_lang_defs::ids::ModuleItemId;
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{CorelibSemantic, get_core_enum_concrete_variant, get_panic_ty};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::functions::{GenericFunctionId, ImplGenericFunctionId};
use cairo_lang_semantic::items::imp::ImplLongId;
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeLongId};
use cairo_lang_utils::Intern;
use salsa::Database;

use super::{ConstFoldingContext, Operation, merge, signed};
use crate::analysis::UseLocation;
use crate::analysis::use_sites::UseSites;
use crate::blocks::Blocks;
use crate::ids::FunctionLongId;
use crate::{
    Block, BlockEnd, BlockId, Lowered, MatchInfo, Statement, StatementCall, StatementEnumConstruct,
    StatementStructConstruct, VarUsage, Variable, VariableId,
};

fn candidate<'a, 'db>(
    db: &'db dyn Database,
    block: &'a Block<'db>,
) -> Option<&'a StatementCall<'db>> {
    let output = match &block.end {
        BlockEnd::Match { info: MatchInfo::Enum(end) } => end.input.var_id,
        BlockEnd::Return(values, _) => {
            let [value] = values.as_slice() else { return None };
            value.var_id
        }
        _ => return None,
    };
    let Statement::Call(c) = block.statements.last()? else { return None };
    if c.with_coupon
        || c.is_specialization_base_call
        || c.inputs.len() != 2
        || c.outputs.as_slice() != [output]
    {
        return None;
    }
    let FunctionLongId::Semantic(id) = c.function.long(db) else { return None };
    let concrete = id.get_concrete(db);
    let GenericFunctionId::Impl(ImplGenericFunctionId { impl_id, function }) =
        concrete.generic_function
    else {
        return None;
    };
    if function != db.core_info().mul_fn || !concrete.generic_args.is_empty() {
        return None;
    }
    let ImplLongId::Concrete(imp) = impl_id.long(db) else { return None };
    let module = ModuleHelper::core(db).submodule("integer");
    let Some(ModuleItemId::Impl(expected)) =
        db.module_item_by_name(module.id, SmolStrId::from(db, "I128Mul")).ok()?
    else {
        return None;
    };
    (imp.impl_def_id(db) == expected && imp.long(db).generic_args.is_empty()).then_some(c)
}

pub(super) fn uses(db: &dyn Database, lower: &Lowered<'_>) -> Option<UseSites> {
    lower.blocks.iter().any(|(_, b)| candidate(db, b).is_some()).then(|| UseSites::analyze(lower))
}

enum Continuation {
    Project { next: BlockId, dest: BlockId, pos: usize, output: VariableId },
    Return,
}

/// Require either the original return slot or the exact projection used
/// on success. Compute the plan before writing any new statements.
fn continuation<'db>(
    ctx: &ConstFoldingContext<'db, '_>,
    blocks: &Blocks<'db>,
    current: BlockId,
    uses: &UseSites,
    call: &StatementCall<'db>,
) -> Option<Continuation> {
    let db = ctx.db;
    let ty = db.core_info().i128;
    let inner = TypeLongId::Tuple(vec![ty]).intern(db);
    let result = call.outputs[0];
    if uses.use_count(result) != 1
        || ctx.variables[result].ty != get_panic_ty(db, inner)
        || call.inputs.iter().any(|x| ctx.variables[x.var_id].ty != ty)
    {
        return None;
    }
    let end = match &blocks[current].end {
        BlockEnd::Return(..) => return Some(Continuation::Return),
        BlockEnd::Match { info: MatchInfo::Enum(end) } => end,
        _ => return None,
    };
    let [ok, err] = end.arms.as_slice() else { return None };
    let [tuple] = ok.var_ids.as_slice() else { return None };
    let variant = |name| {
        MatchArmSelector::VariantId(get_core_enum_concrete_variant(
            db,
            SmolStrId::from(db, "PanicResult"),
            vec![GenericArgumentId::Type(inner)],
            SmolStrId::from(db, name),
        ))
    };
    if uses.use_count(*tuple) != 1
        || ctx.variables[*tuple].ty != inner
        || ok.arm_selector != variant("Ok")
        || err.arm_selector != variant("Err")
        || ok.block_id.0 <= current.0
    {
        return None;
    }
    // Reordering may sink the projection past other multiplications.
    // Its block is still untouched because we visit in topological order.
    let (UseLocation::Statement((dest, pos)), 1) = uses.use_locs(*tuple).next()? else {
        return None;
    };
    if dest.0 < ok.block_id.0 {
        return None;
    }
    let Statement::StructDestructure(project) = blocks[dest].statements.get(pos)? else {
        return None;
    };
    let &[output] = project.outputs.as_slice() else { return None };
    if project.input.var_id != *tuple || ctx.variables[output].ty != ty {
        return None;
    }
    Some(Continuation::Project { next: ok.block_id, dest, pos, output })
}

pub(super) fn reduce<'db>(
    ctx: &mut ConstFoldingContext<'db, '_>,
    facts: &mut signed::Witnesses<'db>,
    blocks: &mut Blocks<'db>,
    current: BlockId,
    uses: &UseSites,
) -> Option<()> {
    let db = ctx.db;
    let ty = db.core_info().i128;
    let call = candidate(db, &blocks[current])?;
    let plan = continuation(ctx, blocks, current, uses, call)?;
    let mut replacement = Vec::new();
    let (source, range) = facts.emit(
        ctx,
        [call.inputs[0], call.inputs[1]],
        signed::primitive(ctx, ty)?,
        Operation::Mul,
        call.location,
        &mut replacement,
    )?;
    match plan {
        Continuation::Project { next, dest, pos, output } => {
            blocks[dest].statements[pos] = merge::upcast(ctx, source, ty, output);
            facts.record(output, source, range);
            blocks[current].end = BlockEnd::Goto(next, Default::default());
        }
        Continuation::Return => {
            // Rebuild exactly the panic envelope that the original call
            // would have returned. No new match, unreachable panic, or
            // signature change is needed at this boundary.
            let location = call.location;
            let inner = TypeLongId::Tuple(vec![ty]).intern(db);
            let variant = get_core_enum_concrete_variant(
                db,
                SmolStrId::from(db, "PanicResult"),
                vec![GenericArgumentId::Type(inner)],
                SmolStrId::from(db, "Ok"),
            );
            let mut fresh = |t| VarUsage {
                var_id: ctx.variables.alloc(Variable::with_default_context(db, t, location)),
                location,
            };
            let value = fresh(ty);
            let tuple = fresh(inner);
            replacement.push(merge::upcast(ctx, source, ty, value.var_id));
            replacement.push(Statement::StructConstruct(StatementStructConstruct {
                inputs: vec![value],
                output: tuple.var_id,
            }));
            replacement.push(Statement::EnumConstruct(StatementEnumConstruct {
                variant,
                input: tuple,
                output: call.outputs[0],
            }));
        }
    }
    let block = &mut blocks[current];
    block.statements.pop();
    block.statements.extend(replacement);
    Some(())
}
