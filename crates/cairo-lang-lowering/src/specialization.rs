use cairo_lang_debug::DebugWithDb;
use cairo_lang_diagnostics::Maybe;
use cairo_lang_proc_macros::HeapSize;
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValueId;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_semantic::items::structure::StructSemantic;
use cairo_lang_semantic::types::{TypeSizeInformation, TypesSemantic};
use cairo_lang_semantic::{ConcreteTypeId, ConcreteVariant, GenericArgumentId, TypeId, TypeLongId};
use cairo_lang_utils::{Intern, extract_matches};
use itertools::{Itertools, chain, zip_eq};
use salsa::Database;

use crate::blocks::BlocksBuilder;
use crate::db::LoweringGroup;
use crate::ids::{self, LocationId, SemanticFunctionIdEx, SpecializedFunctionId};
use crate::lower::context::{VarRequest, VariableAllocator};
use crate::objects::StatementEnumConstruct as StatementEnumConstructObj;
use crate::{
    Block, BlockEnd, Lowered, LoweringStage, Statement, StatementCall, StatementConst,
    StatementSnapshot, StatementStructConstruct, VarUsage, VariableId,
};

/// How to reconstruct one original argument in a specialized function.
#[derive(Clone, Debug, Hash, PartialEq, Eq, salsa::SalsaValue, HeapSize)]
pub enum SpecializationArg<'db> {
    Const {
        value: ConstValueId<'db>,
        boxed: bool,
    },
    Snapshot(Box<SpecializationArg<'db>>),
    Array(TypeId<'db>, Vec<SpecializationArg<'db>>),
    /// Represents struct, tuple, or fixed-size array.
    Struct(Vec<SpecializationArg<'db>>),
    Enum {
        variant: ConcreteVariant<'db>,
        payload: Box<SpecializationArg<'db>>,
    },
    /// Accept a narrower unsigned parameter and reconstruct the base type
    /// using a lossless upcast. May also appear inside a product layout.
    Widen(TypeId<'db>),
    NotSpecialized,
}

impl<'db> SpecializationArg<'db> {
    /// A name that distinct args do not share, unlike the debug name, which leaves out the types.
    pub fn key_name(&self, db: &'db dyn Database) -> String {
        match self {
            SpecializationArg::Const { value, boxed } => {
                format!("{}{}", value.key_name(db), if *boxed { ".into_box()" } else { "" })
            }
            SpecializationArg::Snapshot(inner) => format!("@{}", inner.key_name(db)),
            SpecializationArg::Struct(args) => {
                format!("{{ {} }}", args.iter().format_with(", ", |arg, f| f(&arg.key_name(db))))
            }
            SpecializationArg::Array(ty, values) => format!(
                "array::<{}>![{}]",
                ty.key_name(db),
                values.iter().format_with(", ", |value, f| f(&value.key_name(db)))
            ),
            SpecializationArg::Enum { variant, payload } => {
                format!("{}({})", variant.key_name(db), payload.key_name(db))
            }
            SpecializationArg::Widen(ty) => format!("widen::<{}>", ty.key_name(db)),
            SpecializationArg::NotSpecialized => "NotSpecialized".to_string(),
        }
    }
}
impl<'a> DebugWithDb<'a> for SpecializationArg<'a> {
    type Db = dyn Database;
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>, db: &'a dyn Database) -> std::fmt::Result {
        match self {
            SpecializationArg::Const { value, boxed } => {
                write!(f, "{:?}", value.debug(db))?;
                if *boxed {
                    write!(f, ".into_box()")?;
                }
                Ok(())
            }
            SpecializationArg::Snapshot(inner) => write!(f, "@{:?}", inner.debug(db)),
            SpecializationArg::Struct(args) => {
                write!(f, "{{")?;
                let mut inner = args.iter().peekable();
                while let Some(value) = inner.next() {
                    write!(f, " ")?;
                    value.fmt(f, db)?;

                    if inner.peek().is_some() {
                        write!(f, ",")?;
                    } else {
                        write!(f, " ")?;
                    }
                }
                write!(f, "}}")
            }
            SpecializationArg::Array(_ty, values) => {
                write!(f, "array![")?;
                let mut first = true;
                for value in values {
                    if !first {
                        write!(f, ", ")?;
                    } else {
                        first = false;
                    }
                    write!(f, "{:?}", value.debug(db))?;
                }
                write!(f, "]")
            }
            SpecializationArg::Enum { variant, payload } => {
                write!(f, "{:?}(", variant.debug(db))?;
                payload.fmt(f, db)?;
                write!(f, ")")
            }
            SpecializationArg::Widen(ty) => write!(f, "widen::<{:?}>", ty.debug(db)),
            SpecializationArg::NotSpecialized => write!(f, "NotSpecialized"),
        }
    }
}

/// The state of the specialization arg building process.
/// currently only structs require an additional build step.
enum SpecializationArgBuildingState<'db, 'a> {
    Initial(&'a SpecializationArg<'db>),
    TakeSnapshot(VariableId),
    BuildStruct(Vec<VariableId>),
    PushBackArray { in_array: VariableId, value: VariableId },
    BuildEnum { variant: ConcreteVariant<'db>, payload: VariableId },
}

/// Returns the lowering of a specialized function.
pub fn specialized_function_lowered<'db>(
    db: &'db dyn Database,
    specialized_id: SpecializedFunctionId<'db>,
) -> Maybe<Lowered<'db>> {
    let specialized = specialized_id.long(db);
    let base = db.lowered_body(specialized.base, LoweringStage::Monomorphized)?;
    let base_semantic = specialized.base.base_semantic_function(db);

    let array_module = ModuleHelper::core(db).submodule("array");
    let array_new_fn = GenericFunctionId::Extern(array_module.extern_function_id("array_new"));
    let array_append = GenericFunctionId::Extern(array_module.extern_function_id("array_append"));

    let mut variables =
        VariableAllocator::new(db, base_semantic.function_with_body_id(db), Default::default())?;
    let mut statements = vec![];
    let mut parameters = vec![];
    let mut inputs = vec![];
    let mut stack = vec![];

    let location = LocationId::from_stable_location(
        db,
        specialized.base.base_semantic_function(db).stable_location(db),
    );

    for (param, arg) in zip_eq(&base.parameters, specialized.args.iter()) {
        let var_id = variables.variables.alloc(base.variables[*param].clone());
        inputs.push(VarUsage { var_id, location });
        if SpecializationArg::NotSpecialized == *arg {
            parameters.push(var_id);
            continue;
        }
        stack.push((var_id, SpecializationArgBuildingState::Initial(arg)));
        while let Some((var_id, state)) = stack.pop() {
            match state {
                SpecializationArgBuildingState::Initial(c) => match c {
                    SpecializationArg::Widen(ty) => {
                        let input = variables.new_var(VarRequest { ty: *ty, location });
                        parameters.push(input);
                        let args =
                            [*ty, variables[var_id].ty].map(GenericArgumentId::Type).to_vec();
                        statements.push(Statement::Call(StatementCall {
                            function: db.core_info().upcast_fn.concretize(db, args).lowered(db),
                            inputs: vec![VarUsage { var_id: input, location }],
                            outputs: vec![var_id],
                            location,
                            with_coupon: false,
                            is_specialization_base_call: false,
                        }));
                    }
                    SpecializationArg::Const { value, boxed } => {
                        if db.type_size_info(variables[var_id].ty)?
                            == TypeSizeInformation::ZeroSized
                        {
                            assert!(
                                !boxed,
                                "Zero sized specialization arguments should only be part of \
                                 consts and therefore cannot be boxed"
                            );
                            statements.push(Statement::StructConstruct(StatementStructConstruct {
                                inputs: vec![],
                                output: var_id,
                            }));
                        } else {
                            statements.push(Statement::Const(StatementConst::new(
                                *value, var_id, *boxed,
                            )));
                        }
                    }
                    SpecializationArg::Snapshot(inner) => {
                        let snap_ty = variables.variables[var_id].ty;
                        let denapped_ty = *extract_matches!(snap_ty.long(db), TypeLongId::Snapshot);
                        let desnapped_var =
                            variables.new_var(VarRequest { ty: denapped_ty, location });
                        stack.push((
                            var_id,
                            SpecializationArgBuildingState::TakeSnapshot(desnapped_var),
                        ));
                        stack.push((
                            desnapped_var,
                            SpecializationArgBuildingState::Initial(inner.as_ref()),
                        ));
                    }
                    SpecializationArg::Array(ty, values) => {
                        let mut arr_var = var_id;
                        for value in values.iter().rev() {
                            let in_arr_var =
                                variables.variables.alloc(variables.variables[var_id].clone());
                            let value_var = variables.new_var(VarRequest { ty: *ty, location });
                            stack.push((
                                arr_var,
                                SpecializationArgBuildingState::PushBackArray {
                                    in_array: in_arr_var,
                                    value: value_var,
                                },
                            ));
                            stack.push((value_var, SpecializationArgBuildingState::Initial(value)));
                            arr_var = in_arr_var;
                        }
                        statements.push(Statement::Call(StatementCall {
                            function: array_new_fn
                                .concretize(db, vec![GenericArgumentId::Type(*ty)])
                                .lowered(db),
                            inputs: vec![],
                            with_coupon: false,
                            outputs: vec![arr_var],
                            location: variables[var_id].location,
                            is_specialization_base_call: false,
                        }));
                    }
                    SpecializationArg::Struct(args) => {
                        let var_ty = variables[var_id].ty;
                        let location = variables[var_id].location;

                        // Get element types based on the actual type.
                        let mut var_for_ty = |ty| variables.new_var(VarRequest { ty, location });
                        let var_ids = match var_ty.long(db) {
                            TypeLongId::Concrete(ConcreteTypeId::Struct(concrete_struct)) => {
                                let members = db.concrete_struct_members(*concrete_struct)?;
                                members.values().map(|member| var_for_ty(member.ty)).collect_vec()
                            }
                            TypeLongId::Tuple(element_types) => {
                                element_types.iter().cloned().map(var_for_ty).collect_vec()
                            }
                            TypeLongId::FixedSizeArray { type_id, .. } => {
                                itertools::repeat_n(*type_id, args.len())
                                    .map(var_for_ty)
                                    .collect_vec()
                            }
                            _ => unreachable!("Expected a struct, tuple, or fixed-size array type"),
                        };

                        stack.push((
                            var_id,
                            SpecializationArgBuildingState::BuildStruct(var_ids.clone()),
                        ));

                        for (var_id, arg) in zip_eq(var_ids.iter().rev(), args.iter().rev()) {
                            stack.push((*var_id, SpecializationArgBuildingState::Initial(arg)));
                        }
                    }
                    SpecializationArg::Enum { variant, payload } => {
                        let location = variables[var_id].location;
                        let payload_var =
                            variables.new_var(VarRequest { ty: variant.ty, location });
                        stack.push((
                            var_id,
                            SpecializationArgBuildingState::BuildEnum {
                                variant: *variant,
                                payload: payload_var,
                            },
                        ));
                        stack.push((
                            payload_var,
                            SpecializationArgBuildingState::Initial(payload.as_ref()),
                        ));
                    }
                    SpecializationArg::NotSpecialized => {
                        parameters.push(var_id);
                    }
                },
                SpecializationArgBuildingState::TakeSnapshot(desnapped_var) => {
                    let ignored = variables.variables.alloc(variables[desnapped_var].clone());
                    statements.push(Statement::Snapshot(StatementSnapshot::new(
                        VarUsage { var_id: desnapped_var, location },
                        ignored,
                        var_id,
                    )));
                }
                SpecializationArgBuildingState::PushBackArray { in_array, value } => {
                    statements.push(Statement::Call(StatementCall {
                        function: array_append
                            .concretize(
                                db,
                                vec![GenericArgumentId::Type(variables.variables[value].ty)],
                            )
                            .lowered(db),
                        inputs: vec![
                            VarUsage { var_id: in_array, location },
                            VarUsage { var_id: value, location },
                        ],
                        with_coupon: false,
                        outputs: vec![var_id],
                        location,
                        is_specialization_base_call: false,
                    }));
                }
                SpecializationArgBuildingState::BuildStruct(ids) => {
                    statements.push(Statement::StructConstruct(StatementStructConstruct {
                        inputs: ids
                            .iter()
                            .map(|id| VarUsage { var_id: *id, location: variables[*id].location })
                            .collect(),
                        output: var_id,
                    }));
                }
                SpecializationArgBuildingState::BuildEnum { variant, payload } => {
                    statements.push(Statement::EnumConstruct(StatementEnumConstructObj {
                        variant,
                        input: VarUsage { var_id: payload, location: variables[payload].location },
                        output: var_id,
                    }));
                }
            }
        }
    }

    let outputs: Vec<VariableId> =
        chain!(base.signature.extra_rets.iter().copied(), [base.signature.return_type])
            .map(|ty| variables.new_var(VarRequest { ty, location }))
            .collect_vec();
    let mut block_builder = BlocksBuilder::new();
    let ret_usage =
        outputs.iter().map(|var_id| VarUsage { var_id: *var_id, location }).collect_vec();
    statements.push(Statement::Call(StatementCall {
        function: specialized.base.function_id(db)?,
        with_coupon: false,
        inputs,
        outputs,
        location,
        is_specialization_base_call: true,
    }));
    block_builder.alloc(Block { statements, end: BlockEnd::Return(ret_usage, location) });
    let concrete_id = ids::ConcreteFunctionWithBodyLongId::Specialized(specialized_id).intern(db);
    Ok(Lowered {
        signature: concrete_id.signature(db, LoweringStage::Monomorphized)?.clone(),
        variables: variables.variables,
        blocks: block_builder.build().unwrap(),
        parameters,
        diagnostics: Default::default(),
    })
}

/// Query implementation of [LoweringGroup::priv_should_specialize].
#[salsa::tracked(returns(copy))]
pub fn priv_should_specialize<'db>(
    db: &'db dyn Database,
    function_id: ids::ConcreteFunctionWithBodyId<'db>,
) -> Maybe<bool> {
    let ids::ConcreteFunctionWithBodyLongId::Specialized(specialized) = function_id.long(db) else {
        panic!("Expected a specialized function");
    };

    let base = specialized.long(db).base;
    let original = db.estimate_size(base)?;
    let candidate = db.estimate_size(function_id)?;
    if original.saturating_mul(8) <= candidate.saturating_mul(10) {
        // Account for a removed call to an existing generated loop when
        // the consumer was inlined to borrow an immutable span directly.
        let budget = crate::inline::DEFAULT_INLINE_SMALL_FUNCTIONS_THRESHOLD as isize;
        if !matches!(base.long(db), ids::ConcreteFunctionWithBodyLongId::Semantic(_))
            || candidate.saturating_sub(budget).saturating_mul(10) >= original.saturating_mul(8)
            || crate::optimizations::const_folding::span_copy::moved_weight(db, function_id)
                .is_none_or(|moved| {
                    candidate.saturating_sub(moved).saturating_mul(10) >= original.saturating_mul(8)
                })
        {
            return Ok(false);
        }
    }
    // An empty initial accumulator is transient. Pairing can make a
    // single first trip look smaller than the paired base, even though
    // the specialized entry then calls the original loop unchanged.
    let generated_loop = matches!(
        base.long(db),
        ids::ConcreteFunctionWithBodyLongId::Generated(ids::GeneratedFunction {
            key: ids::GeneratedFunctionKey::Loop(_),
            ..
        })
    );
    if generated_loop
        && specialized
            .long(db)
            .args
            .iter()
            .any(|arg| matches!(arg, SpecializationArg::Array(_, values) if values.is_empty()))
        && crate::optimizations::unroll::append_cursor(
            db,
            base,
            db.lowered_body(base, LoweringStage::PostBaseline)?,
        )
    {
        let entry = db.lowered_body(function_id, LoweringStage::Final)?;
        for stmt in entry.blocks.iter().flat_map(|(_, b)| &b.statements) {
            let Statement::Call(call) = stmt else { continue };
            let Some(target) = call.function.body(db)? else { continue };
            if target != function_id
                && (target == base
                    || matches!(target.long(db), ids::ConcreteFunctionWithBodyLongId::Specialized(s) if s.long(db).base == base))
            {
                return Ok(false);
            }
        }
    }
    // A split tail can make the first constant iteration look relatively
    // cheap while still retaining the entire dynamic loop. Do not add a
    // large entry-only copy with multiple direct transfers back to it.
    // Both bodies remain live in this case. Use the smaller inlining
    // budget for a copy that cannot replace its original.
    if candidate >= (crate::inline::DEFAULT_INLINE_SMALL_FUNCTIONS_THRESHOLD / 2) as isize
        && generated_loop
    {
        let body = db.lowered_body(function_id, LoweringStage::Final)?;
        let mut exits = 0;
        for (_, b) in body.blocks.iter() {
            for stmt in &b.statements {
                let Statement::Call(call) = stmt else { continue };
                let target = call.function.body(db)?;
                if target == Some(function_id) {
                    return Ok(true);
                }
                if target == Some(base) {
                    exits += 1;
                }
            }
        }
        if exits >= 2 {
            return Ok(false);
        }
    }
    Ok(true)
}
