use std::cell::RefCell;

use cairo_lang_debug::DebugWithDb;
use cairo_lang_sierra::ids::{ConcreteLibfuncId, ConcreteTypeId, FunctionId};
use cairo_lang_sierra::program;
use cairo_lang_utils::extract_matches;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use crate::db::{SierraGenGroup, SierraGeneratorTypeLongId};
use crate::pre_sierra::{self, PushValue};

pub trait SierraIdReplacer {
    /// Returns a new program where all the ids are replaced.
    fn apply(
        &self,
        program: &cairo_lang_sierra::program::Program,
    ) -> cairo_lang_sierra::program::Program {
        let mut program = program.clone();
        for statement in &mut program.statements {
            if let cairo_lang_sierra::program::GenStatement::Invocation(p) = statement {
                p.libfunc_id = self.replace_libfunc_id(&p.libfunc_id);
            }
        }
        for type_declaration in &mut program.type_declarations {
            type_declaration.id = self.replace_type_id(&type_declaration.id);
            self.replace_generic_args(&mut type_declaration.long_id.generic_args);
        }
        for libfunc_declaration in &mut program.libfunc_declarations {
            libfunc_declaration.id = self.replace_libfunc_id(&libfunc_declaration.id);
            self.replace_generic_args(&mut libfunc_declaration.long_id.generic_args);
        }
        for function in &mut program.funcs {
            function.id = self.replace_function_id(&function.id);
            for param in &mut function.params {
                param.ty = self.replace_type_id(&param.ty);
            }
            for ty in &mut function.signature.ret_types {
                *ty = self.replace_type_id(ty);
            }
            for ty in &mut function.signature.param_types {
                *ty = self.replace_type_id(ty);
            }
        }
        program
    }

    // Replaces libfunc_ids
    fn replace_libfunc_id(
        &self,
        id: &cairo_lang_sierra::ids::ConcreteLibfuncId,
    ) -> cairo_lang_sierra::ids::ConcreteLibfuncId;

    // Replace type_ids
    fn replace_type_id(
        &self,
        id: &cairo_lang_sierra::ids::ConcreteTypeId,
    ) -> cairo_lang_sierra::ids::ConcreteTypeId;

    // Replace user function ids.
    fn replace_function_id(
        &self,
        sierra_id: &cairo_lang_sierra::ids::FunctionId,
    ) -> cairo_lang_sierra::ids::FunctionId;

    fn replace_generic_args(&self, generic_args: &mut Vec<program::GenericArg>) {
        for arg in generic_args {
            match arg {
                program::GenericArg::Type(id) => {
                    *id = self.replace_type_id(id);
                }
                program::GenericArg::UserFunc(id) => {
                    *id = self.replace_function_id(id);
                }
                program::GenericArg::Libfunc(id) => {
                    *id = self.replace_libfunc_id(id);
                }
                program::GenericArg::Value(_) | program::GenericArg::UserType(_) => {}
            }
        }
    }
}

/// Replaces `cairo_lang_sierra::ids::{ConcreteLibfuncId, ConcreteTypeId, FunctionId}` with a dummy
/// ids whose debug string is the string representing the expanded information about the id.
///
/// For Libfuncs and Types - that would be recursively opening their generic arguments, for
/// functions - that would be getting their original name. For example, while the original debug
/// string may be `[6]`, the resulting debug string may be:
///  - For libfuncs: `felt252_const<2>` or `unbox<Box<Box<felt252>>>`.
///  - For types: `felt252` or `Box<Box<felt252>>`.
///  - For user functions: `test::foo`.
pub struct DebugReplacer<'a> {
    pub db: &'a dyn Database,
}

/// An ID identifies a database entry only within a single revision and namespace.
/// Keep these tables local to one apply call. Recursive formatting runs on the
/// original replacer and never re-enters a borrowed table.
struct ProgramNames<'a> {
    source: &'a DebugReplacer<'a>,
    libfuncs: RefCell<UnorderedHashMap<u64, ConcreteLibfuncId>>,
    types: RefCell<UnorderedHashMap<u64, ConcreteTypeId>>,
    functions: RefCell<UnorderedHashMap<u64, FunctionId>>,
}

impl SierraIdReplacer for ProgramNames<'_> {
    fn replace_libfunc_id(&self, id: &ConcreteLibfuncId) -> ConcreteLibfuncId {
        self.libfuncs
            .borrow_mut()
            .entry(id.id)
            .or_insert_with(|| self.source.replace_libfunc_id(id))
            .clone()
    }

    fn replace_type_id(&self, id: &ConcreteTypeId) -> ConcreteTypeId {
        self.types
            .borrow_mut()
            .entry(id.id)
            .or_insert_with(|| self.source.replace_type_id(id))
            .clone()
    }

    fn replace_function_id(&self, id: &FunctionId) -> FunctionId {
        self.functions
            .borrow_mut()
            .entry(id.id)
            .or_insert_with(|| self.source.replace_function_id(id))
            .clone()
    }
}

impl SierraIdReplacer for DebugReplacer<'_> {
    fn apply(&self, program: &program::Program) -> program::Program {
        ProgramNames {
            source: self,
            libfuncs: Default::default(),
            types: Default::default(),
            functions: Default::default(),
        }
        .apply(program)
    }

    fn replace_libfunc_id(
        &self,
        id: &cairo_lang_sierra::ids::ConcreteLibfuncId,
    ) -> cairo_lang_sierra::ids::ConcreteLibfuncId {
        let mut long_id = self.db.lookup_concrete_lib_func(id).clone();
        self.replace_generic_args(&mut long_id.generic_args);
        cairo_lang_sierra::ids::ConcreteLibfuncId {
            id: id.id,
            debug_name: Some(long_id.to_string().into()),
        }
    }

    fn replace_type_id(
        &self,
        id: &cairo_lang_sierra::ids::ConcreteTypeId,
    ) -> cairo_lang_sierra::ids::ConcreteTypeId {
        match self.db.lookup_concrete_type(id) {
            SierraGeneratorTypeLongId::Phantom(ty)
            | SierraGeneratorTypeLongId::CycleBreaker(ty) => {
                cairo_lang_sierra::ids::ConcreteTypeId {
                    id: id.id,
                    debug_name: Some(ty.format(self.db).into()),
                }
            }
            SierraGeneratorTypeLongId::Regular(long_id) => {
                let mut long_id = long_id.as_ref().clone();
                self.replace_generic_args(&mut long_id.generic_args);
                if long_id.generic_id == "Enum".into() || long_id.generic_id == "Struct".into() {
                    long_id.generic_id =
                        extract_matches!(&long_id.generic_args[0], program::GenericArg::UserType)
                            .to_string()
                            .into();
                    if long_id.generic_id == "Tuple".into() {
                        long_id.generic_args = long_id.generic_args.into_iter().skip(1).collect();
                        if long_id.generic_args.is_empty() {
                            long_id.generic_id = "Unit".into();
                        }
                    } else {
                        long_id.generic_args.clear();
                    }
                }
                cairo_lang_sierra::ids::ConcreteTypeId {
                    id: id.id,
                    debug_name: Some(long_id.to_string().into()),
                }
            }
        }
    }

    /// Helper for [replace_sierra_ids] and [replace_sierra_ids_in_program] replacing function ids.
    fn replace_function_id(
        &self,
        sierra_id: &cairo_lang_sierra::ids::FunctionId,
    ) -> cairo_lang_sierra::ids::FunctionId {
        let lowering_id = self.db.lookup_sierra_function(sierra_id);
        cairo_lang_sierra::ids::FunctionId {
            id: sierra_id.id,
            debug_name: Some(format!("{:?}", lowering_id.long(self.db).debug(self.db)).into()),
        }
    }
}

impl DebugReplacer<'_> {
    /// Enriches the function entries with their full function name. Required for tests and Cairo
    /// running.
    pub fn enrich_function_names(&self, program: &mut cairo_lang_sierra::program::Program) {
        for function in &mut program.funcs {
            function.id = self.replace_function_id(&function.id);
        }
    }
}

pub fn replace_sierra_ids<'db>(
    db: &'db dyn Database,
    statement: &pre_sierra::StatementWithLocation<'db>,
) -> pre_sierra::StatementWithLocation<'db> {
    let replacer = DebugReplacer { db };
    match &statement.statement {
        pre_sierra::Statement::Sierra(cairo_lang_sierra::program::GenStatement::Invocation(p)) => {
            pre_sierra::StatementWithLocation {
                statement: pre_sierra::Statement::Sierra(
                    cairo_lang_sierra::program::GenStatement::Invocation(
                        cairo_lang_sierra::program::GenInvocation {
                            libfunc_id: replacer.replace_libfunc_id(&p.libfunc_id),
                            ..p.clone()
                        },
                    ),
                ),
                ..statement.clone()
            }
        }
        pre_sierra::Statement::PushValues(values) => pre_sierra::StatementWithLocation {
            statement: pre_sierra::Statement::PushValues(
                values
                    .iter()
                    .map(|value| PushValue {
                        ty: replacer.replace_type_id(&value.ty),
                        ..value.clone()
                    })
                    .collect(),
            ),
            ..statement.clone()
        },
        _ => statement.clone(),
    }
}

/// Replaces `cairo_lang_sierra::ids::{ConcreteLibfuncId, ConcreteTypeId, FunctionId}` with a dummy
/// ids whose debug string is the string representing the expanded information about the id.
///
/// For Libfuncs and Types - that would be recursively opening their generic arguments, for
/// functions - that would be getting their original name. For example, while the original debug
/// string may be `[6]`, the resulting debug string may be:
///  - For libfuncs: `felt252_const<2>` or `unbox<Box<Box<felt252>>>`.
///  - For types: `felt252` or `Box<Box<felt252>>`.
///  - For user functions: `test::foo`.
///
/// Similar to [replace_sierra_ids] except that it acts on [cairo_lang_sierra::program::Program].
pub fn replace_sierra_ids_in_program(
    db: &dyn Database,
    program: &cairo_lang_sierra::program::Program,
) -> cairo_lang_sierra::program::Program {
    DebugReplacer { db }.apply(program)
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::test_utils::{SierraGenDatabaseForTesting, setup_db_and_get_crate_id};

    /// Use the default traversal with the original per-occurrence formatter.
    struct Direct<'a>(DebugReplacer<'a>);

    impl SierraIdReplacer for Direct<'_> {
        fn replace_libfunc_id(&self, id: &ConcreteLibfuncId) -> ConcreteLibfuncId {
            self.0.replace_libfunc_id(id)
        }
        fn replace_type_id(&self, id: &ConcreteTypeId) -> ConcreteTypeId {
            self.0.replace_type_id(id)
        }
        fn replace_function_id(&self, id: &FunctionId) -> FunctionId {
            self.0.replace_function_id(id)
        }
    }

    #[test]
    fn program_names_match_direct_formatting() {
        for name in ["price", "balance"] {
            let db = SierraGenDatabaseForTesting::default();
            let code = format!(
                r#"
                #[derive(Drop)]
                struct Entry {{ value: Option<(u32, u32)> }}
                #[inline(never)]
                fn {name}(x: u32) -> Entry {{ Entry {{ value: Some((x, x)) }} }}
                pub fn pair(x: u32, y: u32) -> (Entry, Entry) {{
                    ({name}(x), {name}(y))
                }}
            "#
            );
            let id = setup_db_and_get_crate_id(&db, &code);
            let mut program = db.get_sierra_program(vec![id]).unwrap().program.clone();
            for stmt in &mut program.statements {
                if let program::GenStatement::Invocation(inv) = stmt {
                    inv.libfunc_id.debug_name = Some("old".into());
                }
            }
            let direct = Direct(DebugReplacer { db: &db });
            let expected = direct.apply(&program);
            let observed = direct.0.apply(&program);
            // ID equality ignores debug names. Include all nested debug fields.
            assert_eq!(format!("{observed:?}"), format!("{expected:?}"));
            assert!(observed.to_string().contains(name));
            assert!(!observed.to_string().contains("old"));
        }
    }
}
