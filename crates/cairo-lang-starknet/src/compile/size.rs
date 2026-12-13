//! Opt-in whole-class size comparison for call-site representation choices.
//! Both policies share the same Salsa inputs except for parameter specialization.
use std::path::Path;

use anyhow::{Result, bail, ensure};
use cairo_lang_compiler::db::RootDatabaseBuilder;
use cairo_lang_compiler::project::setup_project;
use cairo_lang_compiler::{CompilerConfig, ensure_diagnostics};
use cairo_lang_filesystem::ids::CrateInput;
use cairo_lang_lowering::db::set_parameter_specialization;
use cairo_lang_starknet_classes::allowed_libfuncs::{LibfuncPolicy, ListSelector};
use cairo_lang_starknet_classes::casm_contract_class::CasmContractClass;
use cairo_lang_starknet_classes::contract_class::{ContractClass, ContractEntryPoint};

use super::{compile_contract_with_prepared_and_checked_db, select_contract};

/// Upper bounds on the serialized Sierra program and the generated CASM bytecode.
/// Neither count includes ABI or debug information.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClassSize {
    pub sierra: usize,
    pub casm: usize,
}

impl ClassSize {
    pub const UNBOUNDED: Self = Self { sierra: usize::MAX, casm: usize::MAX };

    fn fits(self, limit: Self) -> bool {
        self.sierra <= limit.sierra && self.casm <= limit.casm
    }

    fn measure(class: &ContractClass, policy: &LibfuncPolicy) -> Result<Self> {
        let extracted = class.extract_sierra_program(false)?;
        extracted.validate_with_policy(policy)?;
        let casm =
            CasmContractClass::from_contract_class(class.clone(), extracted, false, usize::MAX)?;
        Ok(Self { sierra: class.sierra_program.len(), casm: casm.bytecode.len() })
    }
}

fn prefer_specialized(wide: ClassSize, specialized: ClassSize, limit: ClassSize) -> Result<bool> {
    match (wide.fits(limit), specialized.fits(limit)) {
        (true, true) => Ok(specialized.fits(wide) && specialized != wide),
        (false, true) => Ok(true),
        (true, false) => Ok(false),
        (false, false) => {
            bail!("Neither class fits {limit:?}: wide {wide:?}, specialized {specialized:?}")
        }
    }
}

fn same_interface(a: &ContractClass, b: &ContractClass) -> bool {
    let x = &a.entry_points_by_type;
    let y = &b.entry_points_by_type;
    let same = |left: &[ContractEntryPoint], right: &[ContractEntryPoint]| {
        left.iter().map(|e| &e.selector).eq(right.iter().map(|e| &e.selector))
    };
    a.abi.is_some()
        && a.abi == b.abi
        && a.contract_class_version == b.contract_class_version
        && same(&x.constructor, &y.constructor)
        && same(&x.external, &y.external)
        && same(&x.l1_handler, &y.l1_handler)
}

/// Compile a single contract using a builder configured with corelib and
/// Starknet plugins. Evaluate the configured optimization policy and the same
/// policy without unsigned parameter specialization. Keep the wide class on
/// ties and tradeoffs unless only the specialized class satisfies the limits.
/// The extra compilation and CASM generation are intentionally opt-in.
pub fn compile_for_size(
    builder: &mut RootDatabaseBuilder,
    path: &Path,
    contract_path: Option<&str>,
    mut config: CompilerConfig<'_>,
    allowed: ListSelector,
    limit: ClassSize,
) -> Result<ContractClass> {
    let policy = LibfuncPolicy::resolve(allowed)?;
    let mut db = builder.build()?;
    super::optimization_target(&policy).install(&mut db);
    let inputs = setup_project(&mut db, path)?;
    config.diagnostics_reporter = config.diagnostics_reporter.with_crates(&inputs);
    let ids = CrateInput::into_crate_ids(&db, inputs.clone());
    let contract = select_contract(&db, contract_path, ids, &mut config)?;
    ensure_diagnostics(&db, &mut config.diagnostics_reporter)?;
    let specialized = compile_contract_with_prepared_and_checked_db(&db, &contract, &config)?;

    // Only callers with a profitable layout depend directly on this
    // switch. Reacquire all function and contract IDs in the new revision.
    set_parameter_specialization(&mut db, false);
    let ids = CrateInput::into_crate_ids(&db, inputs);
    let contract = select_contract(&db, contract_path, ids, &mut config)?;
    let wide = compile_contract_with_prepared_and_checked_db(&db, &contract, &config)?;
    ensure!(
        same_interface(&wide, &specialized),
        "Parameter specialization changed the contract interface"
    );
    let wide_size = ClassSize::measure(&wide, &policy)?;
    let specialized_size = if wide.sierra_program == specialized.sierra_program
        && wide.entry_points_by_type == specialized.entry_points_by_type
    {
        wide_size
    } else {
        ClassSize::measure(&specialized, &policy)?
    };
    Ok(if prefer_specialized(wide_size, specialized_size, limit)? { specialized } else { wide })
}

#[cfg(test)]
mod tests {
    use cairo_lang_compiler::db::RootDatabase;

    use super::{ClassSize, compile_for_size, prefer_specialized, same_interface};
    use crate::compile::compile_path;
    use crate::starknet_plugin_suite;
    use crate::test_utils::get_example_file_path;

    #[test]
    fn mixed_entry_points() {
        let path = get_example_file_path("size_policy.cairo");
        let compile = |limit| {
            compile_for_size(
                RootDatabase::builder()
                    .detect_corelib()
                    .with_default_plugin_suite(starknet_plugin_suite()),
                &path,
                None,
                Default::default(),
                Default::default(),
                limit,
            )
        };
        let normal = compile_path(&path, None, Default::default(), Default::default()).unwrap();
        let compact = compile(ClassSize::UNBOUNDED).unwrap();
        assert!(same_interface(&normal, &compact));
        let policy = super::LibfuncPolicy::resolve(Default::default()).unwrap();
        let cost = ClassSize::measure(&compact, &policy).unwrap();
        let original = ClassSize::measure(&normal, &policy).unwrap();
        assert!(cost.fits(original));
        assert!(cost.casm < original.casm);
        assert_eq!(compile(cost).unwrap(), compact);
        let err = compile(ClassSize { casm: cost.casm - 1, ..cost }).unwrap_err();
        assert!(err.to_string().contains("Neither class fits"));
    }

    #[test]
    fn parameter_policy_roundtrip() {
        use cairo_lang_compiler::CompilerConfig;
        use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
        use cairo_lang_compiler::project::setup_project;
        use cairo_lang_filesystem::ids::CrateInput;
        use cairo_lang_lowering::db::set_parameter_specialization;
        use cairo_lang_lowering::optimizations::config::Optimizations;

        use crate::compile::compile_contract_in_prepared_db;

        let path = get_example_file_path("size_policy.cairo");
        let mut builder = RootDatabase::builder();
        builder.detect_corelib().with_default_plugin_suite(starknet_plugin_suite());
        let mut db = builder.build().unwrap();
        let inputs = setup_project(&mut db, &path).unwrap();
        let compile = |db: &RootDatabase| {
            let ids = CrateInput::into_crate_ids(db, inputs.clone());
            let config = CompilerConfig {
                diagnostics_reporter: DiagnosticsReporter::stderr().with_crates(&inputs),
                ..Default::default()
            };
            compile_contract_in_prepared_db(db, None, ids, config).unwrap()
        };
        let specialized = compile(&db);
        let options = Optimizations::enabled_with_default_movable_functions(Default::default());
        let mut cold =
            builder.with_optimizations(options.without_parameter_ranges()).build().unwrap();
        setup_project(&mut cold, &path).unwrap();
        let wide = compile(&cold);
        assert_ne!(wide.sierra_program, specialized.sierra_program);
        for enabled in [false, true, true, false, false, true] {
            set_parameter_specialization(&mut db, enabled);
            assert_eq!(compile(&db), if enabled { specialized.clone() } else { wide.clone() });
        }
        set_parameter_specialization(&mut cold, true);
        assert_eq!(compile(&cold), wide);
    }

    #[test]
    fn respect_both_budgets() {
        let size = |sierra, casm| ClassSize { sierra, casm };
        let limit = size(10, 10);
        let wide = size(8, 9);
        for x in 0..=12 {
            for y in 0..=12 {
                let candidate = size(x, y);
                let accepted = prefer_specialized(wide, candidate, limit).unwrap();
                assert_eq!(accepted, x <= 8 && y <= 9 && (x < 8 || y < 9));
                let choice = prefer_specialized(size(11, 9), candidate, limit);
                if x <= 10 && y <= 10 {
                    assert!(choice.unwrap());
                } else {
                    assert!(choice.is_err());
                }
            }
        }
    }
}
