use cairo_lang_starknet_classes::allowed_libfuncs::ListSelector;
use cairo_lang_test_utils::compare_contents_or_fix_with_path;
use test_case::test_case;

use crate::test_utils::{get_example_file_path, get_test_contract};

/// Tests that the Sierra compiled from a contract in the contracts crate is the same as in
/// <test_case>.sierra, and that the resulting JSON is the same as in
/// <test_case>.contract_class.json.
#[test_case("account::account")]
#[test_case("circuit_contract::circuit_contract")]
#[test_case("test_contract::test_contract")]
#[test_case("new_syntax_test_contract::counter_contract")]
#[test_case("max_entrypoint::max_entrypoint_contract")]
#[test_case("minimal_contract::minimal_contract")]
#[test_case("hello_starknet::hello_starknet")]
#[test_case("libfuncs_coverage::libfuncs_coverage")]
#[test_case("erc20::erc_20")]
#[test_case("storage_accesses::storage_accesses")]
#[test_case("token_bridge::token_bridge")]
#[test_case("with_erc20::erc20_contract")]
#[test_case("with_ownable::ownable_balance")]
#[test_case("with_ownable_mini::ownable_mini_contract")]
#[test_case("with_erc20_mini::erc20_mini_contract")]
#[test_case("ownable_erc20::ownable_erc20_contract")]
#[test_case("proxy::proxy")]
#[test_case("upgradable_counter::counter_contract")]
#[test_case("mintable::mintable_erc20_ownable")]
#[test_case("multi_component::contract_with_4_components")]
fn test_compile_path_from_contracts_crate(example_contract_path: &str) {
    let contract = get_test_contract(
        format!("cairo_level_tests::contracts::{example_contract_path}").as_str(),
    );
    let example_file_name = example_contract_path.replace("::", "__");
    let list_selector = ListSelector::ListName("all".to_string());
    let extracted = contract.extract_sierra_program(true).unwrap();
    extracted.validate_version_compatible(list_selector).unwrap();

    compare_contents_or_fix_with_path(
        &get_example_file_path(format!("{example_file_name}.contract_class.json").as_str()),
        serde_json::to_string_pretty(&contract).unwrap() + "\n",
    );

    // There is a separate file for the sierra code as it is hard to review inside the json.
    compare_contents_or_fix_with_path(
        &get_example_file_path(format!("{example_file_name}.sierra").as_str()),
        extracted.program.to_string(),
    );
}

#[test]
fn optimization_target_roundtrip() {
    use cairo_lang_compiler::CompilerConfig;
    use cairo_lang_compiler::db::RootDatabase;
    use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
    use cairo_lang_compiler::project::setup_project;
    use cairo_lang_filesystem::ids::CrateInput;
    use cairo_lang_lowering::optimizations::OptimizationTarget;
    use cairo_lang_starknet_classes::allowed_libfuncs::LibfuncPolicy;

    use super::{compile_contract_in_prepared_db, optimization_target};
    use crate::starknet_plugin_suite;

    let policy = LibfuncPolicy::resolve(ListSelector::DefaultList).unwrap();
    let full = optimization_target(&policy);
    assert_eq!(full, OptimizationTarget::SIERRA);
    let path = get_example_file_path("optimization_target.cairo");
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
    let original = compile(&db);
    for denied in [
        "bounded_int_constrain",
        "bounded_int_mul",
        "bounded_int_div_rem",
        "bounded_int_add",
        "bounded_int_sub",
    ] {
        let target = OptimizationTarget::from_allowed(|id| id != denied);
        let mut cold = builder.build().unwrap();
        target.install(&mut cold);
        setup_project(&mut cold, &path).unwrap();
        let reference = compile(&cold);
        assert_ne!(reference.sierra_program, original.sierra_program);
        assert_eq!(reference.abi, original.abi);
        let extracted = reference.extract_sierra_program(false).unwrap();
        assert!(
            extracted
                .program
                .libfunc_declarations
                .iter()
                .all(|decl| decl.long_id.generic_id.0 != denied)
        );
        for _ in 0..2 {
            target.install(&mut db);
            assert_eq!(compile(&db), reference);
        }
        full.install(&mut db);
        assert_eq!(compile(&db), original);
    }
}
