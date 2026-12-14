use cairo_lang_test_utils::parse_test_file::TestRunnerResult;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;

use crate::LoweringStage;
use crate::optimizations::strategy::OptimizationPhase;
use crate::test_runner::run_lowering_phases_test;

cairo_lang_test_utils::test_file_test!(
    order,
    "src/optimizations/test_data",
    { order_guards: "order_guards", coincident: "order_coincident" },
    test_order
);

fn test_order(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[
            OptimizationPhase::ApplyInlining { enable_const_folding: true },
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::ReorderStatements,
            OptimizationPhase::OptimizeMatches,
            OptimizationPhase::SplitStructs,
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::ReorderStatements,
            OptimizationPhase::VariableForwarding,
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::Cse,
            OptimizationPhase::ReorganizeBlocks,
        ],
        &[OptimizationPhase::FuseConstraints, OptimizationPhase::Validate],
    )
}

// The small phase fixture above does not fully inline two subtractions.
// Check the real baseline pipeline, including its late order fold.
#[test]
fn discard_unit_only_when_equality_is_redundant() {
    use cairo_lang_semantic::test_utils::setup_test_function_from_content;

    use super::priv_const_folding_info;
    use crate::db::LoweringGroup;
    use crate::ids::ConcreteFunctionWithBodyId;
    use crate::test_utils::LoweringDatabaseForTesting;
    use crate::{BlockEnd, MatchInfo};

    for (body, expected) in [
        ("if x == y && a != b { panic_with_felt252('guard'); }", 0),
        ("if x == y { if a != b { panic_with_felt252('guard'); } return (events, c, c); }", 1),
        ("if x == y { if a != b { panic_with_felt252('guard'); } events.append(x); }", 1),
    ] {
        let db = &LoweringDatabaseForTesting::default();
        let source = format!(
            "#[target_function]
             fn f(a: i128, b: i128, c: i128, mut events: Array<i128>) -> (Array<i128>, i128, i128) \
             {{
                 let x = a - c;
                 let y = b - c;
                 {body}
                 (events, x, y)
             }}"
        );
        let (test, diagnostics) = setup_test_function_from_content(db, &source, None, None).split();
        assert!(diagnostics.is_empty(), "{diagnostics}");
        let id = ConcreteFunctionWithBodyId::from_semantic(db, test.concrete_function_id);
        let lowered = db.lowered_body(id, LoweringStage::PostBaseline).unwrap();
        let lib = priv_const_folding_info(db);
        let (mut checks, mut equalities) = (0, 0);
        for (_, block) in lowered.blocks.iter() {
            let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
            let Some((f, _)) = info.function.get_extern(db) else { continue };
            checks += usize::from(lib.isub_fns.contains(&f));
            equalities += usize::from(lib.eq_fns.contains(&f));
        }
        assert_eq!((checks, equalities), (2, expected), "{body}");
    }
}
