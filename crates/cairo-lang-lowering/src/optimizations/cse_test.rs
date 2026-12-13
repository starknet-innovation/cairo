use cairo_lang_test_utils::parse_test_file::TestRunnerResult;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;

use crate::LoweringStage;
use crate::optimizations::strategy::OptimizationPhase;
use crate::test_runner::run_lowering_phases_test;

cairo_lang_test_utils::test_file_test!(
    cse,
    "src/optimizations/test_data",
    {
        cse: "cse",
    },
    test_cse
);

fn test_cse(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(inputs, LoweringStage::Monomorphized, &[], &[OptimizationPhase::Cse])
}

cairo_lang_test_utils::test_file_test!(
    scalar_reuse,
    "src/optimizations/test_data",
    { scalar_reuse: "scalar_reuse", vector_reuse: "vector_reuse", },
    test_scalar_reuse
);

fn test_scalar_reuse(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[
            OptimizationPhase::ApplyInlining { enable_const_folding: false },
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::SplitStructs,
            OptimizationPhase::VariableForwarding,
            OptimizationPhase::ReorganizeBlocks,
        ],
        &[OptimizationPhase::Cse, OptimizationPhase::Validate],
    )
}
