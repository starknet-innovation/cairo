use cairo_lang_test_utils::parse_test_file::TestRunnerResult;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;

use crate::LoweringStage;
use crate::optimizations::strategy::OptimizationPhase;
use crate::test_runner::run_lowering_phases_test;

cairo_lang_test_utils::test_file_test!(
    regions,
    "src/optimizations/test_data",
    { arithmetic_regions: "arithmetic_regions", wide_regions: "wide_regions" },
    test_regions
);

fn test_regions(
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
            OptimizationPhase::DedupBlocks,
            OptimizationPhase::ReorganizeBlocks,
        ],
        &[OptimizationPhase::FuseConstraints, OptimizationPhase::Validate],
    )
}

cairo_lang_test_utils::test_file_test!(
    u256_regions,
    "src/optimizations/test_data",
    { u256_regions: "u256_regions", word_products: "word_products" },
    test_multiword
);

cairo_lang_test_utils::test_file_test!(
    ratios,
    "src/optimizations/test_data",
    { scaled_ratios: "scaled_ratios", weighted_quotients: "weighted_quotients", inline_ratios: "inline_ratios" },
    test_multiword
);

fn test_multiword(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[OptimizationPhase::ReorganizeBlocks],
        &[OptimizationPhase::FuseWordSums, OptimizationPhase::Validate],
    )
}
