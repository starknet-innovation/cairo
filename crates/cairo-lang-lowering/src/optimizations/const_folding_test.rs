use cairo_lang_test_utils::parse_test_file::TestRunnerResult;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;

use crate::LoweringStage;
use crate::optimizations::strategy::OptimizationPhase;
use crate::test_runner::run_lowering_phases_test;

cairo_lang_test_utils::test_file_test!(
    const_folding,
    "src/optimizations/test_data",
    {
        const_folding: "const_folding",
        elide_guarantee: "elide_guarantee",
    },
    test_const_folding
);

fn test_const_folding(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[
            OptimizationPhase::ApplyInlining { enable_const_folding: false },
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::VariableForwarding,
            OptimizationPhase::ReorganizeBlocks,
        ],
        &[OptimizationPhase::ConstFolding],
    )
}

cairo_lang_test_utils::test_file_test!(
    guard_reuse,
    "src/optimizations/test_data",
    { guard_reuse: "guard_reuse", guard_operands: "guard_operands", },
    test_guard_reuse
);

fn test_guard_reuse(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[
            OptimizationPhase::ApplyInlining { enable_const_folding: false },
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::VariableForwarding,
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::ReorderStatements,
            OptimizationPhase::OptimizeMatches,
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::ReorderStatements,
            OptimizationPhase::OptimizeMatches,
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::Cse,
        ],
        &[OptimizationPhase::ReuseGuards, OptimizationPhase::Validate],
    )
}

cairo_lang_test_utils::test_file_test!(
    checked_arithmetic,
    "src/optimizations/test_data",
    { checked_arithmetic: "checked_arithmetic", },
    test_checked_arithmetic
);

fn test_checked_arithmetic(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[
            OptimizationPhase::ApplyInlining { enable_const_folding: true },
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::VariableForwarding,
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::OptimizeMatches,
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::ConstFolding,
            OptimizationPhase::OptimizeMatches,
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::VariableForwarding,
            OptimizationPhase::ReorganizeBlocks,
        ],
        &[OptimizationPhase::CheckedArithmetic, OptimizationPhase::Validate],
    )
}

cairo_lang_test_utils::test_file_test!(
    parameter_ranges,
    "src/optimizations/test_data",
    { parameter_ranges: "parameter_ranges", },
    test_parameter_ranges
);

fn test_parameter_ranges(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    use crate::db::init_lowering_group;
    use crate::ids::ConcreteFunctionWithBodyLongId;
    use crate::optimizations::config::Optimizations;
    use crate::test_runner::run_lowering_phases_test_with_db;
    use crate::test_utils::LoweringDatabaseForTesting;

    // Isolate layout and recursion checks from the size heuristic. Favor
    // every variant, including the one with an incompatible recursive edge.
    let mut db = LoweringDatabaseForTesting::new();
    init_lowering_group(
        &mut db,
        Optimizations::enabled_with_default_movable_functions(Default::default()),
        Some(|db, f| {
            Ok(match f.long(db) {
                ConcreteFunctionWithBodyLongId::Specialized(_) => 1,
                _ => 2,
            })
        }),
    );
    run_lowering_phases_test_with_db(
        db,
        inputs,
        LoweringStage::PreOptimizations,
        &[
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::ApplyInlining { enable_const_folding: false },
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::VariableForwarding,
            OptimizationPhase::ReorganizeBlocks,
        ],
        &[OptimizationPhase::ConstFolding, OptimizationPhase::Validate],
    )
}

cairo_lang_test_utils::test_file_test!(
    cast_witnesses,
    "src/optimizations/test_data",
    { cast_witnesses: "cast_witnesses", },
    test_cast_witnesses
);

fn test_cast_witnesses(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[
            OptimizationPhase::ApplyInlining { enable_const_folding: false },
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::VariableForwarding,
            OptimizationPhase::ReorganizeBlocks,
            OptimizationPhase::ReorderStatements,
            OptimizationPhase::OptimizeMatches,
            OptimizationPhase::ReorganizeBlocks,
        ],
        &[OptimizationPhase::ReuseCastWitnesses, OptimizationPhase::Validate],
    )
}

cairo_lang_test_utils::test_file_test!(
    array_reads,
    "src/optimizations/test_data",
    { array_reads: "array_reads", array_slices: "array_slices", array_splits: "array_splits", },
    test_array_reads
);

fn test_array_reads(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    use OptimizationPhase::*;
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[
            ApplyInlining { enable_const_folding: true },
            ReturnOptimization,
            ReorganizeBlocks,
            ReorderStatements,
            BranchInversion,
            ReorderStatements,
            VariableForwarding,
            ReorderStatements,
            ReorganizeBlocks,
            OptimizeMatches,
            ReorderStatements,
            ReorganizeBlocks,
        ],
        &[
            InlineLocalReader,
            ConstFolding,
            OptimizeMatches,
            SplitStructs,
            ReorganizeBlocks,
            ReorderStatements,
            OptimizeMatches,
            ReorganizeBlocks,
            Reboxing,
            ReorderStatements,
            VariableForwarding,
            ReorderStatements,
            ReorganizeBlocks,
            ElideArrayReads,
            ReuseCastWitnesses,
            ReorderStatements,
            Validate,
        ],
    )
}
