use cairo_lang_test_utils::parse_test_file::TestRunnerResult;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;

use crate::LoweringStage;
use crate::optimizations::strategy::OptimizationPhase;
use crate::test_runner::{run_lowering_phases_test, run_lowering_phases_test_with_db};
use crate::test_utils::LoweringDatabaseForTesting;

cairo_lang_test_utils::test_file_test!(
    const_folding,
    "src/optimizations/test_data",
    {
        const_folding: "const_folding",
        elide_guarantee: "elide_guarantee",
        limb_products: "limb_products",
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
    windows,
    "src/optimizations/test_data",
    { window_cases: "window_cases", unit_slices: "unit_slices", read_tail: "read_tail", guarded_pops: "guarded_pops", },
    test_windows
);

fn test_windows(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    use OptimizationPhase::*;
    run_late_test(inputs, &[FuseWindowReads, FoldUnitSlices, FoldGuardedPops, Validate])
}

cairo_lang_test_utils::test_file_test!(
    cast_chains,
    "src/optimizations/test_data",
    { cast_chains: "cast_chains", },
    test_cast_chains
);

fn test_cast_chains(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    use OptimizationPhase::*;
    run_late_test(inputs, &[FuseCastChains, Validate])
}

fn run_late_test(
    inputs: &OrderedHashMap<String, String>,
    phases: &[OptimizationPhase<'_>],
) -> TestRunnerResult {
    use OptimizationPhase::*;

    use crate::db::init_lowering_group;
    use crate::optimizations::OptimizationTarget;
    use crate::optimizations::config::Optimizations;

    let mut db = LoweringDatabaseForTesting::new();
    let options = Optimizations::enabled_with_default_movable_functions(Default::default());
    init_lowering_group(&mut db, options, Some(|_, _| Ok(1)));
    if let Some(denied) = inputs.get("deny") {
        OptimizationTarget::from_allowed(|op| op != denied).install(&mut db);
    }
    run_lowering_phases_test_with_db(
        db,
        inputs,
        LoweringStage::PostBaseline,
        &[TrimUnusedParams, PackLanes, ReorderStatements],
        phases,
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
    check_array_reads(LoweringDatabaseForTesting::default(), inputs)
}

fn check_array_reads(
    db: LoweringDatabaseForTesting,
    inputs: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    use OptimizationPhase::*;
    run_lowering_phases_test_with_db(
        db,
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

cairo_lang_test_utils::test_file_test!(
    frames,
    "src/optimizations/test_data",
    { array_frames: "array_frames", },
    test_frames
);

fn test_frames(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    use crate::db::init_lowering_group;
    use crate::optimizations::config::Optimizations;
    use crate::utils::InliningStrategy;

    // The normal CLI supplies a size estimate to inline Serde. Expose the
    // core calls deterministically without depending on Sierra generation.
    let mut db = LoweringDatabaseForTesting::new();
    init_lowering_group(
        &mut db,
        Optimizations::enabled_with_default_movable_functions(InliningStrategy::Default),
        Some(|_, _| Ok(1)),
    );
    check_array_reads(db, inputs)
}
