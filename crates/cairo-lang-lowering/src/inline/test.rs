use cairo_lang_test_utils::parse_test_file::TestRunnerResult;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;

use crate::LoweringStage;
use crate::optimizations::strategy::OptimizationPhase;
use crate::test_runner::run_lowering_phases_test;

cairo_lang_test_utils::test_file_test!(
    inlining,
    "src/inline/test_data",
    {
        inline: "inline",
        inline_diagnostics: "inline_diagnostics",
    },
    test_function_inlining
);

fn test_function_inlining(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[],
        &[OptimizationPhase::ApplyInlining { enable_const_folding: false }],
    )
}

cairo_lang_test_utils::test_file_test!(
    folded_inline,
    "src/inline/test_data",
    {
        deferred: "deferred",
    },
    test_inlining_with_folding
);

fn test_inlining_with_folding(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::PreOptimizations,
        &[],
        &[OptimizationPhase::ApplyInlining { enable_const_folding: true }],
    )
}

#[test]
fn split_every_call_schedule() {
    for size in 1..=12 {
        for calls in 0..1 << size {
            let mut direct = (0..size).collect::<Vec<usize>>();
            let mut suffix = std::vec::IntoIter::default();
            let mut start = 0;
            for call in (0..size).filter(|n| calls & (1 << n) != 0) {
                let index = call - start;
                while direct.len() <= index {
                    direct.push(suffix.next().unwrap());
                }
                let next = super::split_call(&mut direct, index, &mut suffix);
                assert!(direct.iter().copied().eq(start..call));
                // Skipping the new return block must restore precisely this tail.
                assert!(next.iter().chain(suffix.as_slice()).copied().eq(call + 1..size));
                direct = next;
                start = call + 1;
            }
            assert!(direct.into_iter().chain(suffix).eq(start..size));
        }
    }
}
