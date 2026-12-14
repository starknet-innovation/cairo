use std::cmp::Reverse;

use cairo_lang_test_utils::parse_test_file::TestRunnerResult;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use itertools::Itertools;

use super::{Edit, apply, unchanged};
use crate::analysis::StatementLocation;
use crate::optimizations::strategy::OptimizationPhase;
use crate::test_runner::run_lowering_phases_test;
use crate::{BlockId, Lowered, LoweringStage, Statement};

cairo_lang_test_utils::test_file_test!(
    reorder_statements,
    "src/optimizations/test_data",
    {
        reorder_statements: "reorder_statements",
    },
    test_reorder_statements
);

fn test_reorder_statements(
    inputs: &OrderedHashMap<String, String>,
    _args: &OrderedHashMap<String, String>,
) -> TestRunnerResult {
    run_lowering_phases_test(
        inputs,
        LoweringStage::Monomorphized,
        &[
            OptimizationPhase::ApplyInlining { enable_const_folding: true },
            OptimizationPhase::ReorganizeBlocks,
        ],
        &[OptimizationPhase::ReorderStatements],
    )
}

/// Compare every execution in lowering tests against the previous stable sort
/// and one vector insertion or removal per edit.
pub(super) fn reference<'db>(
    mut lowered: Lowered<'db>,
    moves: &[(StatementLocation, Option<StatementLocation>)],
) -> Lowered<'db> {
    let mut changes_by_block =
        OrderedHashMap::<BlockId, Vec<(usize, Option<Statement<'_>>)>>::default();

    for (src, opt_dst) in moves.iter().copied() {
        changes_by_block.entry(src.0).or_insert_with(Vec::new).push((src.1, None));

        if let Some(dst) = opt_dst {
            let statement = lowered[src].clone();
            changes_by_block.entry(dst.0).or_insert_with(Vec::new).push((dst.1, Some(statement)));
        }
    }

    for (block_id, block_changes) in changes_by_block {
        let statements = &mut lowered.blocks[block_id].statements;

        // Apply block changes in reverse order to prevent a change from invalidating the
        // indices of the other changes.
        for (index, opt_statement) in
            block_changes.into_iter().sorted_by_key(|(index, _)| Reverse(*index))
        {
            match opt_statement {
                Some(stmt) => statements.insert(index, stmt),
                None => {
                    statements.remove(index);
                }
            }
        }
    }
    lowered
}

#[test]
fn edit_prefixes_match_sequential_updates() {
    fn visit(
        original: &[StatementLocation],
        expected: &[StatementLocation],
        edits: &mut Vec<Edit>,
    ) {
        let mut actual = original.to_vec();
        let mut scratch = Vec::new();
        let identity = unchanged(BlockId::root(), original.len(), edits, &mut scratch);
        assert_eq!(identity, original == expected);
        apply(&mut actual, edits, &mut scratch, |src| src);
        assert_eq!(actual, expected);
        assert!(scratch.is_empty());

        if edits.len() == 4 {
            return;
        }
        let limit = edits.last().map_or(original.len(), |edit| edit.0);
        for i in 0..=limit {
            if i < expected.len() {
                let mut next = expected.to_vec();
                next.remove(i);
                edits.push((i, None));
                visit(original, &next, edits);
                edits.pop();
            }
            for src in original.iter().copied().chain([(BlockId(1), 0)]) {
                let mut next = expected.to_vec();
                next.insert(i, src);
                edits.push((i, Some(src)));
                visit(original, &next, edits);
                edits.pop();
            }
        }
    }
    for n in 0..=4 {
        let original = (0..n).map(|i| (BlockId::root(), i)).collect_vec();
        visit(&original, &original, &mut Vec::new());
    }
}
