//! Differential checks across all lowering tests, including the intermediate
//! reorganizations between optimization passes.
use super::*;

/// Preserve the original two rebuilds, starting with a clone of the same empty
/// variable arena so that both traversals must produce exactly the same IDs.
pub(super) fn reference<'db>(
    mut lowered: Lowered<'db>,
    old_block_rev_order: Vec<BlockId>,
    mut rebuilder: RebuildContext,
    mut var_reassigner: VarReassigner<'db, '_>,
) -> Lowered<'db> {
    let mut new_blocks = BlocksBuilder::with_capacity(old_block_rev_order.len());
    for param in lowered.parameters.iter_mut() {
        *param = var_reassigner.map_var_id(*param);
    }

    for block_id in old_block_rev_order.into_iter().rev() {
        let mut block = &lowered.blocks[block_id];
        let mut statements = Vec::with_capacity(block.statements.len());
        loop {
            statements.extend(
                block.statements.iter().map(|stmt| {
                    var_reassigner.rebuild_statement(&rebuilder.rebuild_statement(stmt))
                }),
            );
            if let BlockEnd::Goto(target_block_id, remappings) = &block.end
                && !rebuilder.block_remapping.contains_key(target_block_id)
            {
                assert!(
                    rebuilder.rebuild_remapping(remappings).is_empty(),
                    "Remapping should be empty."
                );
                block = &lowered.blocks[*target_block_id];
                continue;
            }
            break;
        }

        let end = var_reassigner.rebuild_end(&rebuilder.rebuild_end(&block.end));
        new_blocks.alloc(Block { statements, end });
    }

    lowered.variables = var_reassigner.new_vars;
    lowered.blocks = new_blocks.build().unwrap();
    lowered
}

pub(super) fn check<'db>(actual: &Lowered<'db>, expected: &Lowered<'db>) {
    assert_eq!(actual, expected);
    for ((_, block), (_, reference)) in actual.blocks.iter().zip(expected.blocks.iter()) {
        if let (BlockEnd::Goto(_, a), BlockEnd::Goto(_, b)) = (&block.end, &reference.end) {
            assert!(a.iter().eq(b.iter()), "Goto remapping order changed");
        }
    }
}
