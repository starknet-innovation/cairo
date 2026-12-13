//! Two consumers of the same validated CASM instruction stream.

use cairo_lang_casm::instructions::Instruction;

use super::{
    CairoProgram, CairoProgramDebugInfo, ConstsInfo, SierraStatementDebugInfo,
    StatementKindDebugInfo,
};
use crate::relocations::{Relocation, RelocationEntry, relocate_instructions};

pub(super) trait Output {
    type Product;

    fn new(num_statements: usize) -> Self;

    /// Appends the instructions for one statement and returns the next word offset.
    fn emit(
        &mut self,
        start_offset: usize,
        instructions: impl IntoIterator<Item = Instruction>,
        relocations: Vec<RelocationEntry>,
        debug: impl FnOnce() -> StatementKindDebugInfo,
    ) -> usize;

    fn finish(self, code_size: usize, consts_info: ConstsInfo) -> Self::Product;
}

pub(super) struct FullProgram {
    instructions: Vec<Instruction>,
    relocations: Vec<RelocationEntry>,
    statements: Vec<SierraStatementDebugInfo>,
}

impl Output for FullProgram {
    type Product = CairoProgram;

    fn new(num_statements: usize) -> Self {
        Self {
            instructions: Vec::new(),
            relocations: Vec::new(),
            statements: Vec::with_capacity(num_statements),
        }
    }

    fn emit(
        &mut self,
        start_offset: usize,
        instructions: impl IntoIterator<Item = Instruction>,
        relocations: Vec<RelocationEntry>,
        debug: impl FnOnce() -> StatementKindDebugInfo,
    ) -> usize {
        let instruction_idx = self.instructions.len();
        for mut entry in relocations {
            entry.instruction_idx += instruction_idx;
            self.relocations.push(entry);
        }
        self.instructions.extend(instructions);
        let mut end_offset = start_offset;
        for instruction in &self.instructions[instruction_idx..] {
            end_offset += instruction.body.op_size();
        }
        self.statements.push(SierraStatementDebugInfo {
            start_offset,
            end_offset,
            instruction_idx,
            additional_kind_info: debug(),
        });
        end_offset
    }

    fn finish(mut self, _code_size: usize, consts_info: ConstsInfo) -> CairoProgram {
        relocate_instructions(
            &self.relocations,
            &self.statements,
            &consts_info,
            &mut self.instructions,
        );
        CairoProgram {
            instructions: self.instructions,
            consts_info,
            debug_info: CairoProgramDebugInfo { sierra_statement_info: self.statements },
        }
    }
}

/// Only instructions taking a relocation need to survive until offsets are known.
pub(super) struct InstructionSize {
    offsets: Vec<usize>,
    pending: Vec<(usize, Relocation, Instruction)>,
}

impl Output for InstructionSize {
    type Product = usize;

    fn new(num_statements: usize) -> Self {
        Self { offsets: Vec::with_capacity(num_statements), pending: Vec::new() }
    }

    fn emit(
        &mut self,
        start_offset: usize,
        instructions: impl IntoIterator<Item = Instruction>,
        relocations: Vec<RelocationEntry>,
        _debug: impl FnOnce() -> StatementKindDebugInfo,
    ) -> usize {
        self.offsets.push(start_offset);
        let mut offset = start_offset;
        let mut relocations = relocations.into_iter().peekable();
        for (idx, instruction) in instructions.into_iter().enumerate() {
            let size = instruction.body.op_size();
            if let Some(entry) = relocations.next_if(|entry| entry.instruction_idx == idx) {
                self.pending.push((offset, entry.relocation, instruction));
            }
            offset += size;
        }
        assert!(relocations.next().is_none(), "Invalid relocation index or order.");
        offset
    }

    fn finish(self, code_size: usize, consts_info: ConstsInfo) -> usize {
        for (offset, relocation, mut instruction) in self.pending {
            // Relocation adds a displacement to an existing immediate. It cannot change the
            // operand kind and hence cannot affect instruction size. Keep all relocation checks.
            let size = instruction.body.op_size();
            relocation.apply_with_offsets(
                offset,
                |idx| self.offsets[idx.0],
                code_size,
                &consts_info,
                &mut instruction,
            );
            assert_eq!(instruction.body.op_size(), size, "Relocation changed instruction size.");
        }
        code_size
    }
}
