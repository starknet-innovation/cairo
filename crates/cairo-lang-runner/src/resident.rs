//! Reusable immutable input to the default Starknet VM invocation. The wrapper,
//! mutable hint dictionaries, VM and all Starknet state belong to a single call.

use cairo_lang_casm::hints::Hint;
use cairo_lang_casm::instructions::Instruction;
use cairo_lang_sierra_to_casm::compiler::CairoProgram;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use cairo_vm::types::relocatable::MaybeRelocatable;
use starknet_types_core::felt::Felt as Felt252;

use super::{HintsDict, build_hints_dict, hint_to_hint_params};

pub(super) struct Body {
    data: Vec<MaybeRelocatable>,
    hints: HintsDict,
    by_name: UnorderedHashMap<String, Hint>,
}

impl Body {
    pub(super) fn new(program: &CairoProgram) -> Self {
        // Includes constant segments, with the ordinary ret separators.
        let assembled = program.assemble();
        let data =
            assembled.bytecode.iter().map(Felt252::from).map(MaybeRelocatable::from).collect();
        let (hints, by_name) = build_hints_dict(&assembled.hints);
        Self { data, hints, by_name }
    }

    pub(super) fn wrap(&self, header: &[Instruction], footer: &[Instruction]) -> Self {
        let wrapper_words = header.iter().chain(footer).map(|i| i.body.op_size()).sum::<usize>();
        let mut data = Vec::with_capacity(wrapper_words + self.data.len());
        let mut hints = HintsDict::with_capacity(self.hints.len() + header.len());
        let mut by_name = self.by_name.clone();
        for instruction in header {
            if !instruction.hints.is_empty() {
                let params = instruction
                    .hints
                    .iter()
                    .map(|hint| {
                        let param = hint_to_hint_params(hint);
                        // build_hints_dict visits the header first and the body last.
                        // Preserve the final writer even if two hints have the same name.
                        if !self.by_name.contains_key(&param.code) {
                            by_name.insert(param.code.clone(), hint.clone());
                        }
                        param
                    })
                    .collect();
                hints.insert(data.len(), params);
            }
            data.extend(
                instruction
                    .assemble()
                    .encode()
                    .iter()
                    .map(Felt252::from)
                    .map(MaybeRelocatable::from),
            );
        }
        let offset = data.len();
        hints.extend(self.hints.iter().map(|(&pc, entries)| (offset + pc, entries.clone())));
        data.extend_from_slice(&self.data);
        for instruction in footer {
            assert!(instruction.hints.is_empty(), "Footer instructions must not have hints.");
            data.extend(
                instruction
                    .assemble()
                    .encode()
                    .iter()
                    .map(Felt252::from)
                    .map(MaybeRelocatable::from),
            );
        }
        Self { data, hints, by_name }
    }

    pub(super) fn into_parts(
        self,
    ) -> (Vec<MaybeRelocatable>, HintsDict, UnorderedHashMap<String, Hint>) {
        (self.data, self.hints, self.by_name)
    }
}

#[cfg(test)]
mod test {
    use cairo_lang_casm::casm;
    use cairo_lang_sierra_to_casm::compiler::{CairoProgramDebugInfo, ConstSegment, ConstsInfo};

    use super::*;

    #[test]
    fn wrapper_matches_full_assembly() {
        let mut consts_info = ConstsInfo::default();
        consts_info
            .segments
            .insert(0, ConstSegment { values: vec![(-5).into(), 7.into()], ..Default::default() });
        consts_info.segments.insert(
            1,
            ConstSegment { values: vec![11.into()], segment_offset: 3, ..Default::default() },
        );
        consts_info.total_segments_size = 5;
        let program = CairoProgram {
            instructions: casm! {
                [ap] = (-5), ap++;
                %{ memory[ap] = 13 < memory[ap - 1] %}
                ap += 1;
                %{ (memory[ap], memory[ap + 1]) = divmod(memory[ap - 1], memory[ap - 2]) %}
                ap += 2;
                ret;
            }
            .instructions,
            consts_info,
            debug_info: CairoProgramDebugInfo { sierra_statement_info: vec![] },
        };
        let body = Body::new(&program);
        let header = casm! {
            [ap] = 123, ap++;
            %{ memory[ap] = 13 < memory[ap - 1] %}
            ap += 1;
            %{ memory[ap] = 21 < memory[ap - 1] %}
            ap += 1;
        }
        .instructions;
        for len in [0, 1, 3, 2, 0] {
            let header = &header[..len];
            let footer = casm! { ret; }.instructions;
            let expected = program.assemble_ex(header, &footer);
            let (hints, by_name) = build_hints_dict(&expected.hints);
            let mut actual = body.wrap(header, &footer);
            assert_eq!(
                actual.data,
                expected
                    .bytecode
                    .iter()
                    .map(Felt252::from)
                    .map(MaybeRelocatable::from)
                    .collect::<Vec<_>>()
            );
            assert_eq!(actual.hints, hints);
            assert_eq!(actual.by_name, by_name);
            // Mutations to the VM inputs cannot affect any later invocation.
            actual.data.clear();
            actual.hints.clear();
            actual.by_name.clear();
        }
    }
}
