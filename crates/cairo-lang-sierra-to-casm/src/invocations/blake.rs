mod chunk;
use cairo_lang_casm::cell_expression::CellExpression;
use cairo_lang_casm::cell_ref;
use cairo_lang_casm::hints::CoreHint;
use cairo_lang_casm::instructions::{Blake2sCompressInstruction, Instruction, InstructionBody};
use cairo_lang_casm::operand::ResOperand;
use cairo_lang_sierra::extensions::blake::BlakeConcreteLibfunc;

use super::{CompiledInvocation, CompiledInvocationBuilder, InvocationError};
use crate::references::ReferenceExpression;

/// Builds instructions for Sierra BLAKE2s operations.
pub fn build(
    libfunc: &BlakeConcreteLibfunc,
    builder: CompiledInvocationBuilder<'_>,
) -> Result<CompiledInvocation, InvocationError> {
    match libfunc {
        BlakeConcreteLibfunc::Blake2sChainChunk(chunk) => chunk::build(builder, chunk.rounds()),
        BlakeConcreteLibfunc::Blake2sChain(_) => build_chain(builder),
        BlakeConcreteLibfunc::Blake2sCompress(_)
        | BlakeConcreteLibfunc::Blake2sCompressGuarantees(_) => build_compress(builder, false),
        BlakeConcreteLibfunc::Blake2sFinalize(_)
        | BlakeConcreteLibfunc::Blake2sFinalizeGuarantees(_) => build_compress(builder, true),
    }
}

/// Only a target that enforces the full checked transition may opt in.
fn build_chain(
    builder: CompiledInvocationBuilder<'_>,
) -> Result<CompiledInvocation, InvocationError> {
    if !cfg!(feature = "perseverance-blake-chain") {
        return Err(InvocationError::NotImplementedStr {
            invocation: builder.invocation.clone(),
            message: "blake2s_chain requires the Perseverance chain extension".into(),
        });
    }
    let [desc, pairs] = builder.try_get_refs()?;
    let [start, end] = pairs.try_unpack()?;
    let (Some(descriptor), Some(start), Some(end)) =
        (desc.try_unpack_single()?.to_deref(), start.to_deref(), end.to_deref())
    else {
        return Err(InvocationError::InvalidReferenceExpressionForArgument);
    };
    let hint =
        CoreHint::AllocConstantSize { dst: cell_ref!([ap]), size: ResOperand::Immediate(5.into()) };
    let instruction = Instruction {
        hints: vec![hint.into()],
        body: InstructionBody::Blake2sChain { descriptor, start, end },
        inc_ap: true,
    };
    let output = ReferenceExpression::from_cell(CellExpression::Deref(cell_ref!([ap - 1])));
    Ok(builder.build(vec![instruction], vec![], [[output].into_iter()].into_iter()))
}

/// Handles instructions for blake2s compression.
fn build_compress(
    builder: CompiledInvocationBuilder<'_>,
    finalize: bool,
) -> Result<CompiledInvocation, InvocationError> {
    let [Some(state), Some(byte_count), Some(message)] =
        builder.try_get_single_cells()?.map(CellExpression::to_deref)
    else {
        return Err(InvocationError::InvalidReferenceExpressionForArgument);
    };
    let hints = vec![
        CoreHint::AllocConstantSize { dst: cell_ref!([ap]), size: ResOperand::Immediate(8.into()) }
            .into(),
    ];
    let compress = Blake2sCompressInstruction { state, byte_count, message, finalize };
    let instruction =
        Instruction { hints, body: InstructionBody::Blake2sCompress(compress), inc_ap: true };
    let fixed_output = ReferenceExpression::from_cell(CellExpression::Deref(cell_ref!([ap - 1])));
    Ok(builder.build(vec![instruction], vec![], [[fixed_output].into_iter()].into_iter()))
}
