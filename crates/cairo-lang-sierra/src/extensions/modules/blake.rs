use num_bigint::BigInt;

use super::array::ArrayType;
use super::bounded_int::bounded_int_guarantee_ty;
use super::boxing::box_ty;
use super::int::unsigned::{Uint16Type, Uint32Type};
use super::range_check::RangeCheckType;
use super::snapshot::snapshot_ty;
use super::utils::fixed_size_array_ty;
use crate::define_libfunc_hierarchy;
use crate::extensions::lib_func::{
    LibfuncSignature, OutputVarInfo, ParamSignature, SierraApChange,
    SignatureSpecializationContext, SpecializationContext,
};
use crate::extensions::{
    NamedLibfunc, NamedType, NoGenericArgsGenericLibfunc, NoGenericArgsGenericType,
    OutputVarReferenceInfo, SignatureBasedConcreteLibfunc, SpecializationError,
    args_as_single_value,
};
use crate::ids::GenericTypeId;
use crate::program::GenericArg;

/// Type for the state of the Blake2s.
#[derive(Default)]
pub struct Blake2sState {}
impl NoGenericArgsGenericType for Blake2sState {
    const ID: GenericTypeId = GenericTypeId::new_inline("Blake2sState");
    const STORABLE: bool = true;
    const DUPLICATABLE: bool = true;
    const DROPPABLE: bool = true;
    const ZERO_SIZED: bool = false;
}

define_libfunc_hierarchy! {
    pub enum BlakeLibfunc {
        Blake2sChainChunk(Blake2sChainChunkLibfunc),
        Blake2sChain(Blake2sChainLibFunc),
        Blake2sCompress(Blake2sCompressLibFunc),
        Blake2sFinalize(Blake2sFinalizeLibFunc),
        Blake2sCompressGuarantees(Blake2sCompressGuaranteesLibFunc),
        Blake2sFinalizeGuarantees(Blake2sFinalizeGuaranteesLibFunc),
    }, BlakeConcreteLibfunc
}

/// Experimental SHRiNCS chain. The target checks the descriptor, pair
/// cursor, native compression inputs, reductions and final five words.
#[derive(Default)]
pub struct Blake2sChainLibFunc {}
impl NoGenericArgsGenericLibfunc for Blake2sChainLibFunc {
    const STR_ID: &'static str = "blake2s_chain";

    fn specialize_signature(
        &self,
        context: &dyn SignatureSpecializationContext,
    ) -> Result<LibfuncSignature, SpecializationError> {
        let word = context.get_concrete_type(Uint32Type::id(), &[])?;
        let words = |count| fixed_size_array_ty(context, word.clone(), count);
        let descriptor = box_ty(context, words(12)?)?;
        let pairs =
            snapshot_ty(context, context.get_wrapped_concrete_type(ArrayType::id(), words(10)?)?)?;
        let output = box_ty(context, words(5)?)?;
        Ok(LibfuncSignature::new_non_branch(
            vec![descriptor, pairs],
            vec![OutputVarInfo {
                ty: output,
                ref_info: OutputVarReferenceInfo::NewTempVar { idx: 0 },
            }],
            SierraApChange::Known { new_vars_only: true },
        ))
    }
}

/// Libfunc for the Blake2s compress function.
#[derive(Default)]
pub struct Blake2sCompressLibFunc {}
impl NoGenericArgsGenericLibfunc for Blake2sCompressLibFunc {
    const STR_ID: &'static str = "blake2s_compress";

    fn specialize_signature(
        &self,
        context: &dyn SignatureSpecializationContext,
    ) -> Result<LibfuncSignature, SpecializationError> {
        blake2s_signature(context)
    }
}

/// Libfunc for the Blake2s finalize function.
#[derive(Default)]
pub struct Blake2sFinalizeLibFunc {}
impl NoGenericArgsGenericLibfunc for Blake2sFinalizeLibFunc {
    const STR_ID: &'static str = "blake2s_finalize";

    fn specialize_signature(
        &self,
        context: &dyn SignatureSpecializationContext,
    ) -> Result<LibfuncSignature, SpecializationError> {
        blake2s_signature(context)
    }
}

/// Helper creating the signature for `blake2s_compress` and
/// `blake2s_finalize`.
fn blake2s_signature(
    context: &dyn SignatureSpecializationContext,
) -> Result<LibfuncSignature, SpecializationError> {
    let u32_ty = context.get_concrete_type(Uint32Type::id(), &[])?;
    let state = box_ty(context, fixed_size_array_ty(context, u32_ty.clone(), 8)?)?;
    let msg_ty = box_ty(context, fixed_size_array_ty(context, u32_ty.clone(), 16)?)?;
    Ok(LibfuncSignature::new_non_branch(
        vec![state.clone(), u32_ty, msg_ty],
        vec![OutputVarInfo { ty: state, ref_info: OutputVarReferenceInfo::NewTempVar { idx: 0 } }],
        SierraApChange::Known { new_vars_only: true },
    ))
}

/// Libfunc for the Blake2s compress function with guarantee message.
#[derive(Default)]
pub struct Blake2sCompressGuaranteesLibFunc {}
impl NoGenericArgsGenericLibfunc for Blake2sCompressGuaranteesLibFunc {
    const STR_ID: &'static str = "blake2s_compress_guarantees";

    fn specialize_signature(
        &self,
        context: &dyn SignatureSpecializationContext,
    ) -> Result<LibfuncSignature, SpecializationError> {
        blake2s_guarantees_signature(context)
    }
}

/// Libfunc for the Blake2s finalize function with guarantee message.
#[derive(Default)]
pub struct Blake2sFinalizeGuaranteesLibFunc {}
impl NoGenericArgsGenericLibfunc for Blake2sFinalizeGuaranteesLibFunc {
    const STR_ID: &'static str = "blake2s_finalize_guarantees";

    fn specialize_signature(
        &self,
        context: &dyn SignatureSpecializationContext,
    ) -> Result<LibfuncSignature, SpecializationError> {
        blake2s_guarantees_signature(context)
    }
}

/// Helper creating the signature for `blake2s_compress_guarantees` and
/// `blake2s_finalize_guarantees`.
fn blake2s_guarantees_signature(
    context: &dyn SignatureSpecializationContext,
) -> Result<LibfuncSignature, SpecializationError> {
    let u32_ty = context.get_concrete_type(Uint32Type::id(), &[])?;
    let state = box_ty(context, fixed_size_array_ty(context, u32_ty.clone(), 8)?)?;
    let msg_ty = u32_guarantee_message_ty(context)?;
    Ok(LibfuncSignature::new_non_branch(
        vec![state.clone(), u32_ty, msg_ty],
        vec![OutputVarInfo { ty: state, ref_info: OutputVarReferenceInfo::NewTempVar { idx: 0 } }],
        SierraApChange::Known { new_vars_only: true },
    ))
}

/// Returns the type for a boxed array of 16 u32 guarantees.
fn u32_guarantee_message_ty(
    context: &dyn SignatureSpecializationContext,
) -> Result<crate::ids::ConcreteTypeId, SpecializationError> {
    let u32_guarantee_ty = bounded_int_guarantee_ty(context, BigInt::ZERO, BigInt::from(u32::MAX))?;
    box_ty(context, fixed_size_array_ty(context, u32_guarantee_ty, 16)?)
}

/// A bounded run of regular SHRiNCS steps with no absorbing nodes.
/// Unlike the target-specific dynamic chain, this expands to ordinary CASM.
#[derive(Default)]
pub struct Blake2sChainChunkLibfunc {}

pub struct ConcreteChainChunk {
    signature: LibfuncSignature,
    rounds: u8,
}

impl ConcreteChainChunk {
    pub fn rounds(&self) -> u8 {
        self.rounds
    }
}

impl SignatureBasedConcreteLibfunc for ConcreteChainChunk {
    fn signature(&self) -> &LibfuncSignature {
        &self.signature
    }
}

fn chunk_length(args: &[GenericArg]) -> Result<u8, SpecializationError> {
    match u8::try_from(args_as_single_value(args)?) {
        Ok(n @ 1..=8) => Ok(n),
        _ => Err(SpecializationError::UnsupportedGenericArg),
    }
}

impl NamedLibfunc for Blake2sChainChunkLibfunc {
    const STR_ID: &'static str = "blake2s_chain_chunk";
    type Concrete = ConcreteChainChunk;

    fn specialize_signature(
        &self,
        context: &dyn SignatureSpecializationContext,
        args: &[GenericArg],
    ) -> Result<LibfuncSignature, SpecializationError> {
        chunk_length(args)?;
        let rc = context.get_concrete_type(RangeCheckType::id(), &[])?;
        let word = context.get_concrete_type(Uint32Type::id(), &[])?;
        let narrow = context.get_concrete_type(Uint16Type::id(), &[])?;
        let words = |count| box_ty(context, fixed_size_array_ty(context, word.clone(), count)?);
        let mut inputs = vec![
            ParamSignature::new(rc.clone()).with_allow_add_const(),
            ParamSignature::new(words(8)?),
            ParamSignature::new(word.clone()),
            ParamSignature::new(narrow.clone()),
        ];
        // Address halves and the four low node limbs.
        inputs.extend((0..6).map(|_| ParamSignature::new(word.clone())));
        inputs.push(ParamSignature::new(narrow));
        Ok(LibfuncSignature::new_non_branch_ex(
            inputs,
            vec![
                OutputVarInfo::new_builtin(rc),
                OutputVarInfo {
                    ty: words(5)?,
                    ref_info: OutputVarReferenceInfo::NewTempVar { idx: 0 },
                },
            ],
            SierraApChange::Known { new_vars_only: false },
        ))
    }

    fn specialize(
        &self,
        context: &dyn SpecializationContext,
        args: &[GenericArg],
    ) -> Result<Self::Concrete, SpecializationError> {
        Ok(ConcreteChainChunk {
            signature: self.specialize_signature(context, args)?,
            rounds: chunk_length(args)?,
        })
    }
}
