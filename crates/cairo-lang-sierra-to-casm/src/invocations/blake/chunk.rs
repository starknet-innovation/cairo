//! Straight-line checked SHRiNCS steps. No extension opcode or trusted arithmetic hint.
use cairo_lang_casm::ap_change::ApplyApChange;
use cairo_lang_casm::builder::{CasmBuilder, Var};
use cairo_lang_casm::casm_build_extend;
use cairo_lang_sierra::extensions::gas::CostTokenType;

use crate::invocations::{
    BuiltinInfo, CompiledInvocation, CompiledInvocationBuilder, CostValidationInfo,
    InvocationError, add_input_variables,
};

/// Constrain x = q*m+r, q < 2^128, 0 <= r < m. The largest product is
/// below 2^153 and x fits 64 bits, so the field equality cannot wrap.
fn split(casm: &mut CasmBuilder, rc: Var, x: Var, m: u128) -> (Var, Var) {
    casm_build_extend! {casm,
        const modulus = m;
        const shift = u128::MAX - (m - 1);
        tempvar q;
        tempvar r;
        hint DivMod { lhs: x, rhs: modulus } into { quotient: q, remainder: r };
        assert q = *(rc++);
        assert r = *(rc++);
        tempvar shifted = r + shift;
        assert shifted = *(rc++);
        tempvar product = q * modulus;
        assert x = product + r;
    };
    (q, r)
}

fn boxed<const N: usize>(casm: &mut CasmBuilder, words: [Var; N]) -> Var {
    casm_build_extend! {casm,
        const size = N;
        tempvar ptr;
        hint AllocConstantSize { size: size } into { dst: ptr };
    };
    let cursor = casm.duplicate_var(ptr);
    for word in words {
        casm.buffer_write_and_inc(cursor, word);
    }
    ptr
}

pub(super) fn build(
    builder: CompiledInvocationBuilder<'_>,
    n: u8,
) -> Result<CompiledInvocation, InvocationError> {
    let inputs = builder.try_get_single_cells()?;
    for input in inputs {
        if !input.clone().apply_known_ap_change(27 * usize::from(n) + 2) {
            return Err(InvocationError::IntegerOverflow);
        }
    }
    let [rc, iv, header, cursor, lo, hi, a, b, c, d, high] = inputs;
    let mut casm = CasmBuilder::with_capacity(48 * usize::from(n) + 6, 0);
    add_input_variables! {casm,
        buffer(9 * i16::from(n)) rc;
        deref iv;
        deref header;
        deref cursor;
        deref lo;
        deref hi;
        deref a;
        deref b;
        deref c;
        deref d;
        deref high;
    };
    let start = casm.duplicate_var(rc);
    casm_build_extend! {casm,
        const zero_value = 0;
        const length = 64;
        const high_factor = 256;
        const limb = 1_u64 << 32;
        const scale = 1_u32 << 25;
        tempvar zero = zero_value;
        tempvar count = length;
    };
    let mut node = [a, b, c, d, high];
    for i in 0..n {
        let [a, b, c, d, high] = node;
        // Both cursor and the first high limb are u16. Subsequent highs
        // are bits. The header therefore fits u32 even for arbitrary inputs.
        let pos = if i == 0 {
            cursor
        } else {
            casm_build_extend! {casm,
                const delta = 2 * i;
                tempvar pos = cursor + delta;
            };
            pos
        };
        casm_build_extend! {casm,
            tempvar scaled = high * high_factor;
            tempvar upper = pos + scaled;
        };
        let message = boxed(
            &mut casm,
            [header, upper, lo, hi, a, b, c, d, zero, zero, zero, zero, zero, zero, zero, zero],
        );
        let hash = casm.blake2s_finalize(iv, count, message);
        casm_build_extend! {casm,
            tempvar a = hash[0];
            tempvar b = hash[1];
            tempvar c = hash[2];
            tempvar d = hash[3];
            tempvar e = hash[4];
            tempvar f = hash[5];
            tempvar shifted = f * limb;
            tempvar wide = e + shifted;
        };
        let (_, low) = split(&mut casm, rc, d, 1 << 25);
        let (_, residue) = split(&mut casm, rc, wide, 135);
        let (high, coefficient) = split(&mut casm, rc, residue, 128);
        casm_build_extend! {casm,
            tempvar top = coefficient * scale;
            tempvar packed = low + top;
        };
        node = [a, b, c, packed, high];
    }
    let output = boxed(&mut casm, node);
    Ok(builder.build_from_casm_builder(
        casm,
        [("Fallthrough", &[&[rc], &[output]], None)],
        CostValidationInfo {
            builtin_infos: vec![BuiltinInfo {
                cost_token_ty: CostTokenType::RangeCheck,
                start,
                end: rc,
            }],
            ..Default::default()
        },
    ))
}
