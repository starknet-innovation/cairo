use cairo_lang_sierra::ProgramParser;
use cairo_lang_sierra::program::{BranchTarget, Statement, StatementIdx};
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use test_case::test_case;

use super::{SharedLimb, extend, plan};
use crate::compiler::{SierraToCasmConfig, compile, compile_with_division_chains};
use crate::metadata::calc_metadata;

const SOURCE: &str = "
    type RangeCheck = RangeCheck;
    type Byte = BoundedInt<0, 255>;
    type Limb = BoundedInt<0, 15>;
    type Small = BoundedInt<0, 3>;
    type D = BoundedInt<16, 16>;
    type E = BoundedInt<4, 4>;
    type NZD = NonZero<D>;
    type NZE = NonZero<E>;
    libfunc first = bounded_int_div_rem<Byte, D>;
    libfunc second = bounded_int_div_rem<Limb, E>;
    libfunc dup = dup<Limb>;
    libfunc drop = drop<Limb>;
    libfunc discard = drop<Small>;
    libfunc save = store_temp<RangeCheck>;

    first([0], [1], [2]) -> ([0], [4], [5]);
    dup([4]) -> ([4], [6]);
    drop([4]) -> ();
    drop([5]) -> ();
    second([0], [6], [3]) -> ([0], [7], [8]);
    discard([7]) -> ();
    discard([8]) -> ();
    save([0]) -> ([0]);
    return([0]);
    main@0([0]: RangeCheck, [1]: Byte, [2]: NZD, [3]: NZE) -> (RangeCheck);
";

#[test_case("[4]", SharedLimb::Quotient)]
#[test_case("[5]", SharedLimb::Remainder)]
fn shares_one_bound(input: &str, limb: SharedLimb) {
    let s = SOURCE.replace("dup([4]) -> ([4]", &format!("dup({input}) -> ({input}"));
    let program = ProgramParser::new().parse(&s).unwrap();
    let info = ProgramRegistryInfo::new(&program).unwrap();
    let decisions = plan(&program, &info);
    assert_eq!(decisions[0], Some(limb));
    assert_eq!(decisions.iter().flatten().count(), 1);
    let meta = calc_metadata(&program, &info, Default::default()).unwrap();
    let cfg = SierraToCasmConfig { gas_usage_check: true, max_bytecode_size: usize::MAX };
    let before = compile(&program, &info, &meta, cfg).unwrap();
    let after = compile_with_division_chains(&program, &info, &meta, cfg).unwrap();
    assert_eq!(before.instructions.len(), after.instructions.len() + 1);
    assert_eq!(before.assemble().bytecode.len(), after.assemble().bytecode.len() + 1);
    assert_eq!(after.debug_info.sierra_statement_info[4].start_offset, 7);
    assert_eq!(after.debug_info.sierra_statement_info[4].end_offset, 15);
    assert_eq!(after.assemble().hints.len(), 2);
    assert_eq!(after.assemble().hints[1].0, 7);
    assert!(after.to_string().contains("[fp + -6] + 5"));
}

#[test]
fn refuses_other_entries_or_redefinitions() {
    let p = ProgramParser::new().parse(SOURCE).unwrap();
    let info = ProgramRegistryInfo::new(&p).unwrap();
    for i in 1..=4 {
        let mut p = p.clone();
        p.funcs[0].entry_point = StatementIdx(i);
        assert_eq!(plan(&p, &info)[0], None);
        let Statement::Invocation(inv) = &mut p.statements[7] else { unreachable!() };
        inv.branches[0].target = BranchTarget::Statement(StatementIdx(i));
        p.funcs[0].entry_point = StatementIdx(0);
        assert_eq!(plan(&p, &info)[0], None);
    }
    for s in [
        SOURCE.replace("second([0]", "second([9]"),
        SOURCE.replace("dup([4])", "dup([9])"),
        SOURCE.replace("dup([4])", "save([4])"),
    ] {
        let p = ProgramParser::new().parse(&s).unwrap();
        assert_eq!(plan(&p, &info)[0], None);
    }
}

#[test]
fn rejects_large_suffixes_including_overflow() {
    assert_eq!(extend(1 << 61, 1 << 61), Some(1 << 122));
    assert_eq!(extend(1 << 61, (1 << 61) + 1), None);
    assert_eq!(extend(1 << 64, 1 << 64), None);
}

#[test]
fn both_outputs_feed_separate_divisions() {
    let s = SOURCE
        .replace("drop([5]) -> ();", "")
        .replace(
            "save([0]) -> ([0]);",
            "
          second([0], [5], [9]) -> ([0], [10], [11]);
          discard([10]) -> ();
          discard([11]) -> ();
          save([0]) -> ([0]);",
        )
        .replace("[3]: NZE)", "[3]: NZE, [9]: NZE)");
    let program = ProgramParser::new().parse(&s).unwrap();
    let info = ProgramRegistryInfo::new(&program).unwrap();
    let decisions = plan(&program, &info);
    assert_eq!(decisions[0], Some(SharedLimb::Both));
    assert_eq!(decisions.iter().flatten().count(), 1);
    let meta = calc_metadata(&program, &info, Default::default()).unwrap();
    let cfg = SierraToCasmConfig { gas_usage_check: true, max_bytecode_size: usize::MAX };
    let a = compile(&program, &info, &meta, cfg).unwrap();
    let b = compile_with_division_chains(&program, &info, &meta, cfg).unwrap();
    assert_eq!(a.assemble().bytecode.len(), b.assemble().bytecode.len() + 2);
    assert_eq!(a.instructions.len(), b.instructions.len() + 2);
    assert_eq!(b.assemble().hints.len(), 3);
    assert_eq!(b.assemble().hints[1].0, 6);
    assert!(b.to_string().contains("[fp + -7] + 7"));
}

#[test]
fn unrelated_roots_can_interleave_without_exchanging_limbs() {
    let s = SOURCE
        .replace("dup([4])", "first([0], [10], [11]) -> ([0], [12], [13]); dup([4])")
        .replace(
            "save([0])",
            "
          second([0], [13], [14]) -> ([0], [15], [16]);
          drop([12]) -> ();
          discard([15]) -> ();
          discard([16]) -> ();
          save([0])",
        )
        .replace("[3]: NZE)", "[3]: NZE, [10]: Byte, [11]: NZD, [14]: NZE)");
    let p = ProgramParser::new().parse(&s).unwrap();
    let info = ProgramRegistryInfo::new(&p).unwrap();
    let decisions = plan(&p, &info);
    assert_eq!(decisions[0], Some(SharedLimb::Quotient));
    assert_eq!(decisions[1], Some(SharedLimb::Remainder));
    let meta = calc_metadata(&p, &info, Default::default()).unwrap();
    let cfg = SierraToCasmConfig { gas_usage_check: true, max_bytecode_size: usize::MAX };
    let a = compile(&p, &info, &meta, cfg).unwrap();
    let b = compile_with_division_chains(&p, &info, &meta, cfg).unwrap();
    assert_eq!(a.assemble().bytecode.len(), b.assemble().bytecode.len() + 2);
    for i in 2..=5 {
        let mut p = p.clone();
        p.funcs[0].entry_point = StatementIdx(i);
        let decisions = plan(&p, &info);
        assert_eq!(decisions[0], None);
        assert_eq!(decisions[1], None);
    }
}

#[test]
fn follows_copies_but_not_a_redefined_value() {
    let s = SOURCE
        .replace("libfunc dup = dup<Limb>;", "libfunc copy = store_temp<Limb>;")
        .replace("dup([4]) -> ([4], [6]);", "copy([4]) -> ([6]);")
        .replace("drop([4]) -> ();", "");
    let p = ProgramParser::new().parse(&s).unwrap();
    let info = ProgramRegistryInfo::new(&p).unwrap();
    assert_eq!(plan(&p, &info)[0], Some(SharedLimb::Quotient));
    let meta = calc_metadata(&p, &info, Default::default()).unwrap();
    let cfg = SierraToCasmConfig { gas_usage_check: true, max_bytecode_size: usize::MAX };
    let a = compile(&p, &info, &meta, cfg).unwrap();
    let b = compile_with_division_chains(&p, &info, &meta, cfg).unwrap();
    assert_eq!(a.assemble().bytecode.len(), b.assemble().bytecode.len() + 1);
    let p = ProgramParser::new().parse(&s.replace("copy([4])", "copy([9])")).unwrap();
    assert_eq!(plan(&p, &info)[0], None);
    assert_eq!(extend(1, 0), None);
}
