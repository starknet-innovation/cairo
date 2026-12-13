//! Carry a single, strictly widening, unsigned span reduction in the field.
//!
//! Keep the first checked addition. For one-cell elements, array_len is
//! the modular end-start distance and every pop advances by one. Before
//! using the field, require this distance to fit u64. Check the worst
//! possible total against the output type as well. With a u128 subtotal,
//! a u64 length and at most u64 per term, even the estimate is below
//! 2^129, so neither the estimate nor any prefix can wrap in felt252.
//!
//! On either failed guard, enter a separate ordinary checked loop.
//! This keeps an early arithmetic panic early. A successful guard makes
//! the final conversion infallible, but we keep its failure continuation
//! and let Sierra enforce the return type. All gas edges stay explicit.
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_sierra::ids::{ConcreteLibfuncId, ConcreteTypeId, VarId};
use cairo_lang_sierra::program::{
    GenBranchInfo, GenBranchTarget as Target, GenInvocation, GenStatement, GenericArg,
};
use cairo_lang_utils::Intern;
use salsa::Database;

use crate::db::{SierraGenGroup, sierra_concrete_long_id};
use crate::pre_sierra::{Function, Label, LabelId, LabelLongId, Statement, StatementWithLocation};
use crate::utils::{
    branch_align_libfunc_id, const_libfunc_id_by_type, drop_libfunc_id, dup_libfunc_id,
    get_libfunc_id_with_generic_arg, get_libfunc_id_without_generics as plain,
    get_libfunc_signature, jump_libfunc_id, jump_statement, rename_libfunc_id,
    simple_basic_statement as call, store_temp_libfunc_id,
};

type Line<'db> = StatementWithLocation<'db>;
type Invoke<'db> = GenInvocation<LabelId<'db>>;

fn invocation<'a, 'db>(s: &'a Line<'db>) -> Option<&'a Invoke<'db>> {
    if let Statement::Sierra(GenStatement::Invocation(i)) = &s.statement { Some(i) } else { None }
}

fn dest<'db>(inv: &Invoke<'db>) -> Option<LabelId<'db>> {
    let [ok, err] = inv.branches.as_slice() else { return None };
    let (Target::Fallthrough, Target::Statement(dst)) = (ok.target, err.target) else {
        return None;
    };
    Some(dst)
}

fn block<'db>(lines: &[Line<'db>], dst: LabelId<'db>) -> Option<usize> {
    lines.iter().position(|s| matches!(&s.statement,Statement::Label(l) if l.id==dst))
}

fn split<'db>(
    id: ConcreteLibfuncId,
    rc: &VarId,
    x: &VarId,
    success: Vec<VarId>,
    failure: Vec<VarId>,
    to: LabelId<'db>,
) -> Statement<'db> {
    Statement::Sierra(GenStatement::Invocation(GenInvocation {
        libfunc_id: id,
        args: vec![rc.clone(), x.clone()],
        branches: vec![
            GenBranchInfo { target: Target::Fallthrough, results: success },
            GenBranchInfo { target: Target::Statement(to), results: failure },
        ],
    }))
}

fn maximum(name: &str) -> Option<u128> {
    Some(match name {
        "u8" => u128::from(u8::MAX),
        "u16" => u128::from(u16::MAX),
        "u32" => u128::from(u32::MAX),
        "u64" => u128::from(u64::MAX),
        "u128" => u128::MAX,
        _ => return None,
    })
}

/// Indices and operand bindings for a closed single-accumulator loop.
struct Reduction<'a, 'db> {
    pop_pos: usize,
    add_pos: usize,
    start_success: usize,
    overflow: usize,
    empty: usize,
    out_of_gas: usize,
    after: &'a VarId,
    next: &'a VarId,
    sum: &'a VarId,
    acc1: &'a VarId,
    term: &'a VarId,
    rest: &'a VarId,
    exhausted: &'a VarId,
    failed: &'a VarId,
    add: &'a Invoke<'db>,
    elem: ConcreteTypeId,
    max: u128,
    snapshot_ty: ConcreteTypeId,
}

/// Match every operation from the header through the recursive transfer.
/// Extra uses, other effects or a changed cursor must fall back.
fn recognize<'a, 'db>(
    db: &'db dyn Database,
    f: &Function<'db>,
    entry: usize,
    copy: &'a [Line<'db>],
) -> Option<Reduction<'a, 'db>> {
    let [rc, gas_arg, cursor, acc] = f.parameters.as_slice() else { return None };
    let acc_ty = sierra_concrete_long_id(db, acc.ty.clone()).ok()?;
    let width = acc_ty.generic_id.0.as_str();
    let limit = maximum(width)?;
    let get = |i: usize| invocation(copy.get(i)?);
    let op = |i: usize, name: &str| {
        let inv = get(i)?;
        (db.lookup_concrete_lib_func(&inv.libfunc_id).generic_id.0.as_str() == name).then_some(inv)
    };
    let unary = |i: usize, name: &str, v: &VarId| {
        let inv = op(i, name)?;
        let [out] = inv.branches.as_slice() else { return None };
        let [value] = out.results.as_slice() else { return None };
        (out.target == Target::Fallthrough && inv.args.as_slice() == std::slice::from_ref(v))
            .then_some(value)
    };
    let gas = op(0, "withdraw_gas")?;
    if gas.args != [rc.id.clone(), gas_arg.id.clone()] {
        return None;
    }
    let [after, wallet] = gas.branches[0].results.as_slice() else { return None };
    op(1, "branch_align")?;
    let mut pos = 2;
    let mut snapshot = &cursor.id;
    while let Some(inner) = unary(pos, "struct_deconstruct", snapshot) {
        snapshot = inner;
        pos += 1;
    }
    let pop_pos = pos;
    let pop = op(pos, "array_snapshot_pop_front")?;
    if pop.args.as_slice() != std::slice::from_ref(snapshot) {
        return None;
    }
    let pop_id = db.lookup_concrete_lib_func(&pop.libfunc_id);
    let [GenericArg::Type(elem)] = pop_id.generic_args.as_slice() else { return None };
    let elem_ty = sierra_concrete_long_id(db, elem.clone()).ok()?;
    let max = maximum(elem_ty.generic_id.0.as_str())?;
    let snapshot_ty =
        get_libfunc_signature(db, &pop.libfunc_id).param_signatures.first()?.ty.clone();
    let [rest, boxed] = pop.branches[0].results.as_slice() else { return None };
    let empty = block(copy, dest(pop)?)?;
    let [exhausted] = pop.branches[1].results.as_slice() else { return None };
    op(pos + 1, "branch_align")?;
    let item = unary(pos + 2, "unbox", boxed)?;
    let mut amount = unary(pos + 3, "rename", item)?;
    pos += 4;
    if max >= limit {
        return None;
    }
    amount = unary(pos, "upcast", amount)?;
    pos += 1;
    let term = unary(pos, "store_temp", amount)?;
    pos += 1;
    let add_pos = pos;
    let add = op(pos, &format!("{width}_overflowing_add"))?;
    if add.args != [after.clone(), acc.id.clone(), term.clone()] {
        return None;
    }
    let overflow = block(copy, dest(add)?)?;
    let [next, sum] = add.branches[0].results.as_slice() else { return None };
    let [failed, wrapped] = add.branches[1].results.as_slice() else { return None };
    op(pos + 1, "branch_align")?;
    let refund = unary(pos + 2, "redeposit_gas", wallet)?;
    let start_success = pos + 2;
    pos += 3;
    let mut result = rest;
    while let Some(v) = unary(pos, "struct_construct", result) {
        result = v;
        pos += 1;
    }
    let rec = get(entry)?;
    let [rc1, gas1, cursor1, acc1] = rec.args.as_slice() else { return None };
    if pos + 4 != entry
        || unary(pos, "store_temp", next)? != rc1
        || unary(pos + 1, "store_temp", refund)? != gas1
        || unary(pos + 2, "store_temp", result)? != cursor1
        || unary(pos + 3, "store_temp", sum)? != acc1
    {
        return None;
    }

    let out_of_gas = block(copy, dest(gas)?)?;
    if overflow != entry + 2 || overflow + 4 >= empty || empty + 2 >= out_of_gas {
        return None;
    }
    let drops = |i: usize, v: &VarId| {
        op(i, "drop").is_some_and(|inv| inv.args.as_slice() == std::slice::from_ref(v))
    };
    if !drops(overflow + 2, wrapped)
        || !drops(overflow + 3, rest)
        || !drops(out_of_gas + 2, &acc.id)
    {
        return None;
    }
    op(overflow + 1, "branch_align")?;
    op(empty + 1, "branch_align")?;
    op(out_of_gas + 1, "branch_align")?;
    Some(Reduction {
        pop_pos,
        add_pos,
        start_success,
        overflow,
        empty,
        out_of_gas,
        after,
        next,
        sum,
        acc1,
        term,
        rest,
        exhausted,
        failed,
        add,
        elem: elem.clone(),
        max,
        snapshot_ty,
    })
}

pub(super) fn promote<'db>(
    db: &'db dyn Database,
    f: &Function<'db>,
    index: usize,
    header: LabelId<'db>,
    transfer: &[Line<'db>],
    copy: &[Line<'db>],
    budget: usize,
) -> Option<Function<'db>> {
    let [rc, _, _, acc] = f.parameters.as_slice() else { return None };
    let acc_ty = sierra_concrete_long_id(db, acc.ty.clone()).ok()?;
    let width = acc_ty.generic_id.0.as_str();
    let entry = index.checked_sub(2)?;
    let matched = recognize(db, f, entry, copy)?;
    let Reduction {
        pop_pos: _,
        add_pos,
        start_success,
        overflow,
        empty,
        out_of_gas,
        after,
        next,
        sum,
        acc1,
        term,
        rest,
        exhausted,
        failed,
        add,
        ref elem,
        max,
        ref snapshot_ty,
    } = matched;
    let loc = f.body[index].location;
    let line = |statement| Line { statement, location: loc };
    let one =
        |id, x: &VarId, y: &VarId| line(call(id, std::slice::from_ref(x), std::slice::from_ref(y)));
    let drop = |ty, v: &VarId| line(call(drop_libfunc_id(db, ty), std::slice::from_ref(v), &[]));
    let align = || line(call(branch_align_libfunc_id(db), &[], &[]));
    let mark = |id| Statement::Label(Label { id }).into_statement_without_location();
    let last = header.long(db);
    let fallback =
        LabelLongId { parent: last.parent, id: last.id.checked_mul(2)?.checked_add(1)? }.intern(db);
    let raw = plain(db, format!("{width}_to_felt252"));
    let felt = get_libfunc_signature(db, &raw).branch_signatures[0].vars[0].ty.clone();
    let length_check = plain(db, "u64_try_from_felt252");
    let mut highest = f.parameters.iter().map(|p| p.id.id).max()?;
    for l in &f.body {
        if let Some(i) = invocation(l) {
            for v in i.branches.iter().flat_map(|b| &b.results) {
                highest = highest.max(v.id);
            }
        }
    }
    let temp = VarId::new(highest.checked_add(1)?);
    let mut body = f.body[..start_success + 2].to_vec();
    // A one-cell snapshot advances by exactly one. Recheck the raw field
    // difference instead of depending solely on array_len's u32 result.
    body.push(one(store_temp_libfunc_id(db, snapshot_ty.clone()), rest, rest));
    body.push(line(call(
        dup_libfunc_id(db, snapshot_ty.clone()),
        std::slice::from_ref(rest),
        &[rest.clone(), temp.clone()],
    )));
    body.push(one(get_libfunc_id_with_generic_arg(db, "array_len", elem.clone()), &temp, &temp));
    body.push(one(plain(db, "u32_to_felt252"), &temp, &temp));
    body.push(one(store_temp_libfunc_id(db, felt.clone()), &temp, &temp));
    body.push(line(split(
        length_check,
        next,
        &temp,
        vec![next.clone(), temp.clone()],
        vec![next.clone()],
        fallback,
    )));
    body.push(align());
    let upper_failure =
        LabelLongId { parent: last.parent, id: fallback.long(db).id.checked_add(1)? }.intern(db);
    let cold_header =
        LabelLongId { parent: last.parent, id: fallback.long(db).id.checked_add(2)? }.intern(db);
    let upper = VarId::new(temp.id.checked_add(1)?);
    body.push(one(plain(db, "u64_to_felt252"), &temp, &temp));
    let limit = ConstValue::Int(max.into(), db.core_info().felt252).intern(db);
    body.push(line(call(
        const_libfunc_id_by_type(db, limit, false),
        &[],
        std::slice::from_ref(&upper),
    )));
    body.push(line(call(
        plain(db, "felt252_mul"),
        &[temp.clone(), upper.clone()],
        std::slice::from_ref(&temp),
    )));
    body.push(one(store_temp_libfunc_id(db, felt.clone()), &temp, &temp));
    body.push(line(call(
        dup_libfunc_id(db, acc.ty.clone()),
        std::slice::from_ref(sum),
        &[sum.clone(), upper.clone()],
    )));
    body.push(one(raw.clone(), &upper, &upper));
    body.push(line(call(
        plain(db, "felt252_add"),
        &[upper.clone(), temp.clone()],
        std::slice::from_ref(&temp),
    )));
    body.push(one(store_temp_libfunc_id(db, felt.clone()), &temp, &temp));
    let test_bound = if width == "u128" {
        plain(db, "u128s_from_felt252")
    } else {
        plain(db, format!("{width}_try_from_felt252"))
    };
    let mut rejected = vec![next.clone()];
    let mut lost = vec![];
    for (i, out) in
        get_libfunc_signature(db, &test_bound).branch_signatures[1].vars.iter().skip(1).enumerate()
    {
        let value = VarId::new(temp.id.checked_add(i as u64)?);
        lost.push(drop(out.ty.clone(), &value));
        rejected.push(value);
    }
    body.push(line(split(
        test_bound.clone(),
        next,
        &temp,
        vec![next.clone(), temp.clone()],
        rejected,
        upper_failure,
    )));
    body.push(align());
    body.push(drop(acc.ty.clone(), &temp));
    body.extend_from_slice(&f.body[start_success + 2..index]);
    body.extend_from_slice(&transfer[..3]);
    body.push(one(raw.clone(), acc1, &acc.id));
    let insertion = body.len();
    body.push(mark(header));
    // Only the accumulator changes representation. The same cursor,
    // gas and range-check slots cross the back edge.
    body.extend_from_slice(&copy[..add_pos]);
    body.push(one(raw, term, term));
    body.push(line(call(
        plain(db, "felt252_add"),
        &[acc.id.clone(), term.clone()],
        std::slice::from_ref(sum),
    )));
    body.push(one(rename_libfunc_id(db, rc.ty.clone()), after, next));
    body.extend_from_slice(&copy[start_success..entry - 1]);
    body.push(one(store_temp_libfunc_id(db, felt.clone()), sum, acc1));
    body.extend_from_slice(&transfer[..3]);
    body.push(one(rename_libfunc_id(db, felt.clone()), acc1, &acc.id));
    body.push(line(jump_statement(jump_libfunc_id(db), header)));
    // The exit is the only observer of the sum. The monotonically increasing
    // exact total fits iff every checked prefix fits.
    body.extend_from_slice(&copy[empty..empty + 2]);
    let cast = test_bound;
    let mut failure = vec![failed.clone()];
    let mut discard = vec![];
    for (i, output) in
        get_libfunc_signature(db, &cast).branch_signatures[1].vars.iter().skip(1).enumerate()
    {
        let v = VarId::new(temp.id.checked_add(i as u64)?);
        discard.push(drop(output.ty.clone(), &v));
        failure.push(v);
    }
    body.push(line(split(
        cast,
        after,
        &acc.id,
        vec![after.clone(), acc.id.clone()],
        failure,
        dest(add)?,
    )));
    body.push(align());
    body.extend_from_slice(&copy[empty + 2..out_of_gas]);
    body.extend_from_slice(&copy[overflow..overflow + 2]);
    body.extend(discard);
    body.push(drop(snapshot_ty.clone(), exhausted));
    body.extend_from_slice(&copy[overflow + 4..empty]);
    body.extend_from_slice(&copy[out_of_gas..out_of_gas + 2]);
    body.push(drop(felt.clone(), &acc.id));
    body.extend_from_slice(&copy[out_of_gas + 3..]);
    // Each failure arm reconstructs the original four arguments. Jump
    // only after placing all arguments on the stack in canonical order.
    body.push(mark(fallback));
    body.push(align());
    body.extend_from_slice(&f.body[start_success + 2..index]);
    body.extend_from_slice(transfer);
    body.push(line(jump_statement(jump_libfunc_id(db), cold_header)));
    body.push(mark(upper_failure));
    body.push(align());
    body.extend(lost);
    body.extend_from_slice(&f.body[start_success + 2..index]);
    body.extend_from_slice(transfer);
    body.push(mark(cold_header));
    let mut cold = copy.to_vec();
    // Reserve three consecutive labels for the optional chunk loop.
    let shift = cold_header.long(db).id.checked_add(4)?;
    let rename = |id: &mut LabelId<'db>| -> Option<()> {
        *id =
            LabelLongId { parent: last.parent, id: shift.checked_add(id.long(db).id)? }.intern(db);
        Some(())
    };
    for row in &mut cold {
        match &mut row.statement {
            Statement::Label(l) => rename(&mut l.id)?,
            Statement::Sierra(GenStatement::Invocation(i)) => {
                for b in &mut i.branches {
                    if let Target::Statement(label) = &mut b.target {
                        rename(label)?;
                    }
                }
            }
            _ => (),
        }
    }
    let mut back = transfer.to_vec();
    back.push(line(jump_statement(jump_libfunc_id(db), cold_header)));
    cold.splice(entry..entry + 2, back);
    body.extend(cold);
    body.extend_from_slice(&f.body[index + 2..]);
    let count = |code: &[Line<'db>]| {
        code.iter().filter(|l| matches!(l.statement, Statement::Sierra(_))).count()
    };
    let limit = count(&f.body).checked_add(budget)?;
    let spare = limit.checked_sub(count(&body))?;
    let width = crate::db::reduction_width(db);
    if width > 1 {
        let plan = ChunkPlan { f, index, copy, transfer, matched, cold_header, temp, felt };
        for group in [16, 8] {
            if group <= width
                && let Some(rows) = plan.emit(db, group)
                && count(&rows) <= spare
            {
                body.splice(insertion..insertion, rows);
                break;
            }
        }
    }
    Some(Function { body, ..f.clone() })
}

/// Optional prefix of the scalar steady state. All three new labels live
/// between the cold header and the renamed cold blocks. No new label may
/// appear in the copied out-of-gas path.
struct ChunkPlan<'a, 'db> {
    f: &'a Function<'db>,
    index: usize,
    copy: &'a [Line<'db>],
    transfer: &'a [Line<'db>],
    matched: Reduction<'a, 'db>,
    cold_header: LabelId<'db>,
    temp: VarId,
    felt: ConcreteTypeId,
}

impl<'db> ChunkPlan<'_, 'db> {
    fn emit(&self, db: &'db dyn Database, group: usize) -> Option<Vec<Line<'db>>> {
        let Self { f, index, copy, transfer, matched, cold_header, temp, felt } = self;
        let [_, _, _, acc] = f.parameters.as_slice() else { return None };
        let entry = index.checked_sub(2)?;
        let Reduction {
            pop_pos, start_success, out_of_gas, after, next, acc1, rest, ref elem, ..
        } = *matched;
        let loc = f.body[*index].location;
        let line = |statement| Line { statement, location: loc };
        let one = |id, x: &VarId, y: &VarId| {
            line(call(id, std::slice::from_ref(x), std::slice::from_ref(y)))
        };
        let align = || line(call(branch_align_libfunc_id(db), &[], &[]));
        let mark = |id| Statement::Label(Label { id }).into_statement_without_location();
        let last = cold_header.long(db);
        let mut body = vec![];
        use cairo_lang_sierra::program::ConcreteTypeLongId;

        use crate::db::SierraGeneratorTypeLongId;
        use crate::utils::{struct_deconstruct_libfunc_id, unbox_libfunc_id};

        let label = |offset| {
            Some(
                LabelLongId {
                    parent: last.parent,
                    id: cold_header.long(db).id.checked_add(offset)?,
                }
                .intern(db),
            )
        };
        let vector = label(1)?;
        let remainder = label(2)?;
        let no_gas = label(3)?;
        let mut generic_args = vec![GenericArg::UserType("Tuple".into())];
        generic_args.extend(std::iter::repeat_n(GenericArg::Type(elem.clone()), group));
        let tuple = db.intern_concrete_type(SierraGeneratorTypeLongId::Regular(
            ConcreteTypeLongId { generic_id: "Struct".into(), generic_args }.into(),
        ));
        let multi =
            get_libfunc_id_with_generic_arg(db, "array_snapshot_multi_pop_front", tuple.clone());
        let pop = invocation(&copy[pop_pos])?;
        let [snapshot] = pop.args.as_slice() else { return None };
        let mut gas = copy[0].clone();
        let Statement::Sierra(GenStatement::Invocation(i)) = &mut gas.statement else {
            return None;
        };
        i.branches[1].target = Target::Statement(no_gas);
        body.push(mark(vector));
        body.push(gas);
        body.extend_from_slice(&copy[1..pop_pos]);
        body.push(line(split(
            multi,
            after,
            snapshot,
            vec![next.clone(), rest.clone(), temp.clone()],
            vec![next.clone(), rest.clone()],
            remainder,
        )));
        body.push(align());
        body.push(one(unbox_libfunc_id(db, tuple.clone()), temp, temp));
        let elements = (0..group)
            .map(|i| Some(VarId::new(temp.id.checked_add(i as u64)?)))
            .collect::<Option<Vec<_>>>()?;
        body.push(line(call(
            struct_deconstruct_libfunc_id(db, tuple).ok()?,
            std::slice::from_ref(temp),
            &elements,
        )));
        // The original span headroom check applies to every prefix, including
        // prefixes in this tuple. Each load is an exact unsigned conversion.
        let word = sierra_concrete_long_id(db, elem.clone()).ok()?;
        let embed = plain(db, format!("{}_to_felt252", word.generic_id.0));
        for value in &elements {
            body.push(one(embed.clone(), value, value));
            body.push(one(store_temp_libfunc_id(db, felt.clone()), value, value));
            body.push(line(call(
                plain(db, "felt252_add"),
                &[acc.id.clone(), value.clone()],
                std::slice::from_ref(&acc.id),
            )));
            body.push(one(store_temp_libfunc_id(db, felt.clone()), &acc.id, &acc.id));
        }
        let stack = |body: &mut Vec<Line<'db>>| {
            body.extend_from_slice(&copy[start_success..entry - 1]);
            body.push(one(store_temp_libfunc_id(db, felt.clone()), &acc.id, acc1));
            body.extend_from_slice(&transfer[..3]);
            body.push(one(rename_libfunc_id(db, felt.clone()), acc1, &acc.id));
        };
        stack(&mut body);
        body.push(line(jump_statement(jump_libfunc_id(db), vector)));
        body.push(mark(no_gas));
        body.push(align());
        body.push(line(call(
            drop_libfunc_id(db, felt.clone()),
            std::slice::from_ref(&acc.id),
            &[],
        )));
        let abort = &copy[out_of_gas + 3..];
        let ret = abort
            .iter()
            .position(|s| matches!(s.statement, Statement::Sierra(GenStatement::Return(_))))?;
        for row in &abort[..=ret] {
            if matches!(row.statement, Statement::Label(_))
                || invocation(row)
                    .is_some_and(|i| i.branches.iter().any(|b| b.target != Target::Fallthrough))
            {
                return None;
            }
            body.push(row.clone());
        }
        body.push(mark(remainder));
        body.push(align());
        stack(&mut body);

        Some(body)
    }
}
