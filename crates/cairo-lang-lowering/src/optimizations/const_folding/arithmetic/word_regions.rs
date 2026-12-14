//! Accumulate two unsigned limbs independently. The low split supplies
//! the entire carry (or the complement of the borrow). A single high
//! split then decides whether the mathematical result fits a u256.
use std::cell::OnceCell;

use cairo_lang_defs::ids::{ModuleItemId, NamedLanguageElementId};
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{self, CorelibSemantic};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::{ConstValue, ConstValueId};
use cairo_lang_semantic::items::functions::{GenericFunctionId, ImplGenericFunctionId};
use cairo_lang_semantic::items::imp::ImplLongId;
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_semantic::items::structure::StructSemantic;
use cairo_lang_semantic::{
    ConcreteTypeId, ConcreteVariant, GenericArgumentId, MatchArmSelector, TypeId, TypeLongId,
};
use cairo_lang_utils::Intern;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_bigint::BigInt;
use salsa::Database;

use super::{Node, Operation, Target, wide};
use crate::analysis::DefLocation;
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{FunctionId, FunctionLongId, LocationId, SemanticFunctionIdEx};
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    Block, BlockEnd, BlockId, Lowered, LoweringStage, MatchArm, MatchExternInfo, MatchInfo,
    Statement, StatementCall, StatementConst, StatementEnumConstruct, StatementStructConstruct,
    StatementStructDestructure, VarRemapping, VarUsage, Variable, VariableId,
};

#[path = "limb_products.rs"]
pub(in crate::optimizations::const_folding) mod limbs;
#[path = "narrow_debits.rs"]
mod narrow;
#[path = "word_products.rs"]
mod products;
#[path = "transfers.rs"]
pub(crate) mod transfers;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Sum,
    Debit,
}

/// Bind to the actual core implementation. User operators need not
/// calculate the corresponding result, be pure or panic on overflow.
fn operator<'db>(db: &'db dyn Database, f: FunctionId<'db>) -> Option<Operation> {
    let FunctionLongId::Semantic(id) = f.long(db) else { return None };
    let concrete = id.get_concrete(db);
    let GenericFunctionId::Impl(ImplGenericFunctionId { impl_id, function }) =
        concrete.generic_function
    else {
        return None;
    };
    if !concrete.generic_args.is_empty() {
        return None;
    }
    let (kind, name) = if function == db.core_info().add_fn {
        (Operation::Add, "U256Add")
    } else if function == db.core_info().sub_fn {
        (Operation::Sub, "U256Sub")
    } else if function == db.core_info().mul_fn {
        (Operation::Mul, "U256Mul")
    } else {
        return None;
    };
    let ImplLongId::Concrete(imp) = impl_id.long(db) else { return None };
    let module = ModuleHelper::core(db).submodule("integer");
    let Some(ModuleItemId::Impl(expected)) =
        db.module_item_by_name(module.id, SmolStrId::from(db, name)).ok()?
    else {
        return None;
    };
    (imp.impl_def_id(db) == expected && imp.long(db).generic_args.is_empty()).then_some(kind)
}

fn canonical<'db>(db: &'db dyn Database, f: FunctionId<'db>) -> Option<Kind> {
    match operator(db, f)? {
        Operation::Add => Some(Kind::Sum),
        Operation::Sub => Some(Kind::Debit),
        Operation::Mul => None,
    }
}

struct Wrapper<'db> {
    kind: Kind,
    function: FunctionId<'db>,
    expect: FunctionId<'db>,
    message: ConstValueId<'db>,
    option: TypeId<'db>,
    success: ConcreteVariant<'db>,
    failure: ConcreteVariant<'db>,
}

/// Require an exact return of the matched variant. The generated
/// success path unpacks the one-tuple and then repacks it for return.
fn forwarded<'db>(
    body: &Lowered<'db>,
    arm: &MatchArm<'db>,
    success: bool,
) -> Option<ConcreteVariant<'db>> {
    let MatchArmSelector::VariantId(variant) = arm.arm_selector else {
        return None;
    };
    let [payload] = arm.var_ids.as_slice() else { return None };
    let block = &body.blocks[arm.block_id];
    let (exit, input, wrap) = if success {
        let [Statement::StructDestructure(unpack)] = block.statements.as_slice() else {
            return None;
        };
        let [value] = unpack.outputs.as_slice() else { return None };
        let BlockEnd::Goto(target, remap) = &block.end else { return None };
        let exit = &body.blocks[*target];
        let [Statement::StructConstruct(pack), Statement::EnumConstruct(wrap)] =
            exit.statements.as_slice()
        else {
            return None;
        };
        let [arg] = pack.inputs.as_slice() else { return None };
        if unpack.input.var_id != *payload
            || remap.len() != 1
            || remap.get(&arg.var_id)?.var_id != *value
        {
            return None;
        }
        (exit, pack.output, wrap)
    } else {
        let [Statement::EnumConstruct(wrap)] = block.statements.as_slice() else { return None };
        (block, *payload, wrap)
    };
    let BlockEnd::Return(values, _) = &exit.end else { return None };
    (wrap.input.var_id == input
        && wrap.variant == variant
        && values.len() == 1
        && values[0].var_id == wrap.output)
        .then_some(variant)
}

/// All synthesized words must use the installed low-then-high layout.
pub(in crate::optimizations::const_folding::arithmetic) fn word_layout(
    db: &dyn Database,
) -> Option<()> {
    let info = db.core_info();
    let TypeLongId::Concrete(ConcreteTypeId::Struct(word)) = info.u256.long(db) else {
        return None;
    };
    let fields = db.concrete_struct_members(*word).ok()?;
    if !fields
        .iter()
        .map(|(name, m)| (*name, m.ty))
        .eq(["low", "high"].map(|name| (SmolStrId::from(db, name), info.u128)))
    {
        return None;
    }
    Some(())
}

/// Preserve the installed corelib's exact expect specialization and
/// message. Fail closed when the wrapper no longer has this shape.
fn wrapper<'db>(db: &'db dyn Database, f: FunctionId<'db>, kind: Kind) -> Option<Wrapper<'db>> {
    word_layout(db)?;
    let body = db.lowered_body(f.body(db).ok()??, LoweringStage::PreOptimizations).ok()?;
    if body.blocks.len() != 4 {
        return None;
    }
    let root = &body.blocks[BlockId::root()];
    let [Statement::Call(checked), Statement::Const(msg), Statement::Call(expect)] =
        root.statements.as_slice()
    else {
        return None;
    };
    let [opt] = checked.outputs.as_slice() else { return None };
    let [arg, text] = expect.inputs.as_slice() else { return None };
    let BlockEnd::Match { info: MatchInfo::Enum(end) } = &root.end else { return None };
    if checked.with_coupon
        || checked.is_specialization_base_call
        || expect.with_coupon
        || expect.is_specialization_base_call
        || !checked.inputs.iter().map(|x| x.var_id).eq(body.parameters.iter().copied())
        || arg.var_id != *opt
        || text.var_id != msg.output
        || msg.boxed
        || body.variables[msg.output].ty != db.core_info().felt252
        || expect.outputs.as_slice() != [end.input.var_id]
    {
        return None;
    }
    let core = ModuleHelper::core(db);
    let integer = core.submodule("integer");
    let name = match kind {
        Kind::Sum => "u256_checked_add",
        Kind::Debit => "u256_checked_sub",
    };
    let Some(ModuleItemId::FreeFunction(operation)) =
        db.module_item_by_name(integer.id, SmolStrId::from(db, name)).ok()?
    else {
        return None;
    };
    if checked.function != GenericFunctionId::Free(operation).concretize(db, vec![]).lowered(db) {
        return None;
    }
    let FunctionLongId::Semantic(id) = expect.function.long(db) else { return None };
    let concrete = id.get_concrete(db);
    let GenericFunctionId::Impl(ImplGenericFunctionId { impl_id, function }) =
        concrete.generic_function
    else {
        return None;
    };
    let ImplLongId::Concrete(imp) = impl_id.long(db) else { return None };
    let Some(ModuleItemId::Impl(expected)) = db
        .module_item_by_name(core.submodule("option").id, SmolStrId::from(db, "OptionTraitImpl"))
        .ok()?
    else {
        return None;
    };
    if imp.impl_def_id(db) != expected
        || function.name(db) != SmolStrId::from(db, "expect")
        || imp.long(db).generic_args.as_slice() != [GenericArgumentId::Type(db.core_info().u256)]
        || !concrete.generic_args.is_empty()
    {
        return None;
    }
    let [ok, err] = end.arms.as_slice() else { return None };
    Some(Wrapper {
        success: forwarded(body, ok, true)?,
        failure: forwarded(body, err, false)?,
        kind,
        function: f,
        expect: expect.function,
        message: msg.value,
        option: body.variables[*opt].ty,
    })
}

fn call_at<'a, 'db>(lowered: &'a Lowered<'db>, b: BlockId) -> Option<&'a StatementCall<'db>> {
    let Statement::Call(call) = lowered.blocks[b].statements.last()? else { return None };
    (!call.with_coupon
        && !call.is_specialization_base_call
        && call.inputs.len() == 2
        && call.outputs.len() == 1)
        .then_some(call)
}

/// Only the generated projection and a single-use RHS widening may
/// intervene. The narrow path validates that widening independently.
/// Require each error to return exactly the same variant with the
/// original panic data. This rejects cleanup, state changes and joins.
fn region<'db>(
    lowered: &Lowered<'db>,
    start: BlockId,
    wrapper: &Wrapper<'db>,
    preds: &[usize],
    uses: &UseSites,
    include_widenings: bool,
) -> Vec<Node<'db>> {
    let mut block = start;
    let mut producers = UnorderedHashMap::<VariableId, usize>::default();
    let mut nodes = Vec::<Node<'db>>::new();
    let mut pending = 0usize;
    let mut closed = 0;
    let mut error = None;
    while let Some(call) = call_at(lowered, block) {
        if call.function != wrapper.function || uses.use_count(call.outputs[0]) != 1 {
            break;
        }
        let BlockEnd::Match { info: MatchInfo::Enum(end) } = &lowered.blocks[block].end else {
            break;
        };
        let [ok, err] = end.arms.as_slice() else { break };
        let ([tuple], [panic]) = (ok.var_ids.as_slice(), err.var_ids.as_slice()) else { break };
        let next = ok.block_id;
        if ok.arm_selector != MatchArmSelector::VariantId(wrapper.success)
            || err.arm_selector != MatchArmSelector::VariantId(wrapper.failure)
            || end.input.var_id != call.outputs[0]
            || next.0 <= block.0
            || preds[next.0] != 1
            || preds[err.block_id.0] != 1
            || uses.use_count(*tuple) != 1
            || uses.use_count(*panic) != 1
        {
            break;
        }
        let failure = &lowered.blocks[err.block_id];
        let [Statement::EnumConstruct(wrap)] = failure.statements.as_slice() else { break };
        let BlockEnd::Return(ret, _) = &failure.end else { break };
        if ret.len() != 1
            || ret[0].var_id != wrap.output
            || wrap.input.var_id != *panic
            || *error.get_or_insert(wrap.variant) != wrap.variant
        {
            break;
        }
        let continuation = &lowered.blocks[next];
        let Some(Statement::StructDestructure(projection)) = continuation.statements.first() else {
            break;
        };
        let [result] = projection.outputs.as_slice() else { break };
        if projection.input.var_id != *tuple {
            break;
        }
        let inputs = [call.inputs[0], call.inputs[1]];
        let deps = inputs.map(|i| producers.get(&i.var_id).copied());
        // Only a left spine has monotone debit semantics. A debit on
        // the right can underflow even when the final result fits.
        if wrapper.kind == Kind::Debit && deps != [nodes.len().checked_sub(1), None] {
            break;
        }
        let [left, right] = deps.map(|d| d.map_or(1, |i| nodes[i].width));
        // Each limb sum is bounded by w * (2^128 - 1) for w leaves.
        // The carry is strictly below w, so even the adjusted high sum
        // is below w * 2^128 <= 2^250 < PRIME. Both widths are <=2^122.
        let width = left + right;
        if width > wide::MAX_LEAVES {
            break;
        }
        let Some(rest) = pending.checked_sub(deps.iter().flatten().count()) else { break };
        producers.insert(*result, nodes.len());
        nodes.push(Node { block, inputs, deps, width, location: call.location, closed: rest == 0 });
        if rest == 0 {
            closed = nodes.len();
        }
        let count = uses.use_count(*result);
        let adjacent = continuation.statements.len() == 2
            || (include_widenings && narrow::adjacent(&continuation.statements, uses));
        if !adjacent || count == 0 || nodes.len() - closed >= 64 || nodes.len() == 256 {
            break;
        }
        let Some(total) = rest.checked_add(count) else { break };
        pending = total;
        block = next;
    }
    nodes.truncate(closed);
    nodes
}

/// Direct literals are cheaper to fold locally. Mixing unrestricted
/// inputs with freshly assembled words can also lose after scalarization,
/// e.g. when all but one high half is zero. This is a cost guard only.
fn compatible_inputs(
    lowered: &Lowered<'_>,
    defs: &DefSites,
    nodes: &[Node<'_>],
    kind: Kind,
) -> bool {
    let definition = |v: VariableId| match defs[v.index()] {
        Some(DefLocation::Statement((b, i))) => Some(&lowered.blocks[b].statements[i]),
        _ => None,
    };
    let literal = |x: &VarUsage<'_>| matches!(definition(x.var_id), Some(Statement::Const(_)));
    let mut local = None;
    for node in nodes {
        // Do not obscure a cheap self-subtraction. In particular x-x
        // exposes a constant balance to all later checks.
        if kind == Kind::Debit && node.inputs[1].var_id == nodes[0].inputs[0].var_id {
            return false;
        }
        for (x, dep) in node.inputs.iter().zip(node.deps) {
            if dep.is_some() {
                continue;
            }
            let args = match definition(x.var_id) {
                Some(Statement::Const(_)) => return false,
                Some(Statement::StructConstruct(c)) => Some(c.inputs.as_slice()),
                Some(Statement::Call(c)) if c.inputs.len() <= 1 => Some(c.inputs.as_slice()),
                _ => None,
            };
            if args.is_some_and(|inputs| inputs.iter().all(literal)) {
                return false;
            }
            let formed = args.is_some();
            // Even homogeneous narrow debits may already have cheap
            // high limbs after scalarization. Stay with opaque inputs.
            if (kind == Kind::Debit && formed) || *local.get_or_insert(formed) != formed {
                return false;
            }
        }
    }
    true
}

struct Branches<'db> {
    narrow: (BlockId, VarUsage<'db>),
    wide: (BlockId, VarUsage<'db>, VarUsage<'db>),
}

struct Emitter<'db, 'a> {
    db: &'db dyn Database,
    lowered: &'a mut Lowered<'db>,
    location: LocationId<'db>,
    lift: FunctionId<'db>,
    add: FunctionId<'db>,
}

impl<'db> Emitter<'db, '_> {
    fn fresh(&mut self, ty: TypeId<'db>) -> VarUsage<'db> {
        let location = self.location;
        let var_id =
            self.lowered.variables.alloc(Variable::with_default_context(self.db, ty, location));
        VarUsage { var_id, location }
    }

    fn block(&mut self) -> BlockId {
        let id = BlockId(self.lowered.blocks.len());
        self.lowered.blocks.push(Block::default());
        id
    }

    fn field(
        &mut self,
        block: BlockId,
        func: FunctionId<'db>,
        args: Vec<VarUsage<'db>>,
    ) -> VarUsage<'db> {
        wide::call(
            self.db,
            self.lowered,
            (block, self.location),
            func,
            args,
            self.db.core_info().felt252,
        )
    }

    fn limbs(&mut self, block: BlockId, x: VarUsage<'db>) -> [VarUsage<'db>; 2] {
        let word = self.db.core_info().u128;
        let [lo, hi] = [word, word].map(|ty| self.fresh(ty));
        self.lowered.blocks[block].statements.push(Statement::StructDestructure(
            StatementStructDestructure { input: x, outputs: vec![lo.var_id, hi.var_id] },
        ));
        [lo, hi].map(|v| self.field(block, self.lift, vec![v]))
    }

    fn split(&mut self, block: BlockId, v: VarUsage<'db>) -> Branches<'db> {
        let (function, [narrow, wide_arm]) = wide::split(self.db);
        let word = self.db.core_info().u128;
        let [small, large] = [self.block(), self.block()];
        let [x, hi, lo] = [word; 3].map(|ty| self.fresh(ty));
        let arms = vec![
            MatchArm { arm_selector: narrow, block_id: small, var_ids: vec![x.var_id] },
            MatchArm {
                arm_selector: wide_arm,
                block_id: large,
                var_ids: vec![hi.var_id, lo.var_id],
            },
        ];
        self.lowered.blocks[block].end = BlockEnd::Match {
            info: MatchInfo::Extern(MatchExternInfo {
                function,
                inputs: vec![v],
                arms,
                location: self.location,
            }),
        };
        Branches { narrow: (small, x), wide: (large, hi, lo) }
    }

    fn jump<const N: usize>(
        &mut self,
        from: BlockId,
        to: BlockId,
        pairs: [(VarUsage<'db>, VarUsage<'db>); N],
    ) {
        let mut remap = VarRemapping::default();
        for (dst, src) in pairs {
            remap.insert(dst.var_id, src);
        }
        self.lowered.blocks[from].end = BlockEnd::Goto(to, remap);
    }

    fn option(
        &mut self,
        b: BlockId,
        ty: TypeId<'db>,
        variant: ConcreteVariant<'db>,
        inputs: Vec<VarUsage<'db>>,
    ) -> VarUsage<'db> {
        let input = self.fresh(variant.ty);
        let output = self.fresh(ty);
        self.lowered.blocks[b].statements.extend([
            Statement::StructConstruct(StatementStructConstruct { inputs, output: input.var_id }),
            Statement::EnumConstruct(StatementEnumConstruct {
                variant,
                input,
                output: output.var_id,
            }),
        ]);
        output
    }

    fn offset(&mut self, b: BlockId, value: BigInt) -> VarUsage<'db> {
        let ty = self.db.core_info().felt252;
        let dst = self.fresh(ty);
        let literal = ConstValue::Int(value, ty).intern(self.db);
        self.lowered.blocks[b]
            .statements
            .push(Statement::Const(StatementConst::new_flat(literal, dst.var_id)));
        dst
    }

    /// Return the common continuation, the u128 remainder and the
    /// u128 quotient. On the narrow arm q is zero.
    fn split_low(
        &mut self,
        start: BlockId,
        low: VarUsage<'db>,
    ) -> (BlockId, VarUsage<'db>, VarUsage<'db>) {
        let Branches { narrow: (small, one), wide: (large, q, r) } = self.split(start, low);
        let core = self.db.core_info();
        let zero = self.fresh(core.u128);
        let literal = ConstValue::Int(0.into(), core.u128).intern(self.db);
        self.lowered.blocks[small]
            .statements
            .push(Statement::Const(StatementConst::new_flat(literal, zero.var_id)));
        let join = self.block();
        let lo = self.fresh(core.u128);
        let carry = self.fresh(core.u128);
        self.jump(small, join, [(lo, one), (carry, zero)]);
        self.jump(large, join, [(lo, r), (carry, q)]);
        (join, lo, carry)
    }

    fn emit(&mut self, nodes: &[Node<'db>], wrapper: &Wrapper<'db>) {
        let start = nodes[0].block;
        let last = nodes[nodes.len() - 1].block;
        self.lowered.blocks[start].statements.pop();
        let mut values = Vec::<[VarUsage<'db>; 2]>::with_capacity(nodes.len());
        let mut seen = UnorderedHashMap::<_, _>::default();
        let mut limbs = |this: &mut Self, x: VarUsage<'db>| {
            *seen.entry(x.var_id).or_insert_with(|| this.limbs(start, x))
        };
        let debit = (wrapper.kind == Kind::Debit).then(|| limbs(self, nodes[0].inputs[0]));
        if debit.is_some() {
            // Sum the subtrahends alone, using the first as the initial debt.
            values.push(limbs(self, nodes[0].inputs[1]));
        }
        for node in &nodes[values.len()..] {
            let [a, b] = [0, 1].map(|i| match node.deps[i] {
                Some(k) => values[k],
                None => limbs(self, node.inputs[i]),
            });
            values.push([0, 1].map(|i| self.field(start, self.add, vec![a[i], b[i]])));
        }
        let [low, high] = values[nodes.len() - 1];
        // For n <= 256 debits and R = 2^128, B and C are the sums
        // of the low and high debit limbs. Each is <= n(R-1).
        // 0 <= a.low + nR - B < (n+1)R < PRIME, so the split
        // gives exactly qR + r with 0 <= q <= n and borrow n-q.
        let (low, high, correction) = if let Some([a, h]) = debit {
            let sub =
                ModuleHelper::core(self.db).function_id("felt252_sub", vec![]).lowered(self.db);
            let bias = self.offset(start, BigInt::from(nodes.len()) << 128);
            let shifted = self.field(start, self.add, vec![a, bias]);
            let adjusted = self.field(start, sub, vec![shifted, low]);
            let count = self.offset(start, BigInt::from(nodes.len()));
            let cost = self.field(start, self.add, vec![high, count]);
            (adjusted, h, Some((cost, sub)))
        } else {
            (low, high, None)
        };
        let (join, lo, carry) = self.split_low(start, low);
        let inc = self.field(join, self.lift, vec![carry]);
        let mut total = self.field(join, self.add, vec![high, inc]);
        if let Some((cost, sub)) = correction {
            // T = a.high + q - (C+n) lies in [-nR, R-1]. Negative
            // values encode above R since PRIME - nR > R. Thus the
            // high split accepts iff a covers every debit prefix.
            total = self.field(join, sub, vec![total, cost]);
        }
        let Branches { narrow: (ok, hi), wide: (err, _, _) } = self.split(join, total);
        self.finish_word(wrapper, [ok, err, last], [lo, hi]);
    }

    /// Keep the exact expect call, literal and panic continuation from the
    /// installed wrapper. Only the way to prove success has changed.
    fn finish_word(
        &mut self,
        wrapper: &Wrapper<'db>,
        [ok, err, last]: [BlockId; 3],
        [lo, hi]: [VarUsage<'db>; 2],
    ) {
        let core = self.db.core_info();
        let some = self.option(
            ok,
            wrapper.option,
            corelib::option_some_variant(self.db, core.u256),
            vec![lo, hi],
        );
        let none = self.option(
            err,
            wrapper.option,
            corelib::option_none_variant(self.db, core.u256),
            vec![],
        );
        let value = self.fresh(wrapper.option);
        self.jump(ok, last, [(value, some)]);
        self.jump(err, last, [(value, none)]);
        let text = self.fresh(core.felt252);
        let tail = &mut self.lowered.blocks[last];
        // A validated widening may stand between the old projection and call.
        let Some(Statement::Call(mut call)) = tail.statements.pop() else { unreachable!() };
        call.function = wrapper.expect;
        call.inputs = vec![value, text];
        tail.statements.clear();
        tail.statements.extend([
            Statement::Const(StatementConst::new_flat(wrapper.message, text.var_id)),
            Statement::Call(call),
        ]);
    }
}

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let target = Target::get(db);
    if db.optimizations().skip_const_folding()
        || lowered.blocks.len() < 3
        || !(target.field_sum || (target.upcast && target.bounded_add))
    {
        return;
    }
    if target.prefers_word_product() {
        products::fold(db, lowered);
    }
    if lowered.blocks.len() < 5 {
        return;
    }
    let starts = lowered
        .blocks
        .iter()
        .filter_map(|(b, _)| {
            let call = call_at(lowered, b)?;
            if lowered.variables[call.inputs[0].var_id].ty != db.core_info().u256 {
                return None;
            }
            Some((b, call.function, canonical(db, call.function)?, call.inputs[1].var_id))
        })
        .collect::<Vec<_>>();
    if starts.len() < 2 {
        return;
    }
    let (sum, debit) = (OnceCell::new(), OnceCell::new());
    let uses = UseSites::analyze(lowered);
    let preds = compute_predecessor_counts(lowered);
    let defs = DefSiteAnalysis::analyze(lowered);
    let mut covered = vec![false; lowered.blocks.len()];
    let mut proposed = lowered.clone();
    let mut changed = false;
    for (start, f, kind, amount) in starts {
        if covered[start.0] {
            continue;
        }
        let cache = match kind {
            Kind::Sum => &sum,
            Kind::Debit => &debit,
        };
        let Some(wrapper) = cache.get_or_init(|| wrapper(db, f, kind)) else { continue };
        let include_widenings = kind == Kind::Debit && narrow::starts(db, lowered, &defs, amount);
        let nodes = region(lowered, start, wrapper, &preds, &uses, include_widenings);
        let profitable = match kind {
            Kind::Sum => target.prefers_word_sum(nodes.len()),
            Kind::Debit => target.prefers_word_debit(nodes.len()),
        };
        let narrow = include_widenings.then(|| narrow::plan(db, lowered, &defs, &nodes)).flatten();
        if narrow.is_none() && !profitable {
            continue;
        }
        for node in &nodes {
            covered[node.block.0] = true;
        }
        // Only a verified narrow plan may discard interleaved statements.
        if narrow.is_none()
            && (include_widenings || !compatible_inputs(lowered, &defs, &nodes, kind))
        {
            continue;
        }
        let core = ModuleHelper::core(db);
        let lift = core.submodule("integer").function_id("u128_to_felt252", vec![]).lowered(db);
        let add = core.function_id("felt252_add", vec![]).lowered(db);
        let mut emitter =
            Emitter { db, lowered: &mut proposed, location: nodes[0].location, lift, add };
        if let Some(plan) = narrow {
            emitter.emit_narrow(&nodes, wrapper, plan);
        } else {
            emitter.emit(&nodes, wrapper);
        }
        changed = true;
    }
    if changed {
        reorganize_blocks(&mut proposed);
        if validate(&proposed).is_ok() {
            *lowered = proposed;
        }
    }
}
