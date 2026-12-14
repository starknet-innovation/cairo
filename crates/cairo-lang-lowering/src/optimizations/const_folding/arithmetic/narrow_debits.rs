//! Recognize amounts widened directly from unsigned inputs. Preserve
//! the last installed checked subtraction and construct its aggregate
//! charge from a typed subtotal or an exact two-limb split.
use cairo_lang_defs::ids::{ModuleItemId, NamedLanguageElementId};
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::functions::{GenericFunctionId, ImplGenericFunctionId};
use cairo_lang_semantic::items::imp::ImplLongId;
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeId, corelib};
use cairo_lang_utils::Intern;
use num_traits::Zero;
use salsa::Database;

use super::super::{
    Node, Operation, Target, bounded_function, names, priv_const_folding_info, wide,
};
use super::{Branches, Emitter, Wrapper};
use crate::analysis::DefLocation;
use crate::analysis::def_site::DefSites;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{FunctionId, FunctionLongId, SemanticFunctionIdEx};
use crate::optimizations::proof::select;
use crate::{
    BlockEnd, BlockId, Lowered, LoweringStage, MatchArm, MatchExternInfo, MatchInfo, Statement,
    StatementCall, StatementConst, StatementStructConstruct, VarUsage, VariableId,
};

/// Only the RHS conversion of this very debit may intervene. It has
/// exactly one use, and plan() checks its semantics before any rewrite.
pub(super) fn adjacent(stmts: &[Statement<'_>], uses: &UseSites) -> bool {
    let [_, Statement::Call(c), Statement::Call(next)] = stmts else { return false };
    let [out] = c.outputs.as_slice() else { return false };
    c.inputs.len() == 1
        && !c.with_coupon
        && !c.is_specialization_base_call
        && next.inputs.get(1).is_some_and(|rhs| rhs.var_id == *out)
        && uses.use_count(*out) == 1
}

/// Verify the loaded core implementation as well as its identity. The
/// only accepted body widens a limb if needed and packs it with zero.
pub(super) fn conversion<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    call: &StatementCall<'db>,
) -> Option<VarUsage<'db>> {
    let core = db.core_info();
    let [arg] = call.inputs.as_slice() else { return None };
    let [dst] = call.outputs.as_slice() else { return None };
    if call.with_coupon
        || call.is_specialization_base_call
        || lowered.variables[*dst].ty != core.u256
    {
        return None;
    }
    let ty = lowered.variables[arg.var_id].ty;
    let name = [
        (core.u8, "U8IntoU256"),
        (core.u16, "U16IntoU256"),
        (core.u32, "U32IntoU256"),
        (core.u64, "U64IntoU256"),
        (core.u128, "U128IntoU256"),
    ]
    .into_iter()
    .find(|(t, _)| *t == ty)?
    .1;
    let FunctionLongId::Semantic(id) = call.function.long(db) else { return None };
    let concrete = id.get_concrete(db);
    let GenericFunctionId::Impl(ImplGenericFunctionId { impl_id, function }) =
        concrete.generic_function
    else {
        return None;
    };
    let ImplLongId::Concrete(imp) = impl_id.long(db) else { return None };
    let module = ModuleHelper::core(db).submodule("integer");
    let Some(ModuleItemId::Impl(expected)) =
        db.module_item_by_name(module.id, SmolStrId::from(db, name)).ok()?
    else {
        return None;
    };
    if imp.impl_def_id(db) != expected
        || !imp.long(db).generic_args.is_empty()
        || !concrete.generic_args.is_empty()
        || function.name(db) != SmolStrId::from(db, "into")
    {
        return None;
    }
    let body =
        db.lowered_body(call.function.body(db).ok()??, LoweringStage::PreOptimizations).ok()?;
    if body.blocks.len() != 1 {
        return None;
    }
    let [input] = body.parameters.as_slice() else { return None };
    let block = &body.blocks[BlockId::root()];
    let [init @ .., Statement::Const(zero), Statement::StructConstruct(pack)] =
        block.statements.as_slice()
    else {
        return None;
    };
    let [lo, hi] = pack.inputs.as_slice() else { return None };
    let BlockEnd::Return(ret, _) = &block.end else { return None };
    if hi.var_id != zero.output
        || zero.boxed
        || !zero.value.to_int(db)?.is_zero()
        || ret.len() != 1
        || ret[0].var_id != pack.output
    {
        return None;
    }
    if ty == core.u128 {
        return (init.is_empty() && lo.var_id == *input).then_some(*arg);
    }
    let [Statement::Call(widen)] = init else { return None };
    let args = [ty, core.u128].map(GenericArgumentId::Type).to_vec();
    (!widen.with_coupon
        && !widen.is_specialization_base_call
        && widen.inputs.len() == 1
        && widen.inputs[0].var_id == *input
        && widen.outputs.as_slice() == [lo.var_id]
        && widen.function == core.upcast_fn.concretize(db, args).lowered(db))
    .then_some(*arg)
}

/// The first amount determines the kind of region. A widening
/// after an opaque-word prefix must not hide that prefix.
pub(super) fn starts<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    defs: &DefSites,
    amount: VariableId,
) -> bool {
    let Some(DefLocation::Statement((b, i))) = defs[amount.index()] else { return false };
    let Statement::Call(call) = &lowered.blocks[b].statements[i] else { return false };
    conversion(db, lowered, call).is_some()
}

pub(super) struct Add<'db> {
    operation: FunctionId<'db>,
    ty: TypeId<'db>,
    rhs: VarUsage<'db>,
}

pub(super) enum Plan<'db> {
    Prefixes {
        opening: VarUsage<'db>,
        charges: Vec<VarUsage<'db>>,
    },
    Aggregate {
        opening: Option<VarUsage<'db>>,
        first: VarUsage<'db>,
        adds: Vec<Add<'db>>,
        split: bool,
    },
    Difference {
        opening: VarUsage<'db>,
        charges: Vec<VarUsage<'db>>,
    },
}

pub(super) fn plan<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    defs: &DefSites,
    nodes: &[Node<'db>],
) -> Option<Plan<'db>> {
    let target = Target::get(db);
    if nodes.len() < 2 || !target.upcast {
        return None;
    }
    let definition = |v: VariableId| match defs[v.index()] {
        Some(DefLocation::Statement((b, i))) => Some(&lowered.blocks[b].statements[i]),
        _ => None,
    };
    let opening = match definition(nodes[0].inputs[0].var_id) {
        Some(Statement::Call(c)) => conversion(db, lowered, c),
        Some(Statement::Const(_) | Statement::StructConstruct(_)) => return None,
        _ => None,
    };
    let sources = nodes
        .iter()
        .map(|node| {
            let Statement::Call(call) = definition(node.inputs[1].var_id)? else { return None };
            let source = conversion(db, lowered, call)?;
            (!matches!(definition(source.var_id), Some(Statement::Const(_)))).then_some(source)
        })
        .collect::<Option<Vec<_>>>()?;
    let ty = |x: VarUsage<'db>| lowered.variables[x.var_id].ty;
    let split = sources.iter().any(|&x| ty(x) == db.core_info().u128);
    if let Some(opening) = opening {
        if matches!(definition(opening.var_id), Some(Statement::Const(_)))
            || sources.iter().any(|x| x.var_id == opening.var_id)
        {
            return None;
        }
        // Prefer one scalar borrow when the exact subtotal fits a limb.
        // On short chains with a possible carry, preserve each early exit.
        let scalar = target.u128_overflowing_sub && target.max_materializations <= 2;
        if split && scalar && sources.len() <= 3 {
            return Some(Plan::Prefixes { opening, charges: sources });
        }
        if split || !scalar || !target.bounded_add {
            return target
                .prefers_word_debit(sources.len())
                .then_some(Plan::Difference { opening, charges: sources });
        }
    }
    let first = sources[0];
    let mut adds = Vec::with_capacity(sources.len() - 1);
    if split {
        if !target.prefers_half_debit(sources.len()) {
            return None;
        }
        let operation = ModuleHelper::core(db).function_id("felt252_add", vec![]).lowered(db);
        for &rhs in &sources[1..] {
            adds.push(Add { operation, ty: db.core_info().felt252, rhs });
        }
    } else {
        let lib = priv_const_folding_info(db);
        let mut left = ty(first);
        let mut bounds = lib.unsigned_interval(db, left)?;
        let (helper, name) = names(Operation::Add);
        for &rhs in &sources[1..] {
            let next = lib.unsigned_interval(db, ty(rhs))?;
            bounds = select(target, Operation::Add, bounds, next, u128::MAX)?;
            let result = bounded_int_ty(db, bounds.lo.into(), bounds.hi.into());
            let args = [left, ty(rhs)].map(GenericArgumentId::Type).to_vec();
            let operation = bounded_function(db, helper, name, args, &[("Result", result)])?;
            adds.push(Add { operation, ty: result, rhs });
            left = result;
        }
    }
    Some(Plan::Aggregate { opening, first, adds, split })
}

impl<'db> Emitter<'db, '_> {
    pub(super) fn as_limb(&mut self, b: BlockId, value: VarUsage<'db>) -> VarUsage<'db> {
        let ty = self.lowered.variables[value.var_id].ty;
        let core = self.db.core_info();
        if ty == core.u128 {
            return value;
        }
        let args = [ty, core.u128].map(GenericArgumentId::Type).to_vec();
        let widen = core.upcast_fn.concretize(self.db, args).lowered(self.db);
        wide::call(self.db, self.lowered, (b, self.location), widen, vec![value], core.u128)
    }

    pub(super) fn emit_narrow(
        &mut self,
        nodes: &[Node<'db>],
        wrapper: &Wrapper<'db>,
        plan: Plan<'db>,
    ) {
        match plan {
            Plan::Aggregate { opening, first, adds, split } => {
                self.emit_charge(nodes, wrapper, opening, first, adds, split)
            }
            Plan::Prefixes { opening, charges } => self.scalar(nodes, wrapper, opening, charges),
            Plan::Difference { opening, charges } => {
                self.emit_difference(nodes, wrapper, opening, charges)
            }
        }
    }

    /// All inputs are below R = 2^128, and at most 256 nonnegative
    /// charges occur on a closed left spine. Their sum fits in 136 bits.
    /// A negative balance is represented above PRIME - 2^136 > R.
    /// Thus the narrow split is equivalent to every original prefix check.
    fn emit_difference(
        &mut self,
        nodes: &[Node<'db>],
        wrapper: &Wrapper<'db>,
        opening: VarUsage<'db>,
        charges: Vec<VarUsage<'db>>,
    ) {
        let start = nodes[0].block;
        let last = nodes[nodes.len() - 1].block;
        self.lowered.blocks[start].statements.pop();
        let sub = ModuleHelper::core(self.db).function_id("felt252_sub", vec![]).lowered(self.db);
        let amount = self.as_limb(start, opening);
        let mut value = self.field(start, self.lift, vec![amount]);
        for charge in charges {
            let limb = self.as_limb(start, charge);
            let rhs = self.field(start, self.lift, vec![limb]);
            value = self.field(start, sub, vec![value, rhs]);
        }
        let Branches { narrow: (ok, lo), wide: (err, _, _) } = self.split(start, value);
        self.finish_limb(wrapper, [ok, err, last], lo);
    }

    fn scalar(
        &mut self,
        nodes: &[Node<'db>],
        wrapper: &Wrapper<'db>,
        opening: VarUsage<'db>,
        charges: Vec<VarUsage<'db>>,
    ) {
        self.lowered.blocks[nodes[0].block].statements.pop();
        self.borrows(nodes, wrapper, opening, charges);
    }

    /// Every charge was already proved to fit a limb. If a borrow
    /// occurs the opening high limb was zero, so no later charge can
    /// restore a valid balance. Discard the wrapping error payload.
    fn borrows(
        &mut self,
        nodes: &[Node<'db>],
        wrapper: &Wrapper<'db>,
        opening: VarUsage<'db>,
        charges: impl IntoIterator<Item = VarUsage<'db>>,
    ) {
        let db = self.db;
        let ty = db.core_info().u128;
        let function = ModuleHelper::core(db)
            .submodule("integer")
            .function_id("u128_overflowing_sub", vec![])
            .lowered(db);
        let mut block = nodes[0].block;
        let mut balance = self.as_limb(block, opening);
        let err = self.block();
        for charge in charges {
            let rhs = self.as_limb(block, charge);
            let ok = self.block();
            let fail = self.block();
            let value = self.fresh(ty);
            let ignored = self.fresh(ty);
            let arms = vec![
                MatchArm {
                    arm_selector: MatchArmSelector::VariantId(corelib::result_ok_variant(
                        db, ty, ty,
                    )),
                    block_id: ok,
                    var_ids: vec![value.var_id],
                },
                MatchArm {
                    arm_selector: MatchArmSelector::VariantId(corelib::result_err_variant(
                        db, ty, ty,
                    )),
                    block_id: fail,
                    var_ids: vec![ignored.var_id],
                },
            ];
            self.lowered.blocks[block].end = BlockEnd::Match {
                info: MatchInfo::Extern(MatchExternInfo {
                    function,
                    inputs: vec![balance, rhs],
                    arms,
                    location: self.location,
                }),
            };
            self.jump(fail, err, []);
            balance = value;
            block = ok;
        }
        self.finish_limb(wrapper, [block, err, nodes[nodes.len() - 1].block], balance);
    }

    fn finish_limb(
        &mut self,
        wrapper: &Wrapper<'db>,
        [ok, err, last]: [BlockId; 3],
        lo: VarUsage<'db>,
    ) {
        let limb = self.db.core_info().u128;
        let hi = self.fresh(limb);
        let zero = ConstValue::Int(0.into(), limb).intern(self.db);
        self.lowered.blocks[ok]
            .statements
            .push(Statement::Const(StatementConst::new_flat(zero, hi.var_id)));
        self.finish_word(wrapper, [ok, err, last], [lo, hi]);
    }

    fn emit_charge(
        &mut self,
        nodes: &[Node<'db>],
        wrapper: &Wrapper<'db>,
        opening: Option<VarUsage<'db>>,
        first: VarUsage<'db>,
        adds: Vec<Add<'db>>,
        split: bool,
    ) {
        let start = nodes[0].block;
        let last = nodes[nodes.len() - 1].block;
        let core = self.db.core_info();
        self.lowered.blocks[start].statements.pop();
        let lift = |this: &mut Self, value| {
            if !split {
                return value;
            }
            let x = this.as_limb(start, value);
            this.field(start, this.lift, vec![x])
        };
        let mut total = lift(self, first);
        for add in adds {
            let rhs = lift(self, add.rhs);
            total = wide::call(
                self.db,
                self.lowered,
                (start, self.location),
                add.operation,
                vec![total, rhs],
                add.ty,
            );
        }
        if let Some(opening) = opening {
            debug_assert!(!split);
            return self.borrows(nodes, wrapper, opening, [total]);
        }
        let (block, lo, hi) = if split {
            // At most 256 charges. The sum is below 2^136 and its
            // complete quotient, not a boolean carry, is the high limb.
            self.split_low(start, total)
        } else {
            let lo = self.as_limb(start, total);
            let hi = self.fresh(core.u128);
            let zero = ConstValue::Int(0.into(), core.u128).intern(self.db);
            self.lowered.blocks[start]
                .statements
                .push(Statement::Const(StatementConst::new_flat(zero, hi.var_id)));
            (start, lo, hi)
        };
        let charge = self.fresh(core.u256);
        let Some(Statement::Call(mut call)) = self.lowered.blocks[last].statements.pop() else {
            unreachable!()
        };
        call.inputs = vec![nodes[0].inputs[0], charge];
        self.lowered.blocks[block].end = self.lowered.blocks[last].end.clone();
        self.lowered.blocks[block].statements.extend([
            Statement::StructConstruct(StatementStructConstruct {
                inputs: vec![lo, hi],
                output: charge.var_id,
            }),
            Statement::Call(call),
        ]);
    }
}
