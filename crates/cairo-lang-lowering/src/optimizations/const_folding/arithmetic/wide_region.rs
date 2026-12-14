//! A u128 sum can exceed the source range of a Sierra downcast.
//! First try to separate one unrestricted operand and compute a typed
//! subtotal. Otherwise lift a sufficiently long sum into felt252 only
//! under an explicit certificate of no field wrap.
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{self, CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeId};
use salsa::Database;

use super::super::{Interval, select};
use super::{
    Node, Operation, Target, bounded_function, checked, connect, names, priv_const_folding_info,
};
use crate::analysis::DefLocation;
use crate::analysis::def_site::DefSites;
use crate::ids::{FunctionId, LocationId, SemanticFunctionIdEx};
use crate::{BlockId, Lowered, MatchExternInfo, Statement, StatementCall, VarUsage, Variable};

#[path = "balance.rs"]
mod balance;

/// Every leaf lies in [0, 2^128). Count a shared sub-expression again
/// on every edge, so every lifted node is below 2^250 < PRIME.
pub(super) const MAX_LEAVES: u128 = 1 << 122;

pub(super) type Site<'db> = (BlockId, LocationId<'db>);

pub(super) fn call<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    site: Site<'db>,
    function: FunctionId<'db>,
    inputs: Vec<VarUsage<'db>>,
    ty: TypeId<'db>,
) -> VarUsage<'db> {
    let (block, location) = site;
    let var_id = lowered.variables.alloc(Variable::with_default_context(db, ty, location));
    lowered.blocks[block].statements.push(Statement::Call(StatementCall {
        function,
        inputs,
        outputs: vec![var_id],
        location,
        with_coupon: false,
        is_specialization_base_call: false,
    }));
    VarUsage { var_id, location }
}

#[derive(Clone, Copy)]
enum Input<'db> {
    Source(VarUsage<'db>),
    Result(usize),
}

impl<'db> Input<'db> {
    fn resolve(self, values: &[VarUsage<'db>]) -> VarUsage<'db> {
        match self {
            Self::Source(x) => x,
            Self::Result(i) => values[i],
        }
    }
}

#[derive(Clone, Copy)]
struct Term<'db> {
    input: Input<'db>,
    ty: TypeId<'db>,
    bounds: Interval,
}

impl<'db> Term<'db> {
    /// Require an actual lossless upcast, not just a range analysis fact.
    fn narrow(
        db: &'db dyn Database,
        lowered: &Lowered<'db>,
        defs: &DefSites,
        x: VarUsage<'db>,
    ) -> Option<Self> {
        let DefLocation::Statement((block, i)) = defs[x.var_id.index()]? else { return None };
        let Statement::Call(c) = &lowered.blocks[block].statements[i] else { return None };
        let [source] = c.inputs.as_slice() else { return None };
        if c.with_coupon
            || c.is_specialization_base_call
            || c.outputs.as_slice() != [x.var_id]
            || GenericFunctionId::Extern(c.function.get_extern(db)?.0) != db.core_info().upcast_fn
        {
            return None;
        }
        let ty = lowered.variables[source.var_id].ty;
        Some(Self {
            input: Input::Source(*source),
            ty,
            bounds: priv_const_folding_info(db).unsigned_interval(db, ty)?,
        })
    }
}

struct Add<'db> {
    site: Site<'db>,
    function: FunctionId<'db>,
    inputs: [Input<'db>; 2],
    ty: TypeId<'db>,
}

struct Subtotal<'db> {
    count: usize,
    pivot: VarUsage<'db>,
    adds: Vec<Add<'db>>,
    result: Term<'db>,
}

impl<'db> Subtotal<'db> {
    /// Represent each node as p + t or t alone, with p an optional
    /// unrestricted input and t the narrow subtotal. For subtraction the
    /// recognizer admits only a left spine, so each node is p - t.
    /// Reject even a shared p if it would contribute twice to the result.
    fn plan(
        db: &'db dyn Database,
        lowered: &Lowered<'db>,
        nodes: &[Node<'db>],
        op: Operation,
        defs: &DefSites,
        limit: u128,
    ) -> Option<Self> {
        let target = Target::get(db);
        if !target.upcast || !target.bounded_add {
            return None;
        }
        let (helper, name) = names(Operation::Add);
        // A later join with an unrestricted operand can invalidate the
        // full plan. Retain the last closed prefix without copying its SSA.
        let mut best = None;
        let mut adds = Vec::new();
        let mut results = Vec::<(Option<VarUsage<'db>>, Term<'db>)>::with_capacity(nodes.len());
        for node in nodes {
            let [(p, a), (q, b)] = [0, 1].map(|i| {
                if let Some(k) = node.deps[i] {
                    let (p, t) = results[k];
                    return (p, Some(t));
                }
                let x = node.inputs[i];
                if !(op == Operation::Sub && i == 0)
                    && let Some(t) = Term::narrow(db, lowered, defs, x)
                {
                    return (None, Some(t));
                }
                (Some(x), None)
            });
            if p.is_some() && q.is_some() {
                break;
            }
            let term = match (a, b) {
                (Some(a), Some(b)) => {
                    let Some(bounds) = select(target, Operation::Add, a.bounds, b.bounds, limit)
                    else {
                        break;
                    };
                    let ty = bounded_int_ty(db, bounds.lo.into(), bounds.hi.into());
                    let args = [a.ty, b.ty].map(GenericArgumentId::Type).to_vec();
                    let function = bounded_function(db, helper, name, args, &[("Result", ty)])?;
                    let input = Input::Result(adds.len());
                    adds.push(Add {
                        site: (node.block, node.location),
                        function,
                        inputs: [a.input, b.input],
                        ty,
                    });
                    Term { input, ty, bounds }
                }
                (Some(t), None) | (None, Some(t)) => t,
                _ => return None,
            };
            let pivot = p.or(q);
            results.push((pivot, term));
            if node.closed
                && !adds.is_empty()
                && let Some(p) = pivot
            {
                best = Some((results.len(), adds.len(), p, term));
            }
        }
        let (count, len, pivot, result) = best?;
        adds.truncate(len);
        Some(Self { count, pivot, adds, result })
    }

    fn emit(
        self,
        db: &'db dyn Database,
        lowered: &mut Lowered<'db>,
        block: BlockId,
        end: &mut MatchExternInfo<'db>,
    ) {
        let mut values = Vec::with_capacity(self.adds.len());
        for add in self.adds {
            let inputs = add.inputs.map(|i| i.resolve(&values)).to_vec();
            values.push(call(db, lowered, add.site, add.function, inputs, add.ty));
        }
        let core = db.core_info();
        let dest = lowered.variables[self.pivot.var_id].ty;
        let args = [self.result.ty, dest].map(GenericArgumentId::Type).to_vec();
        let upcast = core.upcast_fn.concretize(db, args).lowered(db);
        let input = self.result.input.resolve(&values);
        let subtotal = call(db, lowered, (block, end.location), upcast, vec![input], dest);
        end.inputs = vec![self.pivot, subtotal];
    }
}

pub(super) fn fuse<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    nodes: &[Node<'db>],
    op: Operation,
    defs: &DefSites,
    covered: &mut [bool],
) -> Option<()> {
    let ty = lowered.variables[nodes.first()?.inputs[0].var_id].ty;
    let unsigned = ty == db.core_info().u128;
    let limit = if unsigned {
        u128::MAX
    } else {
        u128::try_from(priv_const_folding_info(db).signed_interval(db, ty)?.hi).ok()?
    };
    let target = Target::get(db);
    // The unsigned left spine admits no cancellation. If a prefix
    // underflows, the final difference is in (-2^250, 0), so its field
    // representative exceeds 2^128. Success is exactly the Narrow case.
    let field = unsigned
        && (op == Operation::Add || (op == Operation::Sub && target.field_debit))
        && target.prefers_field_sum(nodes.len());
    let typed = Subtotal::plan(db, lowered, nodes, op, defs, limit)
        .filter(|plan| plan.count == nodes.len() || !field || op == Operation::Sub);
    let plan =
        if unsigned && typed.is_none() { balance::Plan::select(nodes, op, target) } else { None };
    let chosen = if let Some(plan) = &typed {
        &nodes[..plan.count]
    } else if field || plan.is_some() {
        nodes
    } else {
        return None;
    };
    let block = chosen.last()?.block;
    let mut end = checked(lowered, block)?.clone();
    if let Some(plan) = typed {
        plan.emit(db, lowered, block, &mut end);
    } else {
        field_balance(db, lowered, chosen, op, plan, &mut end);
    }
    connect(lowered, chosen, end, covered);
    Some(())
}

fn field_balance<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    nodes: &[Node<'db>],
    op: Operation,
    plan: Option<balance::Plan<'db>>,
    end: &mut MatchExternInfo<'db>,
) {
    let core = ModuleHelper::core(db);
    let integer = core.submodule("integer");
    let lift = integer.function_id("u128_to_felt252", vec![]).lowered(db);
    let name = match op {
        Operation::Add => "felt252_add",
        Operation::Sub => "felt252_sub",
        Operation::Mul => unreachable!(),
    };
    let combine = core.function_id(name, vec![]).lowered(db);
    let field = db.core_info().felt252;
    let result = if let Some(plan) = plan {
        plan.emit(db, lowered, (nodes.last().unwrap().block, end.location), lift, combine)
    } else {
        let mut values = Vec::with_capacity(nodes.len());
        for node in nodes {
            let site = (node.block, node.location);
            let inputs = [0, 1].map(|i| {
                if let Some(j) = node.deps[i] {
                    values[j]
                } else {
                    call(db, lowered, site, lift, vec![node.inputs[i]], field)
                }
            });
            values.push(call(db, lowered, site, combine, inputs.to_vec(), field));
        }
        values[nodes.len() - 1]
    };
    let (function, selectors) = split(db);
    end.function = function;
    end.inputs = vec![result];
    for (arm, selector) in end.arms.iter_mut().zip(selectors) {
        arm.arm_selector = selector;
    }
    // Both limbs on failure are unobserved. The original wrapping
    // output has type u128 and was proved unused during recognition.
    let ignored = lowered.variables[end.arms[1].var_ids[0]].clone();
    end.arms[1].var_ids.push(lowered.variables.alloc(ignored));
}

/// Both single-word and multiword sums project through the existing
/// Narrow(u128) and Wide(high, low) branches of this corelib extern.
pub(in super::super) fn split<'db>(
    db: &'db dyn Database,
) -> (FunctionId<'db>, [MatchArmSelector<'db>; 2]) {
    let integer = ModuleHelper::core(db).submodule("integer");
    let function = integer.function_id("u128s_from_felt252", vec![]).lowered(db);
    let selectors = ["Narrow", "Wide"].map(|variant| {
        MatchArmSelector::VariantId(corelib::get_enum_concrete_variant(
            db,
            integer.id,
            SmolStrId::from(db, "U128sFromFelt252Result"),
            vec![],
            SmolStrId::from(db, variant),
        ))
    });
    (function, selectors)
}
