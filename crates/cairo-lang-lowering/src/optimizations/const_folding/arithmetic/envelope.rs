//! One signed check for an entire spine. Each proper prefix must
//! lie between the opening balance and the mathematical final value.
//! This allows an opposite-sign adjustment inside two larger moves.
use cairo_lang_semantic::corelib::{CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_semantic::{GenericArgumentId, TypeId};
use cairo_lang_utils::Intern;
use num_traits::ToPrimitive;
use salsa::Database;

use super::super::Signed;
use super::{
    Node, Operation, Target, bounded_function, checked, connect, names, priv_const_folding_info,
    wide,
};
use crate::analysis::DefLocation;
use crate::analysis::def_site::DefSites;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::{Lowered, Statement, StatementConst, VarUsage, Variable};

#[path = "mixed_updates.rs"]
pub(super) mod mixed;

/// Nonnegative prefixes and suffixes suffice. In the reverse
/// direction both must be nonpositive. Unknown signs may be
/// correlated, but no independence assumption is needed here.
fn enclosed(xs: &[Signed]) -> bool {
    let mut up = true;
    let mut down = true;
    for reverse in [false, true] {
        let (mut lo, mut hi) = (0i128, 0i128);
        for j in 0..xs.len() {
            let x = xs[if reverse { xs.len() - 1 - j } else { j }];
            if x.lo > x.hi {
                return false;
            }
            let Some(a) = lo.checked_add(x.lo) else { return false };
            let Some(b) = hi.checked_add(x.hi) else { return false };
            (lo, hi) = (a, b);
            up &= lo >= 0;
            down &= hi <= 0;
            if !up && !down {
                return false;
            }
        }
    }
    true
}

#[derive(Clone, Copy)]
struct Term<'db> {
    usage: Option<VarUsage<'db>>,
    ty: TypeId<'db>,
    range: Signed,
}

impl<'db> Term<'db> {
    fn constant(db: &'db dyn Database, n: i128) -> Self {
        Self {
            usage: None,
            ty: bounded_int_ty(db, n.into(), n.into()),
            range: Signed { lo: n, hi: n },
        }
    }

    fn source(
        db: &'db dyn Database,
        lowered: &Lowered<'db>,
        defs: &DefSites,
        x: VarUsage<'db>,
    ) -> Option<Self> {
        let DefLocation::Statement((block, i)) = defs.get(x.var_id.index()).copied()?? else {
            return None;
        };
        match &lowered.blocks[block].statements[i] {
            Statement::Const(c) if !c.boxed && c.output == x.var_id => {
                Some(Self::constant(db, c.value.to_int(db)?.to_i128()?))
            }
            Statement::Call(c)
                if !c.with_coupon
                    && !c.is_specialization_base_call
                    && c.outputs.as_slice() == [x.var_id]
                    && GenericFunctionId::Extern(c.function.get_extern(db)?.0)
                        == db.core_info().upcast_fn =>
            {
                let [input] = c.inputs.as_slice() else { return None };
                let ty = lowered.variables[input.var_id].ty;
                Some(Self {
                    usage: Some(*input),
                    ty,
                    range: priv_const_folding_info(db).signed_interval(db, ty)?,
                })
            }
            _ => None,
        }
    }

    fn emit(
        self,
        db: &'db dyn Database,
        lowered: &mut Lowered<'db>,
        site: wide::Site<'db>,
    ) -> VarUsage<'db> {
        if let Some(v) = self.usage {
            return v;
        }
        let (block, location) = site;
        let v = lowered.variables.alloc(Variable::with_default_context(db, self.ty, location));
        let value = ConstValue::Int(self.range.lo.into(), self.ty).intern(db);
        lowered.blocks[block].statements.push(Statement::Const(StatementConst::new_flat(value, v)));
        VarUsage { var_id: v, location }
    }
}

struct Step<'db> {
    function: FunctionId<'db>,
    rhs: Term<'db>,
    result: TypeId<'db>,
}

pub(super) fn fuse<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    nodes: &[Node<'db>],
    op: Operation,
    defs: &DefSites,
    covered: &mut [bool],
) -> Option<()> {
    // Avoid repeated unbounded scans on long unprofitable runs.
    let target = Target::get(db);
    if !(2..=128).contains(&nodes.len()) || !target.upcast || !target.const_as_immediate {
        return None;
    }
    let first = nodes.first()?;
    let last = nodes.last()?;
    let dest = lowered.variables[first.inputs[0].var_id].ty;
    let limit = priv_const_folding_info(db).signed_interval(db, dest)?;
    let [mut pivot, mut rhs] = first.inputs;
    if op == Operation::Add && Term::source(db, lowered, defs, rhs).is_none() {
        std::mem::swap(&mut pivot, &mut rhs);
    }
    let mut ranges = Vec::with_capacity(nodes.len());
    let mut terms = Vec::new();
    let mut constant = 0i128;
    for (i, node) in nodes.iter().enumerate() {
        if node.deps != [i.checked_sub(1), None] {
            return None;
        }
        let t = Term::source(db, lowered, defs, if i == 0 { rhs } else { node.inputs[1] })?;
        if !limit.includes(t.range) {
            return None;
        }
        ranges.push(t.range);
        if t.usage.is_none() { constant = constant.checked_add(t.range.lo)? } else { terms.push(t) }
    }
    // Identical immutable terms also give monotonicity, even if the
    // sign is unknown at compile time. Never infer identity by type.
    let same = terms.len() == nodes.len()
        && terms.iter().all(|t| t.usage.unwrap().var_id == terms[0].usage.unwrap().var_id);
    let operation = if same {
        if nodes.len() < 3 && ranges[0].lo >= 0 {
            return None;
        }
        terms.truncate(1);
        terms.push(Term::constant(db, nodes.len() as i128));
        Operation::Mul
    } else {
        // Leave the existing nonnegative DAG path alone.
        if terms.len() == nodes.len() && ranges.iter().all(|x| x.lo >= 0) {
            return None;
        }
        if !enclosed(&ranges) {
            return None;
        }
        if constant != 0 || terms.is_empty() {
            terms.push(Term::constant(db, constant))
        }
        Operation::Add
    };
    let (&seed, rest) = terms.split_first()?;
    if !limit.includes(seed.range) {
        return None;
    }
    let mut ty = seed.ty;
    let mut range = seed.range;
    let (helper, name) = names(operation);
    let mut steps = Vec::with_capacity(rest.len());
    for &term in rest {
        range = range.plan(operation, term.range, limit, target)?;
        let result = bounded_int_ty(db, range.lo.into(), range.hi.into());
        let args = [ty, term.ty].map(GenericArgumentId::Type).to_vec();
        let function = bounded_function(db, helper, name, args, &[("Result", result)])?;
        steps.push(Step { function, rhs: term, result });
        ty = result;
    }
    let mut end = checked(lowered, last.block)?.clone();
    let site = (last.block, end.location);
    let mut sum = seed.emit(db, lowered, site);
    for step in steps {
        let other = step.rhs.emit(db, lowered, site);
        sum = wide::call(db, lowered, site, step.function, vec![sum, other], step.result);
    }
    let args = [ty, dest].map(GenericArgumentId::Type).to_vec();
    let cast = db.core_info().upcast_fn.concretize(db, args).lowered(db);
    let subtotal = wide::call(db, lowered, site, cast, vec![sum], dest);
    end.inputs = vec![pivot, subtotal];
    connect(lowered, nodes, end, covered);
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefixes_and_suffixes() {
        let point = |lo| Signed { lo, hi: lo };
        let byte = Signed { lo: -128, hi: 127 };
        assert!(enclosed(&[point(128), byte, point(128)]));
        assert!(enclosed(&[point(-127), byte, point(-127)]));
        for bad in [
            [point(127), byte, point(129)],
            [point(129), byte, point(127)],
            [point(-127), byte, point(-126)],
            [point(i128::MAX), point(1), point(0)],
            [point(i128::MIN), point(-1), point(0)],
        ] {
            assert!(!enclosed(&bad));
        }
    }
}
