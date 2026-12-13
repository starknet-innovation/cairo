//! Schedule checks across changes of direction. Never replace a
//! credit error with a debit error. A step in the opposite direction
//! lies between the preceding value and the starting value, so it
//! cannot be the first to fail.
use cairo_lang_semantic::GenericArgumentId;
use cairo_lang_semantic::corelib::{CorelibSemantic, bounded_int_ty};
use num_traits::ToPrimitive;
use salsa::Database;

use super::super::{checked, closed_panic, independent, same_failure, wide};
use super::{Operation, Signed, Target, Term, bounded_function, names, priv_const_folding_info};
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::ids::SemanticFunctionIdEx;
use crate::optimizations::proof::correlated::{Change, certify};
use crate::optimizations::proof::schedule::{Update, WINDOW, schedule};
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{BlockEnd, BlockId, Lowered, MatchExternInfo, VarUsage};

#[path = "subtotal.rs"]
mod subtotal;

struct Movement<'db> {
    block: BlockId,
    base: VarUsage<'db>,
    op: Operation,
    amount: Term<'db>,
}

fn direction<'db>(db: &'db dyn Database, info: &MatchExternInfo<'db>) -> Option<Operation> {
    let lib = priv_const_folding_info(db);
    let (f, args) = info.function.get_extern(db)?;
    if !args.is_empty() {
        return None;
    }
    match info.arms.len() {
        2 if lib.uadd_fns.contains(&f) => Some(Operation::Add),
        2 if lib.usub_fns.contains(&f) => Some(Operation::Sub),
        3 if lib.iadd_fns.contains(&f) => Some(Operation::Add),
        3 if lib.isub_fns.contains(&f) => Some(Operation::Sub),
        _ => None,
    }
}

struct Analysis {
    defs: DefSites,
    preds: Vec<usize>,
    uses: UseSites,
    visited: Vec<bool>,
}

impl Analysis {
    fn collect<'db>(
        &mut self,
        db: &'db dyn Database,
        lowered: &Lowered<'db>,
        mut block: BlockId,
    ) -> Vec<Movement<'db>> {
        let mut steps = Vec::new();
        let mut previous = None;
        while let Some(info) = checked(lowered, block) {
            if self.visited[block.0]
                || steps.len() == WINDOW
                || info.arms[1..].iter().any(|a| self.uses.use_count(a.var_ids[0]) != 0)
            {
                break;
            }
            let Some(op) = direction(db, info) else { break };
            let [mut base, mut rhs] = [info.inputs[0], info.inputs[1]];
            if op == Operation::Add && previous == Some(rhs.var_id) {
                std::mem::swap(&mut base, &mut rhs);
            }
            if previous.is_some_and(|p| p != base.var_id) {
                break;
            }
            let Some(amount) = Term::source(db, lowered, &self.defs, rhs) else { break };
            if amount.range.lo < 0 {
                break;
            }
            let ok = &info.arms[0];
            let ty = lowered.variables[base.var_id].ty;
            if ty != lowered.variables[rhs.var_id].ty || ty != lowered.variables[ok.var_ids[0]].ty {
                break;
            }
            steps.push(Movement { block, base, op, amount });
            self.visited[block.0] = true;
            let next = ok.block_id;
            if next.0 <= block.0
                || self.preds[next.0] != 1
                || self.uses.use_count(ok.var_ids[0]) != 1
                || !lowered.blocks[next].statements.iter().all(|s| independent(db, s))
            {
                break;
            }
            previous = Some(ok.var_ids[0]);
            block = next;
        }
        steps
    }
}

/// Only movements in the normalized direction can fail first.
fn handlers<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    xs: &[Movement<'db>],
) -> Option<()> {
    let last = xs.last()?;
    let end = checked(lowered, last.block)?;
    for m in xs {
        let same = m.op == last.op;
        if same {
            let current = checked(lowered, m.block)?;
            if current.function != end.function
                || current.arms.len() != end.arms.len()
                || current.arms[1..].iter().zip(&end.arms[1..]).any(|(a, b)| {
                    !same_failure(lowered, a.block_id, b.block_id)
                        && !closed_panic(db, lowered, a.block_id)
                            .is_some_and(|p| Some(p) == closed_panic(db, lowered, b.block_id))
                })
            {
                return None;
            }
        }
    }
    Some(())
}

fn correlated_plan<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    xs: &[Movement<'db>],
    limit: Signed,
) -> Option<subtotal::Plan<'db>> {
    let changes = xs
        .iter()
        .map(|m| Change {
            update: Update { op: m.op, amount: m.amount.range },
            key: m.amount.usage.map(|v| v.var_id.index()),
        })
        .collect::<Vec<_>>();
    let range = certify(&changes, limit.hi, Target::get(db))?;
    handlers(db, lowered, xs)?;
    // The normalized expression must be typable without correlated facts.
    subtotal::cheaper(db, xs, limit, range)
}

fn independent_range(xs: &[Movement<'_>], limit: Signed, target: Target) -> Option<Signed> {
    let first = xs.first()?;
    let last = xs.last()?;
    let mut range = first.amount.range;
    let mut peak = range.lo;
    if first.op != last.op || !limit.includes(range) {
        return None;
    }

    for m in &xs[1..] {
        let same = m.op == last.op;
        let op = if same { Operation::Add } else { Operation::Sub };
        range = range.plan(op, m.amount.range, limit, target)?;
        peak = peak.max(range.lo);
    }
    if range.lo != peak {
        return None;
    }

    Some(range)
}

/// Validate the exact subrange again while constructing its typed subtotal.
/// In particular the scheduled step's handler must also serve all possible
/// earlier failures, including distinct copies of the same closed panic.
fn emit<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    xs: &[Movement<'db>],
    limit: Signed,
    alternative: Option<subtotal::Plan<'db>>,
) -> Option<()> {
    let first = xs.first()?;
    let last = xs.last()?;
    let mut end = checked(lowered, last.block)?.clone();
    let target = Target::get(db);
    let site = (last.block, end.location);
    let dest = lowered.variables[first.base.var_id].ty;

    handlers(db, lowered, xs)?;
    let plan = match alternative {
        Some(p) => Some(p),
        None => {
            let range = independent_range(xs, limit, target)?;
            subtotal::cheaper(db, xs, limit, range)
        }
    };
    let (ty, sum) = if let Some(plan) = plan {
        plan.emit(db, lowered, site)
    } else {
        let mut ty = first.amount.ty;
        let mut sum = first.amount.emit(db, lowered, site);
        let mut interval = first.amount.range;
        for m in &xs[1..] {
            let op = if m.op == last.op { Operation::Add } else { Operation::Sub };
            interval = interval.plan(op, m.amount.range, limit, target)?;
            let result = bounded_int_ty(db, interval.lo.into(), interval.hi.into());
            let (helper, name) = names(op);
            let args = [ty, m.amount.ty].map(GenericArgumentId::Type).to_vec();
            let function = bounded_function(db, helper, name, args, &[("Result", result)])?;
            let rhs = m.amount.emit(db, lowered, site);
            sum = wide::call(db, lowered, site, function, vec![sum, rhs], result);
            ty = result;
        }
        (ty, sum)
    };
    let args = [ty, dest].map(GenericArgumentId::Type).to_vec();
    let cast = db.core_info().upcast_fn.concretize(db, args).lowered(db);
    let total = wide::call(db, lowered, site, cast, vec![sum], dest);
    end.inputs = vec![first.base, total];
    for m in &xs[..xs.len() - 1] {
        let next = checked(lowered, m.block)?.arms[0].block_id;
        lowered.blocks[m.block].end = BlockEnd::Goto(next, Default::default());
    }
    lowered.blocks[last.block].end = BlockEnd::Match { info: crate::MatchInfo::Extern(end) };
    Some(())
}

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    // Most functions have no direction changes. Delay building all
    // analyses and the transaction until we find a candidate.
    let mut mixed = false;
    let mut starts = vec![];
    for (block, _) in lowered.blocks.iter() {
        let Some(info) = checked(lowered, block) else { continue };
        let Some(next) = checked(lowered, info.arms[0].block_id) else { continue };
        if !next.inputs.iter().any(|x| x.var_id == info.arms[0].var_ids[0]) {
            continue;
        }
        let Some(a) = direction(db, info) else { continue };
        let Some(b) = direction(db, next) else { continue };
        mixed |= a != b;
        starts.push(block);
    }
    if !mixed {
        return;
    }
    let mut analysis = Analysis {
        defs: DefSiteAnalysis::analyze(lowered),
        preds: compute_predecessor_counts(lowered),
        uses: UseSites::analyze(lowered),
        visited: vec![false; lowered.blocks.len()],
    };
    let lib = priv_const_folding_info(db);
    let mut proposed = None;
    for block in starts {
        if analysis.visited[block.0] {
            continue;
        }
        let steps = analysis.collect(db, lowered, block);
        if steps.len() < 3 {
            continue;
        }
        let ty = lowered.variables[steps[0].base.var_id].ty;
        let Some(span) = lib.type_value_ranges.get(&ty) else { continue };
        let max = span.max.to_i128().unwrap_or(i128::MAX);
        let updates =
            steps.iter().map(|m| Update { op: m.op, amount: m.amount.range }).collect::<Vec<_>>();
        let plan = schedule(&updates, max, Target::get(db));
        let limit = Signed { lo: 0, hi: max };
        // Try to beat the partition only when it leaves multiple checks.
        if plan.as_ref().is_none_or(|v| v.as_slice() != [(0, steps.len())])
            && let Some(total) = correlated_plan(db, lowered, &steps, limit)
        {
            let tx = proposed.get_or_insert_with(|| lowered.clone());
            if emit(db, tx, &steps, limit, Some(total)).is_none() {
                return;
            }
            continue;
        }
        let Some(plan) = plan else { continue };
        let tx = proposed.get_or_insert_with(|| lowered.clone());
        for (start, end) in plan {
            if emit(db, tx, &steps[start..end], limit, None).is_none() {
                return;
            }
        }
    }
    if let Some(mut tx) = proposed {
        reorganize_blocks(&mut tx);
        if validate(&tx).is_ok() {
            *lowered = tx;
        }
    }
}
