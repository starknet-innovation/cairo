//! Compute a linear form without expanding shared expressions. Inputs
//! have already passed monotonicity, closure and common-failure checks.
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_utils::Intern;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use super::{Node, Operation, Site, Target, call};
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::{Lowered, Statement, StatementConst, VarUsage, Variable, VariableId};

pub(super) struct Plan<'db>(Vec<(VarUsage<'db>, u128)>);

impl<'db> Plan<'db> {
    pub(super) fn select(nodes: &[Node<'db>], op: Operation, target: Target) -> Option<Self> {
        if nodes.len() < 5
            || !target.field_sum
            || !target.const_as_immediate
            || !target.field_product
            || !(op == Operation::Add || (op == Operation::Sub && target.field_debit))
        {
            return None;
        }
        let mut demand = vec![0u128; nodes.len()];
        *demand.last_mut()? = 1;
        let mut terms = Vec::<(VarUsage<'db>, u128)>::new();
        let mut positions = UnorderedHashMap::<VariableId, usize>::default();
        // Opening balance stays positive even when the same variable
        // also occurs in the (all negative) remainder.
        if op == Operation::Sub {
            terms.push((nodes[0].inputs[0], 1));
        }
        for (i, node) in nodes.iter().enumerate().rev() {
            let weight = demand[i];
            if weight == 0 {
                return None;
            }
            if op == Operation::Sub && (node.deps != [i.checked_sub(1), None] || weight != 1) {
                return None;
            }
            for (j, operand) in node.inputs.iter().enumerate() {
                if let Some(k) = node.deps[j] {
                    if k >= i {
                        return None;
                    }
                    demand[k] = demand[k].checked_add(weight)?;
                } else if op == Operation::Add || j == 1 {
                    let pos = *positions.entry(operand.var_id).or_insert_with(|| {
                        terms.push((*operand, 0));
                        terms.len() - 1
                    });
                    terms[pos].1 = terms[pos].1.checked_add(weight)?;
                }
            }
        }
        let width = terms.iter().try_fold(0u128, |n, (_, k)| n.checked_add(*k))?;
        if width != nodes.last()?.width || width > super::MAX_LEAVES {
            return None;
        }
        let scales = terms.iter().filter(|(_, k)| *k > 1).count();
        // Charge for both a materialized coefficient and its product.
        let priced = terms.len().checked_sub(1)? + 2 * scales;
        (priced < nodes.len() && target.prefers_balance(nodes.len(), priced)).then_some(Self(terms))
    }

    pub(super) fn emit(
        self,
        db: &'db dyn Database,
        lowered: &mut Lowered<'db>,
        site: Site<'db>,
        lift: FunctionId<'db>,
        combine: FunctionId<'db>,
    ) -> VarUsage<'db> {
        let field = db.core_info().felt252;
        let mul = ModuleHelper::core(db).function_id("felt252_mul", vec![]).lowered(db);
        let mut result = None;
        for (input, k) in self.0 {
            let mut v = call(db, lowered, site, lift, vec![input], field);
            if k != 1 {
                let id = lowered.variables.alloc(Variable::with_default_context(db, field, site.1));
                let literal = ConstValue::Int(k.into(), field).intern(db);
                lowered.blocks[site.0]
                    .statements
                    .push(Statement::Const(StatementConst::new_flat(literal, id)));
                let c = VarUsage { var_id: id, location: site.1 };
                v = call(db, lowered, site, mul, vec![v, c], field);
            }
            result = Some(match result {
                None => v,
                Some(acc) => call(db, lowered, site, combine, vec![acc, v], field),
            });
        }
        result.expect("Certified region has at least one leaf")
    }
}
