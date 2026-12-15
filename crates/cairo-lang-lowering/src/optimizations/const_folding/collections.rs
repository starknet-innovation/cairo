//! Preserve the element type of a private producer → wrapper → consumer path.
//! All bodies coexist with their original signatures. Nothing about a public
//! input, a sidecar certificate, or an unchecked field value is assumed.
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{self, CorelibSemantic};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::{
    ConcreteVariant, GenericArgumentId, MatchArmSelector, TypeId, TypeLongId,
};
use cairo_lang_utils::{Intern, require};
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::{LoweringGroup, allow_parameter_specialization};
use crate::ids::{
    CollectionKind as Kind, ConcreteFunctionWithBodyId as FnId,
    ConcreteFunctionWithBodyLongId as Long, FunctionId, SemanticFunctionIdEx, SpecializedFunction,
    SpecializedFunctionId,
};
use crate::optimizations::OptimizationTarget;
use crate::optimizations::loop_invariant::changes_inputs;
use crate::optimizations::trim_unused_params::unused_parameters;
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::specialization::SpecializationArg;
use crate::{
    BlockEnd, BlockId, Lowered, LoweringStage, MatchInfo, Statement, StatementCall, VarRemapping,
    Variable, VariableId,
};

fn ty<'db>(db: &'db dyn Database, name: &str, args: Vec<GenericArgumentId<'db>>) -> TypeId<'db> {
    corelib::get_core_ty_by_name(db, SmolStrId::from(db, name), args)
}

fn variant<'db>(
    db: &'db dyn Database,
    base: FnId<'db>,
    kind: Kind,
    item: TypeId<'db>,
) -> Option<SpecializedFunctionId<'db>> {
    if matches!(base.long(db),Long::Specialized(s) if s.long(db).collection.is_some()) {
        return None;
    }
    let n = base.signature(db, LoweringStage::Monomorphized).ok()?.params.len();
    Some(
        SpecializedFunction {
            base,
            args: vec![SpecializationArg::NotSpecialized; n],
            narrow_result: false,
            collection: Some((kind, item)),
        }
        .intern(db),
    )
}

struct Layout<'db> {
    tuple: TypeId<'db>,
    result: TypeId<'db>,
    ok: ConcreteVariant<'db>,
    err: ConcreteVariant<'db>,
}
impl<'db> Layout<'db> {
    fn new(db: &'db dyn Database, fields: Vec<TypeId<'db>>) -> Self {
        let tuple = TypeLongId::Tuple(fields).intern(db);
        let result = corelib::get_panic_ty(db, tuple);
        let tag = |name: &str| {
            corelib::get_core_enum_concrete_variant(
                db,
                SmolStrId::from(db, "PanicResult"),
                vec![GenericArgumentId::Type(tuple)],
                SmolStrId::from(db, name),
            )
        };
        Self { tuple, result, ok: tag("Ok"), err: tag("Err") }
    }
}

struct Edit<'a, 'db> {
    db: &'db dyn Database,
    base: FnId<'db>,
    old: &'a Lowered<'db>,
    body: Lowered<'db>,
    uses: UseSites,
    item: TypeId<'db>,
    array: TypeId<'db>,
    span: TypeId<'db>,
}
impl<'a, 'db> Edit<'a, 'db> {
    fn new(
        db: &'db dyn Database,
        base: FnId<'db>,
        old: &'a Lowered<'db>,
        item: TypeId<'db>,
    ) -> Self {
        let app = |name| ty(db, name, vec![GenericArgumentId::Type(item)]);
        Self {
            db,
            base,
            old,
            body: old.clone(),
            uses: UseSites::analyze(old),
            item,
            array: app("Array"),
            span: app("Span"),
        }
    }
    /// Check use cardinality as well as identity at each site. This rules
    /// out hidden snapshot observers, further aliases and reused cursors.
    fn change(&mut self, v: VariableId, t: TypeId<'db>, uses: usize) -> Option<()> {
        require(
            self.uses.use_count(v) == uses && self.body.variables[v].ty == self.old.variables[v].ty,
        )?;
        self.body.variables[v] =
            Variable::with_default_context(self.db, t, self.old.variables[v].location);
        Some(())
    }
    fn callee(&self, site: BlockId) -> Option<&'a StatementCall<'db>> {
        let Statement::Call(c) = self.old.blocks[site].statements.last()? else { return None };
        require(!c.with_coupon && !c.is_specialization_base_call && c.outputs.len() == 1)?;
        Some(c)
    }
    fn redirect(&mut self, b: BlockId, id: SpecializedFunctionId<'db>) -> Option<()> {
        let Statement::Call(c) = self.body.blocks[b].statements.last_mut()? else { return None };
        c.function = Long::Specialized(id).intern(self.db).function_id(self.db).ok()?;
        Some(())
    }
    // Retype one exact projection of an immediately matched successful return.
    fn receive(
        &mut self,
        b: BlockId,
        id: SpecializedFunctionId<'db>,
        before: TypeId<'db>,
        after: TypeId<'db>,
        uses: usize,
    ) -> Option<(BlockId, VariableId)> {
        let call = self.callee(b)?;
        let BlockEnd::Match { info: MatchInfo::Enum(m) } = &self.old.blocks[b].end else {
            return None;
        };
        let [ok, err] = m.arms.as_slice() else { return None };
        let &[payload] = ok.var_ids.as_slice() else { return None };
        let Statement::StructDestructure(tuple) =
            self.old.blocks[ok.block_id].statements.first()?
        else {
            return None;
        };
        require(call.outputs == [m.input.var_id] && tuple.input.var_id == payload)?;
        let mut fields =
            tuple.outputs.iter().map(|&v| self.old.variables[v].ty).collect::<Vec<_>>();
        let pos = unique(&fields, before)?;
        let old = Layout::new(self.db, fields.clone());
        require(
            ok.arm_selector == MatchArmSelector::VariantId(old.ok)
                && err.arm_selector == MatchArmSelector::VariantId(old.err),
        )?;
        fields[pos] = after;
        let new = Layout::new(self.db, fields);
        let target = body(self.db, id).as_ref()?;
        require(
            target.signature.return_type == new.result
                && target
                    .signature
                    .params
                    .iter()
                    .copied()
                    .eq(call.inputs.iter().map(|v| self.body.variables[v.var_id].ty)),
        )?;
        self.redirect(b, id)?;
        self.change(m.input.var_id, new.result, 1)?;
        self.change(payload, new.tuple, 1)?;
        self.change(tuple.outputs[pos], after, uses)?;
        let BlockEnd::Match { info: MatchInfo::Enum(m) } = &mut self.body.blocks[b].end else {
            return None;
        };
        m.concrete_enum_id = new.ok.concrete_enum_id;
        m.arms[0].arm_selector = MatchArmSelector::VariantId(new.ok);
        m.arms[1].arm_selector = MatchArmSelector::VariantId(new.err);
        Some((ok.block_id, tuple.outputs[pos]))
    }

    // Every path must either propagate the same error, return a typed
    // success tuple, or pass the updated cursor in the same recursive slot.
    fn exits(
        &mut self,
        id: SpecializedFunctionId<'db>,
        before: TypeId<'db>,
        after: TypeId<'db>,
        recursive: bool,
    ) -> Option<(BlockId, VariableId, Option<BlockId>)> {
        let db = self.db;
        let mut done = None;
        let mut back = None;
        require(self.old.signature.extra_rets.is_empty())?;
        for (bid, block) in self.old.blocks.iter() {
            let BlockEnd::Return(ret, _) = &block.end else { continue };
            let [result] = ret.as_slice() else { return None };
            let last = block.statements.last()?;
            if let Statement::Call(c) = last {
                require(
                    recursive
                        && back.replace(bid).is_none()
                        && self.callee(bid)?.outputs == [result.var_id]
                        && c.function.body(db).ok()?? == self.base,
                )?;
            } else if let Statement::EnumConstruct(tag) = last {
                require(tag.output == result.var_id)?;
                let TypeLongId::Tuple(fields) = self.old.variables[tag.input.var_id].ty.long(db)
                else {
                    return None;
                };
                if tag.variant == Layout::new(db, fields.clone()).ok {
                    let [.., Statement::StructConstruct(tuple), _] = block.statements.as_slice()
                    else {
                        return None;
                    };
                    require(
                        tuple.output == tag.input.var_id && fields.len() == tuple.inputs.len(),
                    )?;
                    let pos = unique(fields, before)?;
                    let mut adjusted = fields.clone();
                    adjusted[pos] = after;
                    let new = Layout::new(db, adjusted);
                    self.change(tuple.output, new.tuple, 1)?;
                    require(
                        done.replace((
                            bid,
                            tuple.inputs[pos].var_id,
                            Layout::new(db, fields.clone()),
                            new,
                        ))
                        .is_none(),
                    )?;
                }
            } else {
                return None;
            }
        }
        require(back.is_some() == recursive)?;
        let (bid, returned, old, new) = done?;
        require(self.body.signature.return_type == old.result)?;
        self.body.signature.return_type = new.result;
        for (block_id, block) in self.old.blocks.iter() {
            let BlockEnd::Return(ret, _) = &block.end else { continue };
            self.change(ret[0].var_id, new.result, 1)?;
            if Some(block_id) == back {
                self.redirect(block_id, id)?;
            } else {
                let Statement::EnumConstruct(tag) =
                    self.body.blocks[block_id].statements.last_mut()?
                else {
                    return None;
                };
                if block_id == bid {
                    tag.variant = new.ok
                } else {
                    require(tag.variant == old.err && old.err.ty == new.err.ty)?;
                    tag.variant = new.err;
                }
            }
        }
        Some((bid, returned, back))
    }
}

fn unique<T: PartialEq>(values: &[T], wanted: T) -> Option<usize> {
    let mut it = values.iter().enumerate().filter(|(_, v)| **v == wanted);
    let (idx, _) = it.next()?;
    it.next().is_none().then_some(idx)
}

impl<'a, 'db> Edit<'a, 'db> {
    fn array_op(&self, name: &'db str) -> FunctionId<'db> {
        ModuleHelper::core(self.db)
            .submodule("array")
            .function_id(name, vec![GenericArgumentId::Type(self.item)])
            .lowered(self.db)
    }
    fn param(
        &mut self,
        from: TypeId<'db>,
        to: TypeId<'db>,
        uses: usize,
    ) -> Option<(usize, VariableId)> {
        let slot = unique(&self.old.signature.params, from)?;
        let &input = self.old.parameters.get(slot)?;
        self.change(input, to, uses)?;
        self.body.signature.params[slot] = to;
        Some((slot, input))
    }

    /// The accumulator is used exactly twice: returned unchanged at normal
    /// exit, or extended by one proved integer on the recursive edge.
    fn emit(&mut self, id: SpecializedFunctionId<'db>) -> Option<()> {
        let db = self.db;
        let lib = priv_const_folding_info(db);
        let array = corelib::core_array_felt252_ty(db);
        let (slot, acc) = self.param(array, self.array, 2)?;
        let (_, result, back) = self.exits(id, array, self.array, true)?;
        require(acc == result)?;
        let back = back?;
        let edge = self.callee(back)?;
        let appended = edge.inputs.get(slot)?.var_id;
        self.change(appended, self.array, 1)?;
        let statements = &self.old.blocks[back].statements;
        let def = |v| {
            statements.iter().enumerate().find_map(|(i, s)| {
                let Statement::Call(c) = s else { return None };
                (c.outputs == [v] && !c.with_coupon && !c.is_specialization_base_call)
                    .then_some((i, c))
            })
        };
        let (index, append) = def(appended)?;
        let [dest, value] = append.inputs.as_slice() else { return None };
        require(dest.var_id == acc && append.function.get_extern(db)?.0 == lib.array_append)?;
        let (cast_site, cast) = def(value.var_id)?;
        let [input] = cast.inputs.as_slice() else { return None };
        let (widen_site, widen) = def(input.var_id)?;
        let [narrow] = widen.inputs.as_slice() else { return None };
        require(
            widen_site < cast_site
                && cast_site < index
                && lib.upcast_fns.contains(&widen.function.get_extern(db)?.0)
                && lib.upcast_fns.contains(&cast.function.get_extern(db)?.0),
        )?;
        let src = self.old.variables[narrow.var_id].ty;
        let (lo, hi) = lib.integer_endpoints(db, src)?;
        let (min, max) = lib.integer_endpoints(db, self.item)?;
        require(min <= lo && lo <= hi && hi <= max)?;
        self.change(value.var_id, self.item, 1)?;
        let args = [src, self.item].map(GenericArgumentId::Type).to_vec();
        let new = self.array_op("array_append");
        let stmts = &mut self.body.blocks[back].statements;
        let Statement::Call(c) = &mut stmts[cast_site] else { return None };
        c.function = db.core_info().upcast_fn.concretize(db, args).lowered(db);
        c.inputs = vec![*narrow];
        let Statement::Call(c) = &mut stmts[index] else { return None };
        c.function = new;
        Some(())
    }

    /// Only an empty array is a valid initial accumulator. No other
    /// invocation of the original producer sees this specialized type.
    fn forward(&mut self, id: SpecializedFunctionId<'db>) -> Option<()> {
        let db = self.db;
        let array = corelib::core_array_felt252_ty(db);
        let (done, result, _) = self.exits(id, array, self.array, false)?;
        let (b,_)=self.old.blocks.iter().find(|(_,block)|matches!(&block.end,BlockEnd::Match{info:MatchInfo::Enum(m)} if m.arms.first().is_some_and(|a|a.block_id==done)))?;
        let call = self.callee(b)?;
        let producer = call.function.body(db).ok()??;
        let producer_slot =
            unique(&producer.signature(db, LoweringStage::PostBaseline).ok()?.params, array)?;
        let dest = call.inputs.get(producer_slot)?.var_id;
        let lib = priv_const_folding_info(db);
        let idx=self.old.blocks[b].statements.iter().position(|s|matches!(s,Statement::Call(c)
            if c.outputs==[dest]&&c.inputs.is_empty()&&!c.with_coupon&&!c.is_specialization_base_call&&c.function.get_extern(db).is_some_and(|(id,_)|id==lib.array_new)))?;
        self.change(dest, self.array, 1)?;
        let new = self.array_op("array_new");
        let Statement::Call(c) = &mut self.body.blocks[b].statements[idx] else { return None };
        c.function = new;
        let producer = variant(db, producer, Kind::Emit, self.item)?;
        let (actual, v) = self.receive(b, producer, array, self.array, 1)?;
        require(done == actual && v == result)
    }

    fn finish(self) -> Option<Lowered<'db>> {
        validate(&self.body).ok()?;
        Some(self.body)
    }
}

#[salsa::tracked(returns(ref))]
pub(crate) fn body<'db>(
    db: &'db dyn Database,
    id: SpecializedFunctionId<'db>,
) -> Option<Lowered<'db>> {
    let plan = id.long(db);
    let (kind, item) = plan.collection?;
    let original = db.lowered_body(plan.base, LoweringStage::PostBaseline).ok()?;
    let mut edit = Edit::new(db, plan.base, original, item);
    match kind {
        Kind::Emit => edit.emit(id)?,
        Kind::Forward => edit.forward(id)?,
        Kind::Visit => edit.visit(id)?,
    }
    edit.finish()
}

fn array_span<'db>(db: &'db dyn Database) -> TypeId<'db> {
    ty(db, "Span", vec![GenericArgumentId::Type(ty(db, "felt252", vec![]))])
}

impl<'a, 'db> Edit<'a, 'db> {
    fn rewrap(&mut self, snapshot: VariableId, span: VariableId) -> Option<()> {
        let snapshot_ty = TypeLongId::Snapshot(self.array).intern(self.db);
        require(self.old.blocks.iter().any(|(_,b)|b.statements.iter().any(|s|matches!(s,
            Statement::StructConstruct(c) if c.output==span&&c.inputs.len()==1&&c.inputs[0].var_id==snapshot
        ))))?;
        self.change(snapshot, snapshot_ty, 1)?;
        self.change(span, self.span, 1)
    }

    /// A fixed-width pop preserves its length check and the cursor on
    /// both arms. Every lane must flow directly into one checked cast.
    fn visit(&mut self, id: SpecializedFunctionId<'db>) -> Option<()> {
        let db = self.db;
        let old_span = array_span(db);
        let (slot, input) = self.param(old_span, self.span, 1)?;
        let (_, returned, back) = self.exits(id, old_span, self.span, true)?;
        let next = self.callee(back?)?.inputs.get(slot)?.var_id;
        let (site, pop, source) = self.old.blocks.iter().find_map(|(site, block)| {
            let BlockEnd::Match { info: MatchInfo::Extern(pop) } = &block.end else { return None };
            let [arg] = pop.inputs.as_slice() else { return None };
            block
                .statements
                .iter()
                .any(|s| {
                    matches!(s, Statement::StructDestructure(d)
                if d.input.var_id==input&&d.outputs==[arg.var_id])
                })
                .then_some((site, pop, arg.var_id))
        })?;
        let [some, none] = pop.arms.as_slice() else { return None };
        let &[rest, boxed] = some.var_ids.as_slice() else { return None };
        let &[empty] = none.var_ids.as_slice() else { return None };
        self.rewrap(rest, next)?;
        self.rewrap(empty, returned)?;
        let [
            Statement::Desnap(take),
            Statement::Unbox(unbox),
            Statement::StructDestructure(parts),
            ..,
        ] = self.old.blocks[some.block_id].statements.as_slice()
        else {
            return None;
        };
        require(
            take.input.var_id == boxed
                && unbox.input.var_id == take.output
                && parts.input.var_id == unbox.output,
        )?;
        let count = parts.outputs.len();
        require((1..=32).contains(&count))?;
        let felt = ty(db, "felt252", vec![]);
        let snapshot = TypeLongId::Snapshot(self.array).intern(db);
        let prior = super::windows::typed_pop(db, felt, count, self.old.variables[source].ty)?;
        let new = super::windows::typed_pop(db, self.item, count, snapshot)?;
        require(
            pop.function == prior.0
                && some.arm_selector
                    == MatchArmSelector::VariantId(corelib::option_some_variant(db, prior.2))
                && none.arm_selector
                    == MatchArmSelector::VariantId(corelib::option_none_variant(db, prior.2)),
        )?;
        self.change(source, snapshot, 1)?;
        self.change(boxed, new.2, 1)?;
        self.change(take.output, corelib::core_box_ty(db, new.1), 1)?;
        self.change(unbox.output, new.1, 1)?;
        let BlockEnd::Match { info: MatchInfo::Extern(m) } = &mut self.body.blocks[site].end else {
            return None;
        };
        m.function = new.0;
        m.arms[0].arm_selector =
            MatchArmSelector::VariantId(corelib::option_some_variant(db, new.2));
        m.arms[1].arm_selector =
            MatchArmSelector::VariantId(corelib::option_none_variant(db, new.2));
        let preds = compute_predecessor_counts(self.old);
        for &lane in &parts.outputs {
            let (block, cast, arg) = self.old.blocks.iter().find_map(|(b, block)| {
                let BlockEnd::Match { info: MatchInfo::Extern(m) } = &block.end else {
                    return None;
                };
                let [arg] = m.inputs.as_slice() else { return None };
                (arg.var_id == lane).then_some((b, m, *arg))
            })?;
            let [ok, fail] = cast.arms.as_slice() else { return None };
            let &[out] = ok.var_ids.as_slice() else { return None };
            let (op, args) = cast.function.get_extern(db)?;
            require(
                args.is_empty()
                    && priv_const_folding_info(db).downcast_fns.get(&op) == Some(&false)
                    && self.old.variables[lane].ty == felt
                    && self.old.variables[out].ty == self.item
                    && ok.arm_selector
                        == MatchArmSelector::VariantId(corelib::option_some_variant(db, self.item))
                    && fail.arm_selector
                        == MatchArmSelector::VariantId(corelib::option_none_variant(db, self.item))
                    && preds[ok.block_id.0] == 1,
            )?;
            self.change(lane, self.item, 1)?;
            self.body.blocks[block].end = BlockEnd::Goto(
                ok.block_id,
                VarRemapping { remapping: FromIterator::from_iter([(out, arg)]) },
            );
        }
        reorganize_blocks(&mut self.body);
        Some(())
    }
    fn rewrite(&mut self, b: BlockId, ok: BlockId, slot: usize) -> Option<()> {
        let db = self.db;
        let producer = self.callee(b)?.function.body(db).ok()??;
        let consumer = self.callee(ok)?.function.body(db).ok()??;
        // Trimming may have changed an argument's meaning without changing
        // its type or removing any slots. Refuse all such prior rewrites.
        for target in [producer, consumer] {
            require(target != self.base && !changes_inputs(db, target))?;
        }
        let array = corelib::core_array_felt252_ty(db);
        let forward = variant(db, producer, Kind::Forward, self.item)?;
        let visit = variant(db, consumer, Kind::Visit, self.item)?;
        let (_, v) = self.receive(b, forward, array, self.array, 1)?;
        let snap = self.old.blocks[ok].statements.iter().find_map(|s| match s {
            Statement::Snapshot(s) if s.input.var_id == v => Some(s),
            _ => None,
        })?;
        let span = self.callee(ok)?.inputs.get(slot)?.var_id;
        self.change(snap.original(), self.array, 0)?;
        self.rewrap(snap.snapshot(), span)?;
        self.receive(ok, visit, array_span(db), self.span, 0)?;
        // Caller trimming has already run. receive checked that the complete
        // post-baseline signatures agree with each actual argument. Reject
        // further trimming at either new call boundary.
        for variant in [forward, visit] {
            require(unused_parameters(db, Long::Specialized(variant).intern(db)).is_empty())?;
        }
        Some(())
    }
}

pub(crate) fn fold<'db>(db: &'db dyn Database, f: FnId<'db>, lowered: &mut Lowered<'db>) {
    if !db.optimizations().parameter_ranges()
        || !OptimizationTarget::get(db).upcast
        || !OptimizationTarget::get(db).multi_pop
        || matches!(f.long(db),Long::Specialized(s) if s.long(db).collection.is_some())
    {
        return;
    }
    let array = corelib::core_array_felt252_ty(db);
    for i in 0..lowered.blocks.len() {
        let b = BlockId(i);
        let block = &lowered.blocks[b];
        let BlockEnd::Match { info: MatchInfo::Enum(m) } = &block.end else { continue };
        let [ok, _] = m.arms.as_slice() else { continue };
        let target = &lowered.blocks[ok.block_id];
        let [
            Statement::StructDestructure(fields),
            Statement::Snapshot(snap),
            ..,
            Statement::Call(c),
        ] = target.statements.as_slice()
        else {
            continue;
        };
        if fields.outputs != [snap.input.var_id] || lowered.variables[snap.input.var_id].ty != array
        {
            continue;
        }
        let Some(slot) = unique(
            &c.inputs.iter().map(|v| lowered.variables[v.var_id].ty).collect::<Vec<_>>(),
            array_span(db),
        ) else {
            continue;
        };
        // Derive the requested representation from the actual typed reader.
        // This is only a search key; visit checks every lane and emit checks
        // the producer's real integer type independently.
        let Some(item) = requested_item(db, c) else { continue };
        if !allow_parameter_specialization(db) {
            return;
        }
        let mut edit = Edit::new(db, f, lowered, item);
        if edit.rewrite(b, ok.block_id, slot).is_some()
            && let Some(result) = edit.finish()
        {
            *lowered = result;
            return;
        }
    }
}

fn requested_item<'db>(db: &'db dyn Database, call: &StatementCall<'db>) -> Option<TypeId<'db>> {
    let target = call.function.body(db).ok()??;
    let body = db.lowered_body(target, LoweringStage::PostBaseline).ok()?;
    let lib = priv_const_folding_info(db);
    body.blocks.iter().find_map(|(_, b)| {
        let BlockEnd::Match { info: MatchInfo::Extern(m) } = &b.end else { return None };
        let [arg] = m.inputs.as_slice() else { return None };
        let (op, args) = m.function.get_extern(db)?;
        require(
            args.is_empty()
                && lib.downcast_fns.get(&op) == Some(&false)
                && body.variables[arg.var_id].ty == ty(db, "felt252", vec![]),
        )?;
        let &[v] = m.arms.first()?.var_ids.as_slice() else { return None };
        let t = body.variables[v].ty;
        ["u8", "u16", "u32", "u64"].iter().any(|&name| t == ty(db, name, vec![])).then_some(t)
    })
}
