import Lean

/-!
Refuting a proposition by a search for a counterexample whose result the kernel checks.

`assay_refute` proves `¬ p` for a `p` that quantifies over infinite types or compares functions,
such as the actions of a state monad. It picks small closed terms for the binders of `p` in a fixed
order, needs no generator and no compiled code, and builds a proof from the one that `p` fails on.
-/

open Lean Meta Elab Tactic

namespace Leanassay

register_option assay.witnessTries : Nat := {
  defValue := 512
  descr := "the most instances of a specification that `assay_refute` evaluates"
}

/-- The definitions outside Lean's own libraries that an expression reaches. -/
def ownDefinitions (e : Expr) : CoreM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  let mut seen : NameSet := {}
  let mut pending := e.getUsedConstants
  while !pending.isEmpty do
    let c := pending.back!
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some (.defnInfo d) := env.find? c | continue
    if let some idx := env.getModuleIdxFor? c then
      if [`Init, `Std, `Lean].contains env.header.moduleNames[idx.toNat]!.getRoot then continue
    out := out.push c
    pending := pending ++ d.value.getUsedConstants
  return out

/-- The numbers worth trying for a specification: 0 to 3, and each literal in it with its
neighbors. -/
def numbersOf (es : Array Expr) : MetaM (Array Nat) := do
  let numbers ← IO.mkRef #[0, 1, 2, 3]
  for e in es do
    e.forEach fun
      | .lit (.natVal n) =>
        for k in [n, n + 1, n - 1] do
          numbers.modify fun ks => if ks.contains k then ks else ks.push k
      | _ => pure ()
  numbers.get

/-- The value of a closed decidable proposition, computed by the kernel, with its `Decidable`
instance. `none` when it has no instance or its evaluation is stuck. -/
def kernelDecide? (p : Expr) : MetaM (Option (Bool × Expr)) := do
  let .some inst ← trySynthInstance (mkApp (mkConst ``Decidable) p) | return none
  let .ok value := Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars (mkApp2 (mkConst ``Decidable.decide) p inst))
    | return none
  if value.isConstOf ``Bool.true then return some (true, inst)
  if value.isConstOf ``Bool.false then return some (false, inst)
  return none

/-- A proof of `p` by kernel evaluation, by reflexivity, or from proofs of the fields of a
proposition with one constructor. -/
partial def proveInstance? (p : Expr) : MetaM (Option Expr) := do
  let p := p.headBeta
  match ← kernelDecide? p with
  | some (true, inst) =>
    return some (mkApp3 (mkConst ``of_decide_eq_true) p inst (← mkEqRefl (toExpr true)))
  | some (false, _) => return none
  | none =>
    let p ← whnf p
    if p.isConstOf ``True then return some (mkConst ``True.intro)
    if let some (_, a, b) := p.eq? then
      if ← isDefEq a b then return some (← mkEqRefl a)
    if let some (a, b) := p.and? then
      let some ha ← proveInstance? a | return none
      let some hb ← proveInstance? b | return none
      return some (← mkAppM ``And.intro #[ha, hb])
    return none

/-- At most `width` closed values of a type, simple ones first. An inductive type gets the
applications of its constructors, `fuel` levels deep when it is recursive, and a function type the
identity and the constant functions. -/
partial def candidates (numbers : Array Nat) (width : Nat) (ty : Expr) (fuel : Nat := 3) :
    MetaM (Array Expr) := do
  let ty ← whnf ty
  if ← isProp ty then return (← proveInstance? ty).toArray
  if (← isClass? ty).isSome then
    if let .some inst ← trySynthInstance ty then return #[inst]
  if ty.isProp then return #[mkConst ``True, mkConst ``False].take width
  if ty.isSort then return if ← isDefEq ty (mkSort .one) then #[mkConst ``Nat] else #[]
  if let .forallE n d b bi := ty then
    if b.hasLooseBVars then return #[]
    let same ← isDefEq d b
    let consts ← candidates numbers width b fuel
    let ident := if same then #[Expr.lam n d (.bvar 0) bi] else #[]
    return (ident ++ consts.map (Expr.lam n d · bi)).take width
  let .const ind us := ty.getAppFn | return #[]
  let of {α : Type} [ToExpr α] (xs : Array α) := (xs.take width).map toExpr
  match ind with
  | ``Nat => return of numbers
  | ``Int => return of (numbers.flatMap fun (n : Nat) =>
      if n == 0 then #[(0 : Int)] else #[(n : Int), -(n : Int)])
  | ``String => return of #["", "a", "b", "ab", " ", "0", "é"]
  | ``Char => return of #['a', 'b', ' ', '0', '\n', 'é', '😀']
  | _ =>
  let some (.inductInfo info) := (← getEnv).find? ind | return #[]
  if info.numIndices != 0 then return #[]
  let fuel' := if info.isRec then fuel - 1 else fuel
  let mut perCtor : Array (Array Expr) := #[]
  for c in info.ctors do
    let ci ← getConstInfoCtor c
    if ci.numFields != 0 && info.isRec && fuel == 0 then continue
    let params := ty.getAppArgs
    let ctorType ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us) params
    -- Partial applications with the type of what is left and the sum of the positions chosen.
    let mut partials := #[(mkAppN (.const c us) params, ctorType, 0)]
    for _ in [0:ci.numFields] do
      let mut next := #[]
      let mut known : Option (Expr × Array Expr) := none
      for (e, t, weight) in partials do
        let .forallE _ d b _ ← whnf t | continue
        let values ← match known with
          | some (d', vs) => if d' == d then pure vs else candidates numbers width d fuel'
          | none => candidates numbers width d fuel'
        known := some (d, values)
        for v in values, i in [0:values.size] do
          next := next.push (mkApp e v, b.instantiate1 v, weight + i)
      partials := ((List.range (next.size + width)).foldl (init := #[]) fun acc w =>
        if acc.size ≥ width then acc else acc ++ next.filter (·.2.2 == w)).take width
    perCtor := perCtor.push (partials.map (·.1))
  let mut out := #[]
  for i in [0:width] do
    for values in perCtor do
      if let some v := values[i]? then out := out.push v
  return out.take width

/-- A proof of `False` from `h : p`. Tries `width` values for each binder and stops when `tries`
evaluations are used up. -/
partial def refuteFrom? (numbers : Array Nat) (width : Nat) (tries : IO.Ref Nat) (h p : Expr) :
    MetaM (Option Expr) := withIncRecDepth do
  if (← tries.get) == 0 then return none
  let p := (← whnfCore (← instantiateMVars p)).consumeMData
  if p.isConstOf ``False then return some h
  match ← kernelDecide? p with
  | some (true, _) =>
    tries.modify (· - 1)
    return none
  | some (false, inst) =>
    return some (mkApp (mkApp3 (mkConst ``of_decide_eq_false) p inst (← mkEqRefl (toExpr false))) h)
  | none => pure ()
  let recurse := refuteFrom? numbers width tries
  if let .forallE _ d b _ := p then
    for v in ← candidates numbers width d do
      if let some proof ← recurse (mkApp h v) (b.instantiate1 v) then return some proof
    return none
  if let .app (.const ``Not _) q := p then
    return (← proveInstance? q).map (mkApp h ·)
  if p.isAppOfArity ``Or 2 then
    let sides := #[p.appFn!.appArg!, p.appArg!]
    let proofs ← sides.mapM fun q => withLocalDeclD `h q fun x => do
      (← recurse x q).mapM (mkLambdaFVars #[x] ·)
    let #[some left, some right] := proofs | return none
    return some (mkApp6 (mkConst ``Or.elim) sides[0]! sides[1]! (mkConst ``False) h left right)
  if let some (ty, f, g) := p.eq? then
    tries.modify (· - 1)
    let ty ← whnf ty
    if let .forallE _ d _ _ := ty then
      for v in ← candidates numbers width d do
        let h' ← mkCongrFun h v
        let p' ← mkEq (mkApp f v).headBeta (mkApp g v).headBeta
        if let some proof ← recurse h' p' then return some proof
      return none
    let f ← whnf f
    let g ← whnf g
    return ← constructorClash (← mkExpectedTypeHint h (← mkEq f g)) f g
  if let .const c _ := p.getAppFn then
    if let some (.inductInfo info) := (← getEnv).find? c then
      let [ctor] := info.ctors | return none
      if info.isRec || info.numIndices != 0 || !isStructure (← getEnv) c then return none
      for i in [0:(← getConstInfoCtor ctor).numFields] do
        let field := mkProj c i h
        let fieldType ← inferType field
        unless ← isProp fieldType do return none
        if let some proof ← recurse field fieldType then return some proof
      return none
  let some p' ← unfoldDefinition? p | return none
  recurse h p'
where
  /-- For `h : a = b` in a type without decidable equality: different constructors, or a pair of
  fields that can be refuted. -/
  constructorClash (h a b : Expr) : MetaM (Option Expr) := do
    let some ca ← isConstructorApp? a | return none
    let some cb ← isConstructorApp? b | return none
    if ca.name != cb.name then return some (← mkNoConfusion (mkConst ``False) h)
    let imp ← mkNoConfusion (mkConst ``False) h
    let .forallE _ d _ _ ← whnf (← inferType imp) | return none
    let proof ← forallTelescope d fun eqs _ => do
      for e in eqs do
        -- Lean states the equalities of the fields as heterogeneous ones.
        let e ← if (← inferType e).isHEq then
            let some e ← observing? (mkEqOfHEq e) | continue
            pure e
          else pure e
        let q ← inferType e
        if let some proof ← refuteFrom? numbers width tries e q then
          return some (← mkLambdaFVars eqs proof)
      return none
    return proof.map (mkApp imp ·)

/-- Proves `¬ p` by finding values for the binders of `p` on which it fails. The number of values
per binder doubles until a counterexample is found or `assay.witnessTries` runs out. -/
elab "assay_refute" : tactic => liftMetaTactic fun goal => goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some p := (← whnfR target).not? | throwError "assay_refute: the goal is not a negation"
  let numbers ← numbersOf
    (#[p] ++ (← (← ownDefinitions p).mapM fun n => return (← getConstInfo n).value!))
  let tries ← IO.mkRef (assay.witnessTries.get (← getOptions))
  let proof? ← withLocalDeclD `h p fun h => do
    for width in [1, 2, 4, 8, 16] do
      if let some proof ← refuteFrom? numbers width tries h p then
        return some (← mkLambdaFVars #[h] proof)
    return none
  let some proof := proof? | throwError "assay_refute: no counterexample found for{indentExpr p}"
  goal.assign proof
  return []

/-- Proves a specification of a concrete implementation by unfolding the definitions outside Lean's
libraries that the goal reaches, for every value of its binders. -/
elab "assay_holds" : tactic => withMainContext do
  let goal ← getMainTarget
  let names ← ownDefinitions goal
  let ids := names.map (mkCIdent ·)
  evalTactic (← `(tactic| first
    | rfl
    | ((repeat intro _); rfl)
    | (simp [$[$ids:ident],*]; done)
    | (simp [$[$ids:ident],*]; omega)
    | (constructor <;> intros <;> first
        | rfl
        | decide +kernel
        | (simp [$[$ids:ident],*]; done)
        | (simp [$[$ids:ident],*]; omega)
        | grind [$[$ids:ident],*])
    | grind [$[$ids:ident],*]))

end Leanassay
