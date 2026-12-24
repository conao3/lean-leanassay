import Lean
import Leanassay.Runtime
import Leanassay.Sample

/-!
Turning a theorem into executable checks.

A theorem `∀ xs, H₁ → … → Hₘ → C₁ ∧ … ∧ Cₖ` becomes one clause per conjunct `Cᵢ`. A clause is run
by drawing values for the data binders `xs`, deciding the hypotheses and the conjunct, and counting
the inputs that satisfied the hypotheses. When every binder has a small finite type, every input is
tried instead of a random sample. Random sampling prefers a custom or proxy `SampleableExt` over a
direct `Arbitrary` generator. Plausible's generic containers resolve their element generators by the
same rules and combine them with the corresponding Plausible generator.
-/

open Lean Meta Elab Plausible

namespace Leanassay

/-- Options of `#assay`. -/
register_option assay.samples : Nat := {
  defValue := 1000
  descr := "number of random inputs tried per clause"
}

register_option assay.seed : Nat := {
  defValue := 0
  descr := "seed of the random inputs, fixed so that a run is reproducible"
}

register_option assay.maxSize : Nat := {
  defValue := 30
  descr := "the bound that the sizes passed to the generators grow towards"
}

register_option assay.minSatisfied : Nat := {
  defValue := 20
  descr := "inputs satisfying the hypotheses needed before a clause counts as tested"
}

register_option assay.maxSamples : Nat := {
  defValue := 30000
  descr := "the most random inputs tried for a clause whose hypotheses are rarely satisfied"
}

register_option assay.enumLimit : Nat := {
  defValue := 4096
  descr := "the largest exhaustive input space or enumerated quantifier domain"
}

/-- One conjunct of a theorem's conclusion, with the theorem's binders and hypotheses. -/
structure Clause where
  /-- The theorem the clause comes from. -/
  theorem_ : Name
  /-- The position of the conjunct, from 1, or 0 when the conclusion is not a conjunction. -/
  index : Nat
  /-- `∀ xs, H₁ → … → Hₘ → Cᵢ`, closed. -/
  statement : Expr
  deriving Inhabited

/-- The column header of a clause. -/
def Clause.label (c : Clause) : String :=
  let n := c.theorem_.componentsRev.head!.toString
  if c.index == 0 then n else s!"{n}.{c.index}"

/-- Splits nested conjunctions, also under binders and hypotheses: `H → A ∧ B` gives `H → A` and
`H → B`. -/
partial def splitAnd (e : Expr) : MetaM (Array Expr) := do
  match e.and? with
  | some (a, b) => return (← splitAnd a) ++ (← splitAnd b)
  | none =>
    let .forallE _ _ b _ := e | return #[e]
    if !b.hasLooseBVars && b.and?.isNone && !b.isForall then return #[e]
    forallBoundedTelescope e (some 1) fun xs body => do
      let parts ← splitAnd body
      if parts.size == 1 then return #[e]
      parts.mapM (mkForallFVars xs ·)

/-- The clauses of a theorem with the given statement, after unfolding its `let` and `have`. -/
def clausesOf (thm : Name) (stmt : Expr) : MetaM (Array Clause) := do
  let stmt ← zetaReduce stmt
  forallTelescope stmt fun xs body => do
    let conjuncts ← splitAnd body
    if conjuncts.size == 1 then
      return #[{ theorem_ := thm, index := 0, statement := stmt }]
    conjuncts.mapIdxM fun i c => do
      return { theorem_ := thm, index := i + 1, statement := ← mkForallFVars xs c }

/-- How a clause ran. -/
inductive Outcome where
  /-- The clause could not be run; the string says why. -/
  | untestable (reason : String)
  | ran (summary : Summary)
  deriving Repr, BEq, Inhabited

/-- The values of a type when it is an enumeration (every constructor has no fields) or `Bool`. -/
def enumValues? (ty : Expr) : MetaM (Option (Array Expr)) := do
  let ty ← whnfR ty
  let .const n us := ty | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  if info.numParams != 0 || info.numIndices != 0 then return none
  let mut vals := #[]
  for c in info.ctors do
    let some (.ctorInfo ci) := (← getEnv).find? c | return none
    if ci.numFields != 0 then return none
    vals := vals.push (mkConst c us)
  return some vals

/-- A finite quantifier's domain, limited by the same option as exhaustive input enumeration.
Returns `none` rather than truncating when the domain exceeds `assay.enumLimit`, preserving the
soundness of `boolOf` and `Leanassay.assumed`. -/
def enumDomain? (ty : Expr) : MetaM (Option Expr) := do
  if ← isProp ty then return none
  let limit := assay.enumLimit.get (← getOptions)
  let domain ← whnfR ty
  if domain.isAppOfArity ``Fin 1 then
    let bound := domain.appArg!
    let some size ← getNatValue? bound | return none
    if size > limit then return none
    return some (mkApp (mkConst ``List.finRange) bound)
  let some vals ← enumValues? ty | return none
  if vals.size > limit then return none
  return some (← mkListLit ty vals.toList)

/-- The conjuncts of a proposition. -/
partial def conjuncts (e : Expr) : Array Expr :=
  match e.consumeMData.and? with
  | some (a, b) => conjuncts a ++ conjuncts b
  | none => #[e]

/-- The conjunction of propositions, `True` for none. -/
def mkAnds (ps : Array Expr) : Expr :=
  if ps.isEmpty then mkConst ``True else mkAndN ps.toList

/-- The `Bool` that is `k i fields` when `e` is built by the `i`-th constructor of its type, by
`casesOn` on `e`. -/
def casesBool (e : Expr) (k : Nat → Array Expr → MetaM Expr) : MetaM Expr := do
  let ty ← whnfD (← inferType e)
  let .const ind us := ty.getAppFn | throwError "not an inductive type"
  let .inductInfo info ← getConstInfo ind | throwError "not an inductive type"
  if info.numIndices != 0 then throwError "an inductive family"
  let params := ty.getAppArgs.extract 0 info.numParams
  let motive := Expr.lam `x ty (mkConst ``Bool) .default
  let mut app := mkAppN (mkConst (mkCasesOnName ind) (Level.one :: us)) (params ++ #[motive, e])
  for ctor in info.ctors, i in [0:info.ctors.length] do
    let cty ← instantiateForall (← getConstInfo ctor).type params
    let minor ← forallTelescope cty fun fields _ => do mkLambdaFVars fields (← k i fields)
    app := mkApp app minor
  return app

/-- The `Bool` that is `k fields` when `e` is built by the constructor `c` and `false` otherwise. -/
def ctorCase (e : Expr) (c : Name) (k : Array Expr → MetaM Expr) : MetaM Expr := do
  let .ctorInfo ci ← getConstInfo c | throwError "not a constructor"
  casesBool e fun i fields => if i == ci.cidx then k fields else pure (toExpr false)

/-- The body of the definition at the head of `p` applied to its arguments, when that definition
is not recursive and has not already been unfolded on the current `boolOf` branch. -/
def unfoldOnce? (p : Expr) (unfolded : NameSet := {}) : MetaM (Option Expr) := do
  let .const c us := p.getAppFn | return none
  if unfolded.contains c then return none
  let env ← getEnv
  let some (.defnInfo d) := env.find? c | return none
  let v := d.value.instantiateLevelParams d.levelParams us
  let isRecInduct (ind : Name) : Bool :=
    match env.find? ind with
    | some (.inductInfo ii) => ii.isRec
    | _ => false
  let isRec (e : Expr) : Bool := match e with
    | .const n _ =>
      n == c || n == ``WellFounded.fix || n == ``WellFounded.fixF ||
        n.componentsRev.head? == some (.str .anonymous "brecOn") ||
        (isAuxRecursor env n && !isCasesOnRecursor env n && isRecInduct n.getPrefix) ||
        (match env.find? n with
         | some (.recInfo ri) => isRecInduct ri.getMajorInduct
         | _ => false)
    | _ => false
  if (v.find? isRec).isSome then return none
  return some (v.beta p.getAppArgs)

/-- The unique constructor of a non-recursive, index-free proposition. -/
def propConstructor? (info : ConstantInfo) : Option Name := do
  let .inductInfo i := info | none
  let [ctor] := i.ctors | none
  if i.isRec || i.numIndices != 0 || !i.type.getForallBody.isProp then none else some ctor

/-- The constructor's field binders with the parameters of `p` instantiated, provided every
field is a proof. -/
def propFields? (p : Expr) : MetaM (Option Expr) := do
  let .const n us := p.getAppFn | return none
  let some info := (← getEnv).find? n | return none
  let some ctor := propConstructor? info | return none
  let ci ← getConstInfoCtor ctor
  let args := p.getAppArgs
  if args.size != ci.numParams then return none
  let ty ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us) args
  forallTelescope ty fun fields _ => do
    if ← fields.allM (fun f => do isProp (← inferType f)) then return some ty
    return none

/-- Replaces the proofs of hypotheses by `Leanassay.assumed`, which the compiler erases. Together
with `expandPropStructs` in `Leanassay/Collect.lean`, this is the only constructor of
`Leanassay.assumed` terms (tracked by `Leanassay/leankeel.toml`); code that takes a proof argument
(a precondition) runs safely because `boolOf` guarantees soundness and `verdict` evaluates the
conclusion only when every hypothesis evaluates to `true`. -/
def eraseProofs (hyps : Array Expr) (e : Expr) : MetaM Expr := do
  let mut e := e
  for h in hyps.reverse do
    if e.containsFVar h.fvarId! then
      let ty ← inferType h
      e := e.replaceFVar h (mkApp (mkConst ``Leanassay.assumed) ty)
  return e

mutual

/-- A `Bool` that is `true` when `p` holds: `decide p` when `p` has a `Decidable` instance, and
otherwise computed part by part. `∧`, `∨`, `¬`, `→` and `↔` are computed from their parts,
`∃ xs, e = c … xs ∧ Q xs` by matching `e` on the constructor `c`, `∃ x, x ∈ l ∧ Q x` with
`List.any`, `∀ x, x ∈ l → Q x` with `List.all`, a `match` on a value of a non-recursive type
by matching it, a proposition with one constructor and only proof fields by checking its fields in
order, and a non-recursive definition by unfolding it (tracking `unfolded` per branch to prevent
cycles). A universal constructor guard checks for the absence of a matching counterexample.
Quantifiers over small enums and known `Fin` bounds run over all values.
Soundness invariant: every branch returns `true` only when `p` actually holds; when a quantifier
domain exceeds `assay.enumLimit` or a subformula is not decidable, `boolOf` throws an error so the
clause becomes `untestable` rather than approximating `p`, keeping `Leanassay.assumed` sound.
The error names a part that is not decidable. -/
partial def boolOf (p : Expr) (unfolded : NameSet := {}) : MetaM Expr := withIncRecDepth do
  let mut p := (← instantiateMVars p).consumeMData
  while p.isHeadBetaTarget do p := p.headBeta
  if let some b ← observing? (mkDecide p) then return b
  if let some (a, b) := p.and? then
    return mkApp2 (mkConst ``and) (← boolOf a unfolded) (← boolOf b unfolded)
  if p.isAppOfArity ``Or 2 then
    return mkApp2 (mkConst ``or) (← boolOf p.appFn!.appArg! unfolded) (← boolOf p.appArg! unfolded)
  if p.isAppOfArity ``Not 1 then return mkApp (mkConst ``not) (← boolOf p.appArg! unfolded)
  if p.isAppOfArity ``Iff 2 then
    return mkApp (mkConst ``not)
      (mkApp2 (mkConst ``xor) (← boolOf p.appFn!.appArg! unfolded) (← boolOf p.appArg! unfolded))
  if p.isAppOfArity ``Exists 2 then
    if let some b ← existsOf p unfolded then return b
    let pred := p.appArg!
    let ty := p.appFn!.appArg!
    if let some domain ← enumDomain? ty then
      return ← withLocalDeclD `x ty fun x => do
        mkAppM ``List.any #[domain, ← mkLambdaFVars #[x] (← boolOf (mkApp pred x) unfolded)]
  if let .forallE n ty body bi := p then
    if !body.hasLooseBVars && (← isProp ty) then
      return mkApp2 (mkConst ``or)
        (mkApp (mkConst ``not) (← boolOf ty unfolded)) (← boolOf body unfolded)
    let r ← withLocalDecl n bi ty fun x => do
      let b := body.instantiate1 x
      if let .forallE _ h q _ := b then
        if !q.hasLooseBVars then
          if let some l ← memOf x h then
            return some (← mkAppM ``List.all #[l, ← mkLambdaFVars #[x] (← boolOf q unfolded)])
      if let some domain ← enumDomain? ty then
        return some (← mkAppM ``List.all #[domain, ← mkLambdaFVars #[x] (← boolOf b unfolded)])
      if let some counterexample ← ctorCounterexample b then
        let pred ← mkLambdaFVars #[x] counterexample
        if let some found ← existsOf (← mkAppM ``Exists #[pred]) unfolded then
          return some (mkApp (mkConst ``not) found)
      return none
    if let some b := r then return b
  if let .const r _ := p.getAppFn then
    if let some (.recInfo ri) := (← getEnv).find? r then
      let args := p.getAppArgs
      let some (.inductInfo ii) := (← getEnv).find? ri.getMajorInduct | pure ()
      if ri.numMotives == 1 && ri.numIndices == 0 && !ii.isRec
          && args.size == ri.numParams + 1 + ri.numMinors + 1 then
        let minors := args.extract (ri.numParams + 1) (ri.numParams + 1 + ri.numMinors)
        return ← casesBool args.back! fun i fields => boolOf (minors[i]!.beta fields) unfolded
  if let some ty ← propFields? p then
    return ← forallTelescope ty fun fields _ => do
      let mut rest := toExpr true
      for i in (List.range fields.size).reverse do
        let field ← eraseProofs (fields.extract 0 i) (← inferType fields[i]!)
        let holds ← boolOf field unfolded
        rest ← mkAppM ``cond #[holds, rest, toExpr false]
      return rest
  if let some v ← unfoldOnce? p unfolded then
    let unfolded := match p.getAppFn.constName? with
      | some c => unfolded.insert c
      | none => unfolded
    return ← boolOf v unfolded
  throwError "`{← ppExpr p}` is not decidable"

partial def ctorCounterexample (p : Expr) : MetaM (Option Expr) := do
  let .forallE n ty body bi := p.consumeMData | return none
  if ← isProp ty then
    if !body.hasLooseBVars && ty.eq?.isSome then
      return some (mkAnd ty (mkApp (mkConst ``Not) body))
    return none
  withLocalDecl n bi ty fun x => do
    let some counterexample ← ctorCounterexample (body.instantiate1 x) | return none
    return some (← mkAppM ``Exists #[← mkLambdaFVars #[x] counterexample])

/-- `∃ xs, e = c … xs ∧ Q xs` or `∃ x, x ∈ l ∧ Q x` as a `Bool`, or `none` for another form. -/
partial def existsOf (p : Expr) (unfolded : NameSet := {}) : MetaM (Option Expr) :=
  go p #[]
where
  go (p : Expr) (xs : Array Expr) : MetaM (Option Expr) := do
    let p := p.consumeMData
    if p.isAppOfArity ``Exists 2 then
      let .lam n ty body bi := p.appArg!.consumeMData | return none
      return ← withLocalDecl n bi ty fun x => go (body.instantiate1 x) (xs.push x)
    let cs := conjuncts p
    let mentions (e : Expr) := xs.any fun x => e.containsFVar x.fvarId!
    if xs.size == 1 then
      for c in cs, i in [0:cs.size] do
        if let some l ← memOf xs[0]! c then
          let rest := (cs.extract 0 i) ++ (cs.extract (i + 1) cs.size)
          return some (← mkAppM ``List.any #[l, ← mkLambdaFVars xs (← boolOf (mkAnds rest) unfolded)])
    for c in cs, i in [0:cs.size] do
      let some (_, a, b) := c.eq? | continue
      for (e, built) in [(a, b), (b, a)] do
        if mentions e then continue
        let .const ctor _ := built.getAppFn | continue
        let some (.ctorInfo ci) := (← getEnv).find? ctor | continue
        let args := built.getAppArgs
        if args.size != ci.numParams + ci.numFields || (args.extract 0 ci.numParams).any mentions then
          continue
        let fieldArgs := args.extract ci.numParams args.size
        let mut binds : Array (Option Expr) := #[]
        let mut usable := true
        for arg in fieldArgs do
          if arg.isFVar && xs.contains arg && !binds.contains (some arg) then binds := binds.push (some arg)
          else if mentions arg then usable := false
          else binds := binds.push none
        if !usable || (binds.filterMap id).size != xs.size then continue
        let rest := (cs.extract 0 i) ++ (cs.extract (i + 1) cs.size)
        return some (← ctorCase e ctor fun fields => do
          let mut from_ := #[]
          let mut to := #[]
          let mut extra := #[]
          for f in fields, arg in fieldArgs, bnd in binds do
            match bnd with
            | some x => from_ := from_.push x; to := to.push f
            | none => extra := extra.push (← mkEq f arg)
          boolOf ((mkAnds (extra ++ rest)).replaceFVars from_ to) unfolded)
    return none

/-- The list `l` for a membership guard `x ∈ l`, provided `l` does not depend on `x`. -/
partial def memOf (x h : Expr) : MetaM (Option Expr) := do
  let h := h.consumeMData
  unless x.isFVar && h.isAppOfArity ``Membership.mem 5 && h.appArg! == x do return none
  let l := h.appFn!.appArg!
  if l.containsFVar x.fvarId! then return none
  unless (← whnfR (← inferType l)).isAppOfArity ``List 1 do return none
  -- Only the standard membership on lists can be implemented by traversal of the elements.
  if ← isDefEq h (← mkAppM ``List.Mem #[x, l]) then return some l
  return none

end

/-- `decide p`, computed as `boolOf` does, or an error naming a part of `p` that is not
decidable. -/
def decideOf (p : Expr) : MetaM Expr := boolOf p

/-- The pair `(verdict hyps concl, thunk of the shown binders)` for fixed binder values, from the
types of the hypotheses and the conclusion. -/
def resultOf (binders : Array Expr) (hyps : Array Expr) (concl : Expr) : MetaM Expr := do
  let mut hypsB := toExpr true
  for h in hyps do
    hypsB := mkApp2 (mkConst ``and) hypsB (← decideOf h)
  let conclB := .lam `_ (mkConst ``Unit) (← decideOf concl) .default
  let v := mkApp2 (mkConst ``Leanassay.verdict) hypsB conclB
  let mut shown ← mkListLit (mkConst ``String) []
  let names ← binders.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes.toString
  let unique := names.toList.eraseDups.length == names.size
  for x in binders.reverse, i in (List.range binders.size).reverse do
    let name := if unique then names[i]! else s!"#{i + 1}"
    let s ← try mkAppM ``Leanassay.showBinder #[toExpr name, x]
      catch _ => pure (toExpr s!"{name} := <no Repr>")
    shown ← mkAppM ``List.cons #[s, shown]
  let strs := mkApp (mkConst ``List [0]) (mkConst ``String)
  let thunk := mkApp2 (mkConst ``Thunk.mk [0]) strs (.lam `_ (mkConst ``Unit) shown .default)
  mkAppM ``Prod.mk #[v, thunk]

unsafe def evalSummaryImpl (e : Expr) : MetaM (Unit → IO Summary) := do
  let ty ← mkArrow (mkConst ``Unit) (mkApp (mkConst ``IO) (mkConst ``Leanassay.Summary))
  evalExpr (Unit → IO Summary) ty (.lam `_ (mkConst ``Unit) e .default)

/-- Evaluates a closed expression of type `IO Summary`, delayed so that nothing in it is computed
before the result is applied. -/
@[implemented_by evalSummaryImpl]
opaque evalSummary (e : Expr) : MetaM (Unit → IO Summary)

/-- Evaluates and runs a closed expression of type `IO Summary` under `isolated`. -/
def runSummary (deadline : Nat) (e : Expr) : MetaM Summary := do
  isolated deadline (← evalSummary (← instantiateMVars e))

/-- A statement over one type: its universe parameters set to 0, its binders of type `Type` set to
`Int`, and its instance binders given the instances found for `Int`. -/
partial def specialize (stmt : Expr) : MetaM Expr := do
  let ps := (collectLevelParams {} stmt).params.toList
  go (stmt.instantiateLevelParams ps (ps.map fun _ => Level.zero))
where
  go (e : Expr) : MetaM Expr := do
    let .forallE n d b bi := e | return e
    let d ← instantiateMVars d
    let d' ← whnfR d
    if d' == mkSort Level.one then
      return ← go (b.instantiate1 (mkConst ``Int))
    if bi.isInstImplicit then
      match ← trySynthInstance d with
      | .some inst => return ← go (b.instantiate1 inst)
      | _ => throwError "cannot synthesize `{← ppExpr d}` after specializing type variables to `Int`"
    withLocalDecl n bi d fun x => do mkForallFVars #[x] (← go (b.instantiate1 x))

private def containerInstances : Array (Name × Name × Name) := #[
  (``List, ``Plausible.List.sampleableExt, ``Plausible.List.Arbitrary),
  (``Array, ``Plausible.Array.sampleableExt, ``Plausible.Array.Arbitrary),
  (``Option, ``Plausible.Option.sampleableExt, ``Plausible.Option.Arbitrary),
  (``Prod, ``Plausible.Prod.sampleableExt, ``Plausible.Prod.Arbitrary),
  (``Sum, ``Plausible.Sum.SampleableExt, ``Plausible.Sum.Arbitrary),
  (``Sigma, ``Plausible.instSampleableExtSigma, ``Plausible.Sigma.Arbitrary),
  (``ULift, ``Plausible.ULift.sampleableExt, ``Plausible.ULift.Arbitrary),
  (``NoShrink, ``Plausible.NoShrink.sampleableExt, ``Plausible.NoShrink.arbitrary)
]

private partial def resolveSampler (ty : Expr) : MetaM (Option Expr) := do
  let sampleable ← trySynthInstance (mkApp (mkConst ``SampleableExt [← getLevel ty, .zero]) ty)
  if let .some inst := sampleable then
    let head := inst.getAppFn.constName
    unless head == ``SampleableExt.selfContained ||
        containerInstances.any (fun (_, s, _) => s == head) do
      return some (← mkAppOptM ``Leanassay.sample #[ty, inst])
  let arbitrary ← trySynthInstance (← mkAppM ``Arbitrary #[ty])
  if let .some inst := arbitrary then
    unless containerInstances.any (fun (_, _, a) => a == inst.getAppFn.constName) do
      return some (← mkAppOptM ``Arbitrary.arbitrary #[ty, inst])
  if let some sampler ← structural then return some sampler
  if let .some inst := sampleable then
    return some (← mkAppOptM ``Leanassay.sample #[ty, inst])
  if let .some inst := arbitrary then
    return some (← mkAppOptM ``Arbitrary.arbitrary #[ty, inst])
  return none
where
  structural : MetaM (Option Expr) := do
    let container ← if ty.isAppOfArity ``NoShrink 1 then pure ty else whnfR ty
    let head := container.getAppFn.constName
    let some (_, _, arbitrary) := containerInstances.find? (fun (name, _, _) => name == head)
      | return none
    let mut types := container.getAppArgs
    if head == ``Sigma then
      if types.size != 2 then return none
      let some body ← withLocalDeclD `_ types[0]! fun x => do
        let app ← Meta.transform (mkApp types[1]! x) (pre := fun e => return .continue (← whnfR e))
        if app.containsFVar x.fvarId! then return none
        return some app
        | return none
      types := #[types[0]!, body]
    -- Supply the element generators explicitly to preserve Plausible's order of random draws.
    let mut args := types
    for elem in types do
      let some gen ← resolveSampler elem | return none
      args := args.push (← mkAppM ``Arbitrary.mk #[gen])
    let inst := mkAppN (← mkConstWithFreshMVarLevels arbitrary) args
    -- The target type fixes the container instance's universes, including ULift's lift level.
    unless ← isDefEq (← inferType inst) (← mkAppM ``Arbitrary #[ty]) do return none
    return some (← mkAppOptM ``Arbitrary.arbitrary #[ty, ← instantiateMVars inst])

/-- Builds and runs the check of a closed proposition `∀ xs, H₁ → … → Hₘ → C`, stopping when the
monotonic clock passes `deadline` (milliseconds). With `onlyAll`, a proposition whose inputs are too
many to try them all is not run and is untestable. -/
def runStatement (stmt : Expr) (count deadline : Nat) (onlyAll := false) : MetaM Outcome := do
  let opts ← getOptions
  try
    forallTelescope (← specialize stmt) fun xs body => do
      let mut binders := #[]
      let mut hyps := #[]
      let mut hypTypes := #[]
      for x in xs do
        let ty ← inferType x
        if ← isProp ty then
          hyps := hyps.push x
          hypTypes := hypTypes.push (← eraseProofs hyps.pop ty)
        else
          if ty.hasAnyFVar (fun f => hyps.any (·.fvarId! == f)) then
            throwError "the type of a binder uses a proof of a hypothesis"
          binders := binders.push x
      let res ← resultOf binders hypTypes (← eraseProofs hyps body)
      let pairTy ← inferType res
      let mut enums : Array (Array Expr) := #[]
      let mut total := 1
      for x in binders do
        match ← enumValues? (← inferType x) with
        | some vs => enums := enums.push vs; total := total * vs.size
        | none => break
      if enums.size == binders.size && total ≤ assay.enumLimit.get opts then
        let thunkTy ← mkArrow (mkConst ``Unit) pairTy
        let mut acc ← mkListLit thunkTy [.lam `_ (mkConst ``Unit) res .default]
        for x in binders.reverse, vs in enums.reverse do
          let lst ← mkListLit (← inferType x) vs.toList
          acc ← mkAppM ``List.flatMap #[← mkLambdaFVars #[x] acc, lst]
        return .ran (← runSummary deadline
          (mkApp2 (mkConst ``Leanassay.runAll) acc (toExpr deadline)))
      if onlyAll then throwError "the inputs are too many to try them all"
      let gen ← mkAppOptM ``Pure.pure #[mkConst ``Plausible.Gen [0], none, none, res]
      let mut acc := gen
      for x in binders.reverse do
        let ty ← inferType x
        let some s ← resolveSampler ty
          | throwError "no `Arbitrary` or `SampleableExt` sampler for `{← ppExpr ty}`"
        acc ← mkAppM ``Bind.bind #[s, ← mkLambdaFVars #[x] acc]
      let run := mkApp5 (mkConst ``Leanassay.runRandom) acc
        (toExpr count) (toExpr (assay.maxSize.get opts)) (toExpr (assay.seed.get opts)) (toExpr deadline)
      return .ran (← runSummary deadline run)
  catch e =>
    if e.isInterrupt then throw e
    return .untestable (← e.toMessageData.toString)

end Leanassay
