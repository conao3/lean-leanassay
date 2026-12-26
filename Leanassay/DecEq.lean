import Lean

/-!
Decidable equality for nested inductive types, which Lean's deriving handler refuses.

The recursor of a nested inductive type has one motive for each type of the `mutual` block and one
for each container the block is nested in: for `node (children : List Node)` the motives are over
`Node` and `List Node`. One function per motive, all in one `mutual` block and structurally
recursive, decides equality without unfolding the instances of the containers.
-/

open Lean Meta Elab

namespace Leanassay

/-- A type as syntax, with the given names for its free variables. Fails on an expression that is
not built from constants, applications, functions and literals. -/
partial def typeSyntax (names : FVarId → Option Name) (e : Expr) : MetaM Term := do
  match e.consumeMData with
  | .fvar id =>
    let some n := names id | throwError "unexpected variable in `{e}`"
    return mkIdent n
  | .const n _ => `(@$(mkCIdent n))
  | .app f a => `(($(← typeSyntax names f) $(← typeSyntax names a)))
  | .lit (.natVal n) => `(nat_lit $(quote n))
  | .lit (.strVal s) => return quote s
  | .lam _ t b _ => binder t b fun x t b => `((fun ($x : $t) => $b))
  | .forallE _ t b _ => binder t b fun x t b => `((($x : $t) → $b))
  | e => throwError "unsupported type `{e}`"
where
  binder (t b : Expr) (mk : Ident → Term → Term → MetaM Term) : MetaM Term := do
    let n ← mkFreshUserName `x
    withLocalDeclD n t fun x => do
      let names' (id : FVarId) := if id == x.fvarId! then some n else names id
      mk (mkIdent n) (← typeSyntax names t) (← typeSyntax names' (b.instantiate1 x))

/-- `isTrue` when every pair of constructor fields is equal and `isFalse` at the first one that is
not. A field with a function decides its equality by calling it, a proof is equal to every other. -/
private def sameCtorRhs : List (Ident × Ident × Option Ident × Bool) → TermElabM Term
  | [] => ``(isTrue rfl)
  | (a, b, fn?, isProof) :: rest => withFreshMacroScope do
    let rest ← sameCtorRhs rest
    if isProof then return ← `(have h : @$a = @$b := rfl; by subst h; exact $rest:term)
    let rhs ← `(if h : @$a = @$b then by subst h; exact $rest:term
      else isFalse (by intro n; injection n; apply h _; assumption))
    match fn? with
    | some fn => `(let inst := $fn @$a @$b; $rhs)
    | none => return rhs

open TSyntax.Compat in
/-- The commands that define decidable equality for a nested inductive type and make it an instance.
Returns `none` for a type that is not nested, has indices, or holds itself in a function. -/
def nestedDecidableEq (ty : Name) : TermElabM (Option (Array Syntax)) := do
  let info ← getConstInfoInduct ty
  if !info.isNested || info.numIndices != 0 then return none
  let block := info.all.toArray
  let argNames ← Deriving.mkInductArgNames info
  let binders := (← Deriving.mkImplicitBinders argNames)
    ++ (← Deriving.mkInstImplicitBinders ``DecidableEq info argNames)
  let fnOf (i : Nat) : Name :=
    let base (t : Name) := privateToUserName t ++ `assayDecEq
    if h : i < block.size then base block[i] else (base block[0]!).appendIndexAfter (i - block.size + 1)
  let some self := block.idxOf? ty | return none
  let instCmd ← `(instance $binders:bracketedBinder* :
    DecidableEq $(← Deriving.mkInductiveApp info argNames) := fun a b => $(mkIdent (fnOf self)) a b)
  if (← getEnv).contains ((← getCurrNamespace) ++ fnOf self) then return some #[instCmd]
  let recInfo ← getConstInfoRec (mkRecName block[0]!)
  forallBoundedTelescope info.type info.numParams fun params _ => do
    let names (id : FVarId) := (params.findIdx? (·.fvarId! == id)).bind (argNames[·]?)
    -- The type levels of the recursor come after its elimination level.
    let us := info.levelParams.map mkLevelParam
    let recLevels := if recInfo.levelParams.length == us.length then us else .one :: us
    let recType ← instantiateForall
      (recInfo.type.instantiateLevelParams recInfo.levelParams recLevels) params
    forallBoundedTelescope recType recInfo.numMotives fun motives _ => do
      let targets ← motives.mapM fun m => do
        forallTelescope (← inferType m) fun xs _ => do
          if xs.size != 1 then throwError "a nested occurrence has indices"
          inferType xs[0]!
      let mut defs : Array Command := #[]
      for target in targets, i in [0:targets.size] do
        let .const ind levels := target.getAppFn | return none
        let ti ← getConstInfoInduct ind
        let x := mkIdent (← mkFreshUserName `x)
        let y := mkIdent (← mkFreshUserName `y)
        let sameCtor ← mkFreshUserName (ind ++ `match_on_same_ctor)
        mkCasesOnSameCtor sameCtor ind
        let mut alts : Array Term := #[]
        for c in ti.ctors do
          let ci ← getConstInfoCtor c
          let ctorType ← instantiateForall
            (ci.type.instantiateLevelParams ci.levelParams levels) target.getAppArgs
          let some fields ← forallBoundedTelescope ctorType ci.numFields fun xs _ => do
            let mut fields := #[]
            for f in xs do
              let fieldType ← inferType f
              let isProof ← isProp fieldType
              let mut fn? := none
              if !isProof && fieldType.getUsedConstants.any fun c => block.contains c then
                let some j ← targets.findIdxM? (isDefEq fieldType ·) | return none
                fn? := some (mkIdent (fnOf j))
              fields := fields.push
                (mkIdent (← mkFreshUserName `a), mkIdent (← mkFreshUserName `b), fn?, isProof)
            return some fields
            | return none
          let rhs ← sameCtorRhs fields.toList
          let as : Array Term := fields.map (·.1)
          let bs : Array Term := fields.map (·.2.1)
          let as ← if as.isEmpty then pure #[← `(())] else pure as
          alts := alts.push (← `(@fun $as* $bs* => $rhs))
        let idx := mkCIdent (mkCtorIdxName ind)
        let body ← if ti.numCtors == 1 then `($(mkCIdent sameCtor) $x $y rfl $alts*)
          else `(match decEq ($idx $x) ($idx $y) with
            | .isTrue h => $(mkCIdent sameCtor) $x $y h $alts*
            | .isFalse h => isFalse fun h' => h (congrArg $idx h'))
        let targetStx ← typeSyntax names target
        defs := defs.push (← `(def $(mkIdent (fnOf i)):ident $binders:bracketedBinder*
          ($x : $targetStx) ($y : $targetStx) : Decidable ($x = $y) := $body
          termination_by structural $x))
      return some #[← `(mutual $defs:command* end), instCmd]

end Leanassay
