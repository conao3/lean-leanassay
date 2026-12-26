import Lean
import Leanassay.Mutant

/-!
The `#assay` command.

`#assay f g …` breaks each of the functions in every way `Leanassay.Mutant` knows, and runs every
theorem that mentions them against each broken version. A broken version that changes the
function's output but satisfies every theorem is a hole in the theorems.
-/

open Lean Meta Elab Command

namespace Leanassay

register_option assay.failOnHole : Bool := {
  defValue := false
  descr := "report holes as errors, so that a build that runs `#assay` fails"
}

register_option assay.timeout : Nat := {
  defValue := 30000
  descr := "milliseconds a mutant may spend running the theorems before it is reported as timed out"
}

register_option assay.warnOnUntested : Bool := {
  defValue := false
  descr := "warn about the broken versions that are reported as untested"
}

register_option assay.verbose : Bool := {
  defValue := false
  descr := "also show the equivalent and stillborn mutants, with the first error of each stillborn one"
}

/-- How one clause ran against a mutant. -/
inductive Cell where
  | killed (counterexample : List String)
  | held
  | untested
  | skipped
  deriving Inhabited, Repr, BEq

def Cell.symbol : Cell → String
  | .killed _ => "✗"
  | .held => "·"
  | .untested => "?"
  | .skipped => "-"

/-- What a mutant came to. -/
inductive MutantVerdict where
  /-- It does not elaborate. -/
  | stillborn
  | equivalent
  | killed
  | hole (theorem_ : String) (differs : List String)
  | inconclusive
  | timeout
  /-- A copied definition still refers to an original one, so the theorems would run against a mix
  of the two. -/
  | unwired
  /-- `#assay` itself failed on it. -/
  | error
  deriving Inhabited, Repr, BEq

/-- Another name of `MutantVerdict`. -/
abbrev Verdict' := MutantVerdict

namespace Verdict'
export MutantVerdict (stillborn equivalent killed hole inconclusive timeout unwired error)
end Verdict'

structure MutantResult where
  mutant : Mutant
  verdict : MutantVerdict
  /-- One cell per clause, or none when the mutant did not get as far as running the clauses. -/
  cells : Array Cell
  /-- Why the mutant is `stillborn`, `unwired` or `error`. -/
  reason : String := ""
  /-- Where the mutant changes the source, when that is in the file being elaborated. -/
  ref? : Option Syntax := none
  deriving Inhabited

/-- Formats declaration names as backtick-quoted, comma-separated text. -/
def formatNames (ns : Array Name) : String :=
  ", ".intercalate (ns.toList.map fun n => s!"`{n}`")

/-- Last `k` components of `n` (at least 1 when `n` is not anonymous). -/
def lastComponents (n : Name) (k : Nat) : Name :=
  let cs := n.components
  let keep := cs.drop (cs.length - max k 1)
  keep.foldl (fun acc c => acc ++ c) Name.anonymous

/-- Shortest suffix of `f` that distinguishes it from every other function in `fns` (just its
final component when there is no collision). -/
def fnLabel (fns : Array Name) (f : Name) : String := Id.run do
  let uf := privateToUserName f
  if uf.isAnonymous then return f.toString
  let others := fns.filter fun g => g != f
  let uOthers := others.map privateToUserName
  let total := uf.components.length
  for k in [1:total + 1] do
    let cand := lastComponents uf k
    if !uOthers.any (fun ug => lastComponents ug k == cand) then
      return cand.toString
  let rawTotal := f.components.length
  for k in [1:rawTotal + 1] do
    let cand := lastComponents f k
    if !others.any (fun g => lastComponents g k == cand) then
      return cand.toString
  return uf.toString

/-- Whether a run tried enough inputs that satisfied the hypotheses. -/
def enoughTested (s : Summary) (minSatisfied : Nat) : Bool :=
  s.held > 0 && (s.exhaustive || s.held ≥ minSatisfied)

/-- The constants that a definition uses, with the calls between the functions of a recursive
`mutual` block as written: compiling structural recursion replaces them with a recursor. -/
def usedConstantsOf (env : Environment) (d : DefinitionVal) : Array Name :=
  let source? :=
    ((Structural.eqnInfoExt.find? env d.name).map (·.value)) <|>
    ((WF.eqnInfoExt.find? env d.name).map (·.value)) <|>
    ((PartialFixpoint.eqnInfoExt.find? env d.name).map (·.value))
  let compiled := d.value.getUsedConstants
  match source? with
  | some source => source.getUsedConstants.foldl (fun acc c => if acc.contains c then acc else acc.push c) compiled
  | none => compiled

/-- Transitive reverse-dependency closure from `seeds` over `(decl, usedConstants)` pairs,
excluding internal detail names unless explicitly included in `seeds`. -/
def reachableDependents (defs : Array (Name × Array Name)) (seeds : Array Name) : Array Name := Id.run do
  let mut revEdges : Std.HashMap Name (Array Name) := {}
  for (n, used) in defs do
    for u in used do
      revEdges := revEdges.insert u ((revEdges.getD u #[]).push n)
  let mut seen : NameSet := {}
  let mut queue : Array Name := #[]
  for f in seeds do
    if !seen.contains f then
      seen := seen.insert f
      queue := queue.push f
  let mut head := 0
  while h : head < queue.size do
    let cur := queue[head]
    head := head + 1
    for dep in revEdges.getD cur #[] do
      if !seen.contains dep then
        seen := seen.insert dep
        queue := queue.push dep
  let seedSet : NameSet := seeds.foldl (fun s f => s.insert f) {}
  return queue.filter fun n => seedSet.contains n || !n.isInternalDetail

/-- The definitions in `mods` that use any function in `fns`, directly or through each other,
including `fns`, computed in a single pass over the environment. -/
def dependentsOfMany (mods : Array Name) (fns : Array Name) : CoreM (Array Name) := do
  let env ← getEnv
  let modSet : NameSet := mods.foldl (fun s m => s.insert m) {}
  let defs := env.constants.fold (init := #[]) fun acc n info =>
    match info with
    | .defnInfo d =>
      if modSet.contains (moduleOf env n) then acc.push (n, usedConstantsOf env d) else acc
    | _ => acc
  return reachableDependents defs fns

/-- The definitions in `mods` that use `f`, directly or through each other, including `f`. -/
def dependentsOf (mods : Array Name) (f : Name) : CoreM (Array Name) :=
  dependentsOfMany mods #[f]

/-- The declaration a constant that Lean generated belongs to: `f` for `f.match_1`, `f._unary` and
`f.eq_1`, keeping the private prefix of a private declaration. -/
def ownerOf (n : Name) : Name :=
  let (pre, u) := match privatePrefix? n with
    | some p => (p, privateToUserName n)
    | none => (Name.anonymous, n)
  pre ++ strip u
where
  strip (m : Name) : Name :=
    match m with
    | .str p _ => if m.isInternalDetail && !p.isAnonymous then strip p else m
    | _ => m

/-- The definitions that the statements reach, through the values of definitions in modules whose
root is one of `roots`, and that reach `f`: `f` first, then each after the definitions it uses, so
that elaborating their copies in this order makes each copy call the mutant. -/
def chainTo (roots : Array Name) (stmts : Array Expr) (f : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let isDef (n : Name) := env.find? n matches some (.defnInfo _)
  let mut edges : Std.HashMap Name NameSet := {}
  let mut seen : NameSet := {}
  let mut stack : Array Name := stmts.foldl (fun acc s => acc ++ s.getUsedConstants) #[f]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some (.defnInfo d) := env.find? c | continue
    if !roots.contains (moduleOf env c).getRoot then continue
    let o := ownerOf c
    for u in usedConstantsOf env d do
      let ou := ownerOf u
      if ou != o && isDef ou then edges := edges.insert o ((edges.getD o {}).insert ou)
      if !seen.contains u then stack := stack.push u
  let mut reaching : NameSet := ({} : NameSet).insert f
  let mut changed := true
  while changed do
    changed := false
    for (o, us) in edges do
      if !reaching.contains o && us.any reaching.contains then
        reaching := reaching.insert o
        changed := true
  let mut order : Array Name := #[]
  let mut visited : NameSet := {}
  for start in #[f] ++ (reaching.toArray.qsort Name.lt) do
    if visited.contains start || !isDef start then continue
    let mut work : Array (Name × Bool) := #[(start, false)]
    while !work.isEmpty do
      let (n, done) := work.back!
      work := work.pop
      if done then
        order := order.push n
        continue
      if visited.contains n then continue
      visited := visited.insert n
      work := work.push (n, true)
      for u in (edges.getD n {}).toArray.qsort Name.lt do
        if reaching.contains u && !visited.contains u && u != f then work := work.push (u, false)
  return #[f] ++ order.filter (· != f)

/-- Renames identifiers in a command text by reparsing it. -/
def renameText (renamed : Array Name) (text : String) (ns : Name := .anonymous) :
    CommandElabM String := do
  let env ← getEnv
  let existsOtherConst (c : Name) : Bool :=
    (env.contains c && !renamed.contains c) ||
      (!ns.isAnonymous && env.contains (ns ++ c) && !renamed.contains (ns ++ c))
  let src ← parseSource "<assay>" text
  let mut edits := #[]
  for cmd in src.commands do
    edits := edits ++ renameEdits renamed mutantSuffix cmd existsOtherConst
  return applyEdits text 0 text.rawEndPos edits

/-- Substitutes the mutant names in a statement. -/
def substitute (env : Environment) (renamed : Array Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => if renamed.contains n then some (.const (mutantName env n) us) else none
    | _ => none

/-- The applications of the renamed functions in an expression that do not depend on a bound
variable. -/
partial def appsOf (renamed : Array Name) (acc : Array Expr) (e : Expr) : Array Expr :=
  let acc :=
    match e.getAppFn with
    | .const n _ =>
      if renamed.contains n && !e.hasLooseBVars && !acc.contains e then acc.push e else acc
    | _ => acc
  match e with
  | .app f a => appsOf renamed (appsOf renamed acc f) a
  | .lam _ t b _ | .forallE _ t b _ => appsOf renamed (appsOf renamed acc t) b
  | .letE _ t v b _ => appsOf renamed (appsOf renamed (appsOf renamed acc t) v) b
  | .mdata _ b | .proj _ _ b => appsOf renamed acc b
  | _ => acc

/-- For a clause `∀ xs, H xs → C xs`, the statement `∀ xs, H xs → g' a = g a ∧ …` over every
application `g a` of a renamed function in the hypotheses and the conclusion whose output type has
decidable equality. A counterexample is an input that satisfies the theorem's hypotheses on which the
mutant changes the output. -/
def differsUnder (renamed : Array Name) (stmt : Expr) : MetaM (Option Expr) := do
  forallTelescope stmt fun xs body => do
    let apps := ((← xs.mapM inferType).push body).foldl (appsOf renamed) #[]
    let mut eqs := #[]
    for a in apps do
      let eq ← mkEq (substitute (← getEnv) renamed a) a
      if (← observing? (mkDecide eq)).isSome then
        eqs := eqs.push eq
    if eqs.isEmpty then return none
    return some (← mkForallFVars xs (mkAndN eqs.toList))

/-- `∀ xs, f' xs = f xs`. -/
def sameOutput (f : Name) : MetaM Expr := do
  let info ← getConstInfo f
  forallTelescope info.type fun xs _ => do
    let us := info.levelParams.map mkLevelParam
    let lhs := mkAppN (.const (mutantName (← getEnv) f) us) xs
    let rhs := mkAppN (.const f us) xs
    mkForallFVars xs (← mkEq lhs rhs)

/-- The first of the elaborated copies of `renamed` whose type is not the original's, as an error. The
copy of a function that no longer uses one of its `variable`s takes fewer arguments, and then the
statements don't apply to it. -/
def typeMismatch? (renamed : Array Name) : MetaM (Option String) := do
  let env ← getEnv
  for g in renamed do
    let some copy := env.find? (mutantName env g) | continue
    let info ← getConstInfo g
    let expected := substitute env renamed info.type
    let us := info.levelParams.map mkLevelParam
    let same ← if copy.levelParams.length != us.length then pure false else
      withNewMCtxDepth <| isDefEq (copy.type.instantiateLevelParams copy.levelParams us) expected
    unless same do
      return some s!"the copy of `{privateToUserName g}` has the type `{← ppExpr copy.type}`, not `{← ppExpr expected}`"
  return none

/-- Elaborates a mutant and the functions that depend on it, given with their source files and
commands, each command once (a `mutual` block declares several of them). Returns the first error, or
`none` if everything typechecks. -/
def elabMutant (m : Mutant) (renamed : Array Name) (sources : Array (SourceFile × Syntax)) :
    CommandElabM (Option String) := do
  let env ← getEnv
  let (src, cmd) := sources[0]!
  let edits? ← match m.change with
  | .replace value => do
    let info ← getConstInfo m.fn
    try
      liftCoreM <| addAndCompile <| .defnDecl {
        name := mutantName env m.fn, levelParams := info.levelParams, type := info.type,
        value, hints := .opaque, safety := .safe }
    catch e =>
      if e.isInterrupt then throw e
      return some (← e.toMessageData.toString)
    -- The replacement is a closed definition. Keep the other members together so they
    -- can recurse into one another and resolve calls to the installed replacement.
    if cmd.isOfKind ``Parser.Command.mutual && cmd[1].getNumArgs > 1 then
      let decl ← declarationOf src cmd m.fn
      let some edit := replaceNode decl ""
        | throwError "no source position for {m.fn}"
      if decl == cmd then throwError "cannot locate {m.fn} in its mutual block"
      pure (some #[edit])
    else
      pure none
  | .edits es => pure (some es)
  if let some es := edits? then
    let some s := cmd.getPos? | throwError "no source position for {m.fn}"
    let some e := cmd.getTailPos? | throwError "no source position for {m.fn}"
    let ns := declNamespace cmd m.fn
    let text ← renameText renamed (applyEdits src.text s e es) ns
    if let some err ← elabText (wrap src cmd ns text) then return some err
  let mut done : Array (Name × Option String.Pos.Raw) := #[(moduleOf env m.fn, cmd.getPos?)]
  for g in renamed, (gsrc, gcmd) in sources do
    let key := (moduleOf env g, gcmd.getPos?)
    if g == m.fn || done.contains key then continue
    done := done.push key
    let ns := declNamespace gcmd g
    let text ← renameText renamed (textOf gsrc gcmd) ns
    if let some err ← elabText (wrap gsrc gcmd ns text) then return some err
  liftTermElabM <| typeMismatch? renamed

/-- The references to an original definition that are left in the copies of `renamed`, each as the
copied definition and the original it still uses. A copy is searched together with the definitions
Lean generated for it. The function replaced whole (`replaced`) is not searched, because its value
is not a copy, and neither are theorems, because proofs don't run. -/
def unwiredUses (env : Environment) (renamed : Array Name) (replaced : Option Name) :
    Array (Name × Name) := Id.run do
  let isOriginal (c : Name) : Bool :=
    renamed.contains c && (env.find? c matches some (.defnInfo _) | some (.opaqueInfo _))
  let mut out := #[]
  for g in renamed do
    if replaced == some g then continue
    let copy := mutantName env g
    let mut seen : NameSet := {}
    let mut pending := #[copy]
    while !pending.isEmpty do
      let c := pending.back!
      pending := pending.pop
      if seen.contains c then continue
      seen := seen.insert c
      let value ← match env.find? c with
        | some (.defnInfo d) => d.value
        | some (.opaqueInfo o) => o.value
        | _ => continue
      -- The calls of a `partial` definition are only in the version that the compiler uses.
      pending := pending.push (Compiler.mkUnsafeRecName c)
      for u in value.getUsedConstants do
        if isOriginal u then
          if !out.contains (g, u) then out := out.push (g, u)
        else if copy.isPrefixOf u then pending := pending.push u
  return out

/-- Where a mutant changes the source: its first edit, or the function's name for a whole
replacement. `none` when the function is not in the file being elaborated. -/
def mutantRef? (m : Mutant) : CommandElabM (Option Syntax) := do
  if ((← getEnv).getModuleIdxFor? m.fn).isSome then return none
  let range? ← match m.change with
    | .edits es => pure <| es[0]?.map fun e => (e.start, e.stop)
    | .replace _ => do
      let map ← getFileMap
      pure <| (← findDeclarationRanges? m.fn).map fun r =>
        (map.ofPosition r.selectionRange.pos, map.ofPosition r.selectionRange.endPos)
  return range?.map fun (start, stop) => .ofRange ⟨start, stop⟩

/-- Pads a string with spaces to a width. -/
def pad (s : String) (w : Nat) : String :=
  s ++ "".pushn ' ' (w - s.length)

/-- Runs a clause until the monotonic clock passes `deadline` (milliseconds). With `onlyAll`, a
clause whose inputs are too many to try them all is untestable. -/
def runClause (stmt : Expr) (count deadline : Nat) (onlyAll := false) : CommandElabM Outcome :=
  liftTermElabM <| runStatement stmt count deadline onlyAll

/-- The number of random inputs for a clause: enough that `minSatisfied` inputs are expected to
satisfy its hypotheses four times over, judging by how many satisfied them on the original functions. -/
def countFor (samples maxSamples minSatisfied : Nat) (s : Summary) : Nat :=
  let tried := s.held + s.discarded
  if s.exhaustive || s.timedOut || s.counterexample.isSome || tried == 0 || s.held ≥ 4 * minSatisfied then samples
  else max samples (min maxSamples (4 * minSatisfied * (tried + s.generationFailures) / max s.held 1))

/-- Classifies how one clause ran on a mutant, given its baseline outcome and `minSatisfied`. -/
def cellOfOutcome (baseline mutantOutcome : Outcome) (minSatisfied : Nat) : Cell × Bool :=
  match mutantOutcome with
  | .ran s =>
    let cell := match s.counterexample with
      | some cex => .killed cex
      | none =>
        let complete := match baseline with
          | .ran original => !original.timedOut && original.held + original.discarded > 0
          | .untestable _ => false
        if complete && !s.timedOut && enoughTested s minSatisfied then .held else .untested
    (cell, s.timedOut)
  | .untestable _ => (.untested, false)

/-- Determines a mutant's verdict from its clause cells and timeout flag before output comparison,
returning `none` when every dependent clause held and `differsUnder` comparison is needed. -/
def verdictFromCells (cells : Array Cell) (timedOut : Bool) : Option MutantVerdict :=
  if cells.any (fun c => c matches .killed _) then some .killed
  else if timedOut then some .timeout
  else
    let allHeld := cells.all fun c => c matches .held | .skipped
    if !allHeld || !cells.any (fun c => c matches .held) then some .inconclusive
    else none

/-- Determines a mutant's final verdict after running `differsUnder` output comparisons. -/
def verdictAfterCompare (differs : Option (String × List String)) (timedOut compared : Bool) :
    MutantVerdict :=
  match differs with
  | some (t, d) => .hole t d
  | none => if timedOut then .timeout else if compared then .equivalent else .inconclusive

/-- Formats the baseline report note for one clause run on the original functions. -/
def formatBaselineNote (o : Outcome) : String := Id.run do
  match o with
  | .untestable r => s!"not executable: {r}"
  | .ran s =>
    match s.counterexample with
    | some cex => s!"FAILS on the original: {", ".intercalate cex}"
    | none =>
      if s.timedOut then return "timed out"
      let satisfied := s.held
      let tried := s.held + s.discarded
      let how := if s.exhaustive then "all" else "random"
      let failures := if s.generationFailures == 0 then ""
        else s!"; generation failed on {s.generationFailures} attempts"
      if tried == 0 && s.generationFailures > 0 then
        s!"no inputs generated{failures}"
      else if satisfied == 0 then
        s!"no input satisfies the hypotheses ({tried} {how} inputs){failures}"
      else
        s!"{satisfied}/{tried} {how} inputs satisfy the hypotheses{failures}"

/-- Any warning produced by running clause `label` on the original functions. -/
def baselineWarning? (label : String) (o : Outcome) : Option String :=
  match o with
  | .ran s =>
    if s.counterexample.isSome then some s!"{label} fails on the original functions"
    else if s.timedOut then
      some s!"{label} timed out on the original functions"
    else if s.held == 0 && s.discarded == 0 && s.generationFailures > 0 then
      some s!"{label}: the generators produced no inputs, so the theorem was not tested"
    else if s.held == 0 then
      some s!"{label}: no input satisfies the hypotheses; the theorem may be vacuous"
    else none
  | .untestable r =>
    some s!"{label} is not executable, so no broken version is run against it: {r}"

/-- Formats the full `#assay` table and summary lines. With `verbose`, the equivalent and stillborn
mutants are in the table, the stillborn ones with their errors. -/
def formatReport (clauseLabels : Array String) (baseline : Array Outcome)
    (results : Array MutantResult) (verbose := false) : String := Id.run do
  let mut lines := #["theorems, run on the original functions:"]
  for label in clauseLabels, o in baseline, i in [0:clauseLabels.size] do
    lines := lines.push s!"  T{i + 1} {label}: {formatBaselineNote o}"
  let shown := results.filter fun r =>
    verbose || !(r.verdict matches .equivalent | .stillborn)
  let width := shown.foldl (fun w r => max w r.mutant.label.length) 6
  lines := lines.push ""
  let colWidth := max 3 (s!"T{clauseLabels.size}").length
  let header := pad "mutant" width ++ "  " ++
    " ".intercalate ((List.range clauseLabels.size).map fun i => pad s!"T{i + 1}" colWidth) ++
    "  verdict"
  lines := lines.push header
  for r in shown do
    let symbols := if r.cells.isEmpty then clauseLabels.toList.map fun _ => "" else r.cells.toList.map Cell.symbol
    let cells := " ".intercalate (symbols.map (pad · colWidth))
    let v := match r.verdict with
      | .killed => "killed"
      | .hole _ _ => "HOLE"
      | .inconclusive => "untested"
      | .timeout => "timeout"
      | .unwired => "unwired"
      | .error => "error"
      | .equivalent => "equivalent"
      | .stillborn => s!"stillborn: {oneLine r.reason}"
    lines := lines.push s!"{pad r.mutant.label width}  {cells}  {v}"
  let count (p : MutantVerdict → Bool) := (results.filter fun r => p r.verdict).size
  let holes := results.filter fun r => r.verdict matches .hole _ _
  lines := lines.push ""
  lines := lines.push s!"{results.size} mutants: {count (fun v => v matches .killed)} killed, {holes.size} holes, {count (fun v => v matches .inconclusive)} untested, {count (fun v => v matches .equivalent)} equivalent, {count (fun v => v matches .timeout)} timed out, {count (fun v => v matches .stillborn)} stillborn, {count (fun v => v matches .unwired)} unwired, {count (fun v => v matches .error)} errors"
  return "\n".intercalate lines.toList

/-- The warnings about the mutants of `f` that no theorem had a full chance to kill. -/
def mutantWarnings (f : Name) (results : Array MutantResult) (warnOnUntested : Bool) :
    Array String := Id.run do
  let of (p : MutantVerdict → Bool) := results.filter fun r => r.mutant.fn == f && p r.verdict
  let versions (rs : Array MutantResult) (one many : String) :=
    let fn := s!"of `{f.eraseMacroScopes}`"
    if rs.size == 1 then s!"1 broken version {fn} {one}" else s!"{rs.size} broken versions {fn} {many}"
  let mut warnings := #[]
  let unwired := of (· matches .unwired)
  if let some r := unwired[0]? then
    warnings := warnings.push
      s!"{versions unwired "was" "were"} not run, because the copies still use original definitions: {r.reason}"
  let errors := of (· matches .error)
  if let some r := errors[0]? then
    warnings := warnings.push
      s!"{versions errors "was" "were"} not run to the end, because of an error: `{r.mutant.label}`: {oneLine r.reason}"
  let timeouts := of (· matches .timeout)
  if !timeouts.isEmpty then
    warnings := warnings.push
      s!"{versions timeouts "timed" "timed"} out; the theorems are not shown to rule them out"
  let untested := of (· matches .inconclusive)
  if warnOnUntested && !untested.isEmpty then
    warnings := warnings.push
      s!"{versions untested "is" "are"} untested; the theorems are not shown to rule them out"
  return warnings

/-- Collects all non-hole diagnostic warnings for an `#assay` run. `copyErrors` has the functions
whose unmodified copy does not elaborate, with the first error of each. -/
def collectWarnings (fns : Array Name) (clauseLabels : Array String) (baseline : Array Outcome)
    (results : Array MutantResult) (warnOnUntested := false)
    (copyErrors : Array (Name × String) := #[]) : Array String := Id.run do
  let mut warnings := #[]
  for label in clauseLabels, o in baseline do
    if let some w := baselineWarning? label o then
      warnings := warnings.push w
  for (f, err) in copyErrors do
    warnings := warnings.push
      s!"the unmodified copy of `{f.eraseMacroScopes}` does not elaborate, so the broken versions that edit its body are stillborn: {oneLine err}"
  for f in fns do
    warnings := warnings ++ mutantWarnings f results warnOnUntested
    if !results.any fun r => r.mutant.fn == f && r.verdict matches .killed then
      warnings := warnings.push
        s!"no broken version of `{f.eraseMacroScopes}` was killed; the theorems are not shown to constrain it"
  for label in clauseLabels, o in baseline, i in [0:clauseLabels.size] do
    let .ran s := o | continue
    if s.counterexample.isSome || s.held == 0 || s.timedOut then continue
    let cellIs (p : Cell → Bool) (r : MutantResult) := (r.cells[i]?.map p).getD false
    if results.any (cellIs (fun c => c matches .killed _)) then continue
    if results.any fun r => r.verdict matches .killed && cellIs (fun c => c matches .held) r then
      warnings := warnings.push
        s!"{label} killed no broken version, while the other theorems killed some it held on; it is not shown to constrain the functions"
  return warnings

/-- Formats the hole diagnostics for every `.hole` mutant result. -/
def holeMessages (results : Array MutantResult) : Array String :=
  results.filterMap fun h =>
    match h.verdict with
    | .hole t d =>
      let differs := s!"{t}: {", ".intercalate d}"
      some s!"hole: `{h.mutant.label}` satisfies every theorem but changes the output on an input that satisfies the hypotheses of {differs}"
    | _ => none

/-- Runs every mutant of the functions against the theorems about them (`named`, or else the
theorems in the functions' modules that mention them) and reports the result. A hole is reported where
the mutant changes the source when that is in the current file, and at `ref` otherwise. -/
def assay (fns : Array Name) (named : Option (Array Name)) (ref : Syntax) : CommandElabM Unit := do
  let opts ← getOptions
  let minSatisfied := assay.minSatisfied.get opts
  let env ← getEnv
  let fnMods := fns.map (moduleOf env)
  let thms ← match named with
    | some ts => pure ts
    | none => do
      let affected ← liftCoreM <| dependentsOfMany fnMods fns
      liftTermElabM <| theoremsAbout affected
  if thms.isEmpty then
    throwErrorAt ref "no theorem mentions {formatNames fns}"
  let mods := (fnMods ++ thms.map (moduleOf env)).foldl (fun acc m => if acc.contains m then acc else acc.push m) #[]
  let roots := mods.foldl (fun acc m => if acc.contains m.getRoot then acc else acc.push m.getRoot) #[]
  let propDefs ← liftTermElabM <| propDefsIn mods
  let statements ← thms.mapM fun t => liftTermElabM <| statementOf propDefs t
  let types := statements ++ (← fns.mapM fun f => return (← getConstInfo f).type)
  for i in ← liftCoreM <| inductiveClosure roots types do
    ensureInstances i
  let mut clauses := #[]
  for t in thms, s in statements do
    clauses := clauses ++ (← liftTermElabM <| clausesOf t s)
  let timeout := assay.timeout.get opts
  let samples := assay.samples.get opts
  let maxSamples := assay.maxSamples.get opts
  let mut baseline := #[]
  let mut counts := #[]
  for c in clauses do
    let first ← runClause c.statement samples ((← IO.monoMsNow) + timeout)
    let count := match first with
      | .ran s => countFor samples maxSamples minSatisfied s
      | .untestable _ => samples
    counts := counts.push count
    baseline := baseline.push (← if count == samples then pure first else runClause c.statement count ((← IO.monoMsNow) + timeout))
  let mut results := #[]
  let mut copyErrors := #[]
  for f in fns do
    let chain ← liftCoreM <| chainTo roots statements f
    let mut files : Std.HashMap Name SourceFile := {}
    let mut renamed := #[]
    let mut sources := #[]
    for g in chain do
      let mod := moduleOf env g
      let gsrc ← match files[mod]? with
        | some s => pure s
        | none => do
          let s ← sourceOf g
          files := files.insert mod s
          pure s
      let gcmd ← commandOf gsrc g
      renamed := renamed.push g
      sources := sources.push (gsrc, gcmd)
    for g in chain, (gsrc, gcmd) in sources do
      let ns := declNamespace gcmd g
      for w in declIdsOf gcmd do
        let n := ns ++ w
        let n := if env.contains n then n else mkPrivateNameCore (moduleOf env g) n
        if env.contains n && !renamed.contains n then
          renamed := renamed.push n
          sources := sources.push (gsrc, gcmd)
    let (src, cmd) := sources[0]!
    let reps ← liftTermElabM <| replacements f
    let fLabel := fnLabel fns f
    let mutants := reps.map (fun (l, v) => { fn := f, label := s!"{fLabel} := {l}", change := .replace v : Mutant })
      ++ (editMutants src f (← declarationOf src cmd f)).map fun m => { m with label := s!"{fLabel}: {m.label}" }
    let unmodified : Mutant := { fn := f, label := "", change := .edits #[] }
    let copyError? ← withoutModifyingEnv <| tryCatch (elabMutant unmodified renamed sources) fun e => do
      if e.isInterrupt then throw e
      return some (← e.toMessageData.toString)
    if let some err := copyError? then
      copyErrors := copyErrors.push (f, err)
    for m in mutants do
      let r : MutantResult ← withoutModifyingEnv <| tryCatch (do
        if let some err ← elabMutant m renamed sources then
          return { mutant := m, verdict := .stillborn, cells := #[], reason := err }
        let replaced := if m.change matches .replace _ then some f else none
        if let some (g, original) := (unwiredUses (← getEnv) renamed replaced)[0]? then
          return {
            mutant := m, verdict := .unwired, cells := #[]
            reason := s!"the copy of `{privateToUserName g}` uses `{privateToUserName original}`" }
        let deadline := (← IO.monoMsNow) + timeout
        let same ← runClause (← liftTermElabM <| sameOutput f) samples deadline (onlyAll := true)
        if let .ran s := same then
          if s.counterexample.isNone && s.exhaustive then
            return { mutant := m, verdict := .equivalent, cells := #[] }
        let mut cells := #[]
        let mut timedOut := false
        for c in clauses, b in baseline, count in counts do
          let usable := match b with | .ran s => s.counterexample.isNone | _ => false
          if !c.statement.getUsedConstants.any renamed.contains then
            cells := cells.push Cell.skipped
            continue
          if !usable then
            cells := cells.push Cell.untested
            continue
          let mo ← runClause (substitute (← getEnv) renamed c.statement) count deadline
          let (cell, cellTimedOut) := cellOfOutcome b mo minSatisfied
          if cellTimedOut then timedOut := true
          cells := cells.push cell
        if let some v := verdictFromCells cells timedOut then
          return { mutant := m, verdict := v, cells }
        let mut differs := none
        let mut compared := false
        for c in clauses, b in baseline, count in counts do
          let usable := match b with | .ran s => s.counterexample.isNone | _ => false
          if !usable || differs.isSome then continue
          let some stmt ← liftTermElabM (do differsUnder renamed (← specialize c.statement)) | continue
          if let .ran s ← runClause stmt count deadline then
            if s.held > 0 then compared := true
            if s.timedOut then timedOut := true
            differs := s.counterexample.map fun d => (c.label, d)
        return { mutant := m, verdict := verdictAfterCompare differs timedOut compared, cells })
        fun e => do
          if e.isInterrupt then throw e
          return { mutant := m, verdict := .error, cells := #[], reason := ← e.toMessageData.toString }
      results := results.push { r with ref? := ← mutantRef? m }
  let clauseLabels := clauses.map Clause.label
  logInfoAt ref (MessageData.ofFormat (Std.Format.text (formatReport clauseLabels baseline results (assay.verbose.get opts))))
  for w in collectWarnings fns clauseLabels baseline results (assay.warnOnUntested.get opts) copyErrors do
    logWarningAt ref m!"{w}"
  for r in results do
    for msg in holeMessages #[r] do
      let ref := r.ref?.getD ref
      if assay.failOnHole.get opts then logErrorAt ref m!"{msg}" else logWarningAt ref m!"{msg}"

/-- Human-readable kind of a constant for `#assay` argument diagnostics. -/
def constKindLabel : ConstantInfo → String
  | .defnInfo _ => "a definition"
  | .thmInfo _ => "a theorem"
  | .inductInfo _ => "an inductive type"
  | .ctorInfo _ => "a constructor"
  | .opaqueInfo _ => "an opaque declaration"
  | .axiomInfo _ => "an axiom"
  | .recInfo _ => "a recursor"
  | .quotInfo _ => "a quotient primitive"

/-- `#assay f g …` runs broken versions of `f`, `g`, … against the theorems about them.
`#assay f g … using t₁ t₂ …` runs them against the theorems `t₁`, `t₂`, … instead, which may be in
other modules. -/
syntax (name := assayCmd) "#assay " ident+ (" using " ident+)? : command

@[command_elab assayCmd]
def elabLeanassay : CommandElab := fun stx => withLogging do
  let resolveFn (idStx : Syntax) : CommandElabM Name := do
    let fn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo idStx
    let info ← getConstInfo fn
    match info with
    | .defnInfo _ => return fn
    | .thmInfo _ =>
      throwErrorAt idStx "`{fn}` is a theorem, not a function definition; pass the function to `#assay` and list theorems after `using`"
    | _ =>
      throwErrorAt idStx "`{fn}` is {constKindLabel info}, not a function definition; pass a `def` function to `#assay`"
  let resolveThm (idStx : Syntax) : CommandElabM Name := do
    let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo idStx
    let info ← getConstInfo thm
    let ok ← match info with
      | .thmInfo _ => pure true
      | _ => liftTermElabM <| isProp info.type
    unless ok do
      let tyStr := oneLine (toString (← liftTermElabM <| ppExpr info.type))
      throwErrorAt idStx "`{thm}` after `using` is not a theorem (`{tyStr}` is not a proposition); pass theorem names after `using`"
    return thm
  let fns ← stx[1].getArgs.mapM resolveFn
  let named ← if stx[2].isNone then pure none else some <$> stx[2][1].getArgs.mapM resolveThm
  withBoundaryGenerators <| assay fns named stx

end Leanassay
