import Lean
import Leanassay.Collect

/-!
Reading the source of a declaration, and elaborating an edited copy of it under a new name.

A mutant of `f` is elaborated as a new declaration `f_assay` next to `f`, from `f`'s source text
with the edit applied and every reference to a renamed function rewritten. Functions that call
`f` are copied the same way, so that they call the mutant.
-/

open Lean Meta Elab Command Parser

namespace Leanassay

/-- A parsed source file. -/
structure SourceFile where
  /-- The file's text. -/
  text : String
  /-- The commands after the header, with positions into `text`. -/
  commands : Array Syntax
  deriving Inhabited

/-- Resolves a module's `.lean` candidate path from its `.olean` path without escaping the
enclosing `.lake` package root or clamping shallow paths to the filesystem root. -/
def resolveSourceFromOLean (olean : System.FilePath) (mod : Name) : Option System.FilePath := Id.run do
  let parts : List Name := mod.components
  let head :: tail := parts | return none
  let mut cur := olean.withExtension ""
  for c in parts.reverse do
    if cur.fileName != some c.toString then return none
    let some p := cur.parent | return none
    cur := p
  let buildPath (root? : Option System.FilePath) : System.FilePath :=
    let base := match root? with
      | some r => parts.foldl (fun (p : System.FilePath) (c : Name) => p / c.toString) r
      | none => tail.foldl (fun (p : System.FilePath) (c : Name) => p / c.toString) (System.FilePath.mk head.toString)
    base.withExtension "lean"
  let mut scan : Option System.FilePath := some cur
  let mut lakeDir : Option System.FilePath := none
  while h : scan.isSome do
    let d := scan.get h
    if d.fileName == some ".lake" then
      lakeDir := some d
      break
    scan := d.parent
  if let some d := lakeDir then
    return some (buildPath d.parent)
  if cur.fileName != some "lean" then return none
  let some libDir := cur.parent | return none
  if libDir.fileName != some "lib" then return none
  let some buildDir := libDir.parent | return none
  if buildDir.fileName != some "build" then return none
  match buildDir.parent with
  | some root =>
    if root.fileName.isNone then return none
    else return some (buildPath (some root))
  | none => return some (buildPath none)

/-- The `.lean` file of a module: on `LEAN_SRC_PATH`, or next to the package that built its
`.olean`. -/
def sourcePathOf (mod : Name) : IO System.FilePath := do
  if let some p ← (← getSrcSearchPath).findModuleWithExt "lean" mod then
    return p
  let olean ← findOLean mod
  if let some p := resolveSourceFromOLean olean mod then
    if ← p.pathExists then return p
  throw <| IO.userError s!"cannot find the source of module {mod}"

/-- Parses a file into its commands. -/
def parseSource (fileName text : String) : CommandElabM SourceFile := do
  let inputCtx := mkInputContext text fileName
  let (_, state, _) ← liftM (m := IO) <| parseHeader inputCtx
  let env ← getEnv
  let pmctx : ParserModuleContext := { env, options := ← getOptions }
  let mut state := state
  let mut cmds := #[]
  let mut log := {}
  repeat
    let (cmd, s, l) := parseCommand inputCtx pmctx state log
    state := s
    log := l
    if isTerminalCommand cmd then break
    cmds := cmds.push cmd
  return { text, commands := cmds }

/-- The source of the module or file that declares `n`. -/
def sourceOf (n : Name) : CommandElabM SourceFile := do
  let env ← getEnv
  if env.getModuleIdxFor? n |>.isNone then
    let ctx ← read
    return ← parseSource ctx.fileName ctx.fileMap.source
  let path ← sourcePathOf (moduleOf env n)
  parseSource path.toString (← IO.FS.readFile path)

/-- Whether the components of `p` are the last components of `q`. -/
def isSuffixOf (p q : Name) : Bool :=
  let ps := p.components
  let qs := q.components
  ps.length ≤ qs.length && qs.drop (qs.length - ps.length) == ps

/-- The names written in the `declId`s of a command: one, or each declaration of a `mutual`
block. -/
partial def declIdsOf (stx : Syntax) : Array Name :=
  if stx.isOfKind ``Command.declId then #[stx[0].getId]
  else stx.getArgs.foldl (fun acc a => acc ++ declIdsOf a) #[]

/-- Whether `cmd` declares `n`: one of its `declId`s matches the suffix of `n` (including its
final component), or `cmd` is an unnamed `instance` for a synthesized `inst` constant. -/
def commandDeclares (cmd : Syntax) (n : Name) : Bool :=
  let u := privateToUserName n
  let ids := declIdsOf cmd
  if ids.isEmpty then
    (cmd.find? (·.isOfKind ``Command.instance)).isSome &&
      (u.componentsRev.head?.map (fun c => c.toString.startsWith "inst") |>.getD false)
  else
    ids.any fun id => id.componentsRev.head? == u.componentsRev.head? && isSuffixOf id u

/-- The command of a source file that declares `n`. -/
def commandOf (src : SourceFile) (n : Name) : CommandElabM Syntax := do
  let some ranges ← findDeclarationRanges? n
    | throwError "no source position for {n}"
  let fileMap := FileMap.ofString src.text
  let pos := fileMap.ofPosition ranges.range.pos
  for cmd in src.commands do
    let some s := cmd.getPos? | continue
    let some e := cmd.getTailPos? | continue
    if s ≤ pos && pos < e then
      unless commandDeclares cmd n do
        throwError "source command at recorded position does not declare `{n}`; the `.olean` file for `{moduleOf (← getEnv) n}` may be stale"
      return cmd
  throwError "cannot find the command that declares {n}"

/-- The declaration of `n` in its command: the command, or the declaration of a `mutual` block
that declares `n`. -/
def declarationOf (src : SourceFile) (cmd : Syntax) (n : Name) : CommandElabM Syntax := do
  if !cmd.isOfKind ``Command.mutual then return cmd
  let some ranges ← findDeclarationRanges? n | return cmd
  let pos := (FileMap.ofString src.text).ofPosition ranges.range.pos
  for decl in cmd[1].getArgs do
    let some s := decl.getPos? | continue
    let some e := decl.getTailPos? | continue
    if s ≤ pos && pos < e then return decl
  return cmd

/-- The text of a syntax node. -/
def textOf (src : SourceFile) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some s, some e => String.Pos.Raw.extract src.text s e
  | _, _ => ""

/-- A replacement of the text between two positions. -/
structure Edit where
  start : String.Pos.Raw
  stop : String.Pos.Raw
  replacement : String
  deriving Inhabited

/-- Applies non-overlapping edits to a span of a text. -/
def applyEdits (text : String) (start stop : String.Pos.Raw) (edits : Array Edit) : String := Id.run do
  let edits := edits.qsort (fun a b => a.start < b.start)
  let mut out := ""
  let mut cur := start
  for e in edits do
    out := out ++ String.Pos.Raw.extract text cur e.start ++ e.replacement
    cur := e.stop
  return out ++ String.Pos.Raw.extract text cur stop

/-- The name with `suffix` added to its last component. -/
def suffixed (n : Name) (suffix : String) : Name :=
  match n with
  | .str p s => .str p (s ++ suffix)
  | _ => n

/-- The suffix of the names mutants are elaborated under. -/
def mutantSuffix : String := "_assay"

/-- The name the copy of `n` gets when its source is elaborated in the current module: `n` with
`mutantSuffix`, and for a private `n`, private to the current module. -/
def mutantName (env : Environment) (n : Name) : Name :=
  match privateToUserName? n with
  | some u => mkPrivateName env (suffixed u mutantSuffix)
  | none => suffixed n mutantSuffix

/-- Whether an identifier as written may refer to a renamed declaration: its last component is
the declaration's, and what comes before it is empty, is the end of the declaration's namespace
(`P.f` for `A.P.f`), or starts with a lowercase letter (a variable, for `x.f`) without matching an
unrelated multi-component constant in the environment (`proved.otherMod.f`). -/
def mayRefer (renamed : Array Name) (written : Name)
    (existsOtherConst : Name → Bool := fun _ => false) : Bool :=
  match written with
  | .str p s =>
    let lower := match p.components.head? with
      | some (.str _ h) => !h.isEmpty && h.front.isLower
      | _ => false
    let asVarDot := lower && !(p.getNumParts > 1 && existsOtherConst written)
    renamed.any fun n =>
      let u := privateToUserName n
      match u with
      | .str q t => t == s && (p.isAnonymous || isSuffixOf p q || asVarDot)
      | _ => false
  | _ => false

/-- Edits that rename every identifier that may refer to a renamed declaration, except a
constructor written `.c`, a structure instance field name, or a named-argument parameter name. -/
partial def renameEdits (renamed : Array Name) (suffix : String) (stx : Syntax)
    (existsOtherConst : Name → Bool := fun _ => false) : Array Edit :=
  go stx #[]
where
  go (stx : Syntax) (acc : Array Edit) : Array Edit :=
    match stx with
    | .ident _ raw val _ =>
      match stx.getPos?, stx.getTailPos? with
      | some p, some e =>
        if mayRefer renamed val existsOtherConst then
          acc.push { start := p, stop := e, replacement := raw.toString ++ suffix }
        else acc
      | _, _ => acc
    | .node _ kind args =>
      if kind == ``Parser.Term.dotIdent then acc
      else if kind == `choice then
        if args.isEmpty then acc else go args[0]! acc
      else if kind == ``Parser.Term.structInstField then
        let lvalArgs := if args.isEmpty then #[] else args[0]!.getArgs
        let acc := (lvalArgs.extract 1 lvalArgs.size).foldl (fun acc a => go a acc) acc
        (args.extract 1 args.size).foldl (fun acc a => go a acc) acc
      else if kind == ``Parser.Term.namedArgument then
        (args.extract 2 args.size).foldl (fun acc a => go a acc) acc
      else args.foldl (fun acc a => go a acc) acc
    | _ => acc

/-- The namespace a declaration was written in: its name without the name written in its
`declId`, which in a `mutual` block is the longest one that `n` ends with. -/
def declNamespace (cmd : Syntax) (n : Name) : Name := Id.run do
  let n := privateToUserName n
  let ids := declIdsOf cmd
  let matching := ids.filter (·.isSuffixOf n)
  let longest := matching.foldl (fun a b => if b.getNumParts > a.getNumParts then b else a) .anonymous
  let some written := if matching.isEmpty then ids[0]? else some longest | return n.getPrefix
  let mut ns := n
  for _ in written.components do
    ns := ns.getPrefix
  return ns

/-- The `open`, `universe` and `variable` commands in `src` that are still in scope at `cmd`, tracking nested
`section`, `namespace`, and `end` blocks up to `cmd`. -/
def activeContextBefore (src : SourceFile) (cmd : Syntax) : Array String := Id.run do
  let pos := cmd.getPos?.getD 0
  let mut stack : Array (Array String) := #[#[]]
  for c in src.commands do
    let some cpos := c.getPos? | continue
    if cpos ≥ pos then break
    if c.isOfKind ``Command.section then
      let n := if c[2].getNumArgs == 0 then 1 else max 1 c[2][0].getId.getNumParts
      for _ in [0:n] do
        stack := stack.push #[]
    else if c.isOfKind ``Command.namespace then
      let n := max 1 c[1].getId.getNumParts
      for _ in [0:n] do
        stack := stack.push #[]
    else if c.isOfKind ``Command.end then
      let n := if c[1].getNumArgs == 0 then 1 else max 1 c[1][0].getId.getNumParts
      for _ in [0:n] do
        if stack.size > 1 then stack := stack.pop
    else if c.isOfKind ``Command.open || c.isOfKind ``Command.universe ||
        c.isOfKind ``Command.variable then
      let top := stack.back!.push (textOf src c)
      stack := stack.pop.push top
  return stack.foldl (· ++ ·) #[]

/-- Wraps the text of a command of a source file in an isolated scope (`section` for the root
namespace, `namespace` otherwise) together with the `open`, `universe` and `variable` commands active at that
command. -/
def wrap (src : SourceFile) (cmd : Syntax) (ns : Name) (body : String) : String :=
  let pre := "\n".intercalate (activeContextBefore src cmd).toList
  if ns.isAnonymous then s!"section\n{pre}\n{body}\nend\n"
  else s!"namespace {ns}\n{pre}\n{body}\nend {ns}\n"

/-- Elaborates the commands in a text outside every namespace and section, with the current options,
restoring `messages`, `infoState`, and `scopes` even if
elaboration throws. Returns the first error of the parser or of a command, or `none`. -/
partial def elabText (text : String) : CommandElabM (Option String) := do
  let inputCtx := mkInputContext text "<assay>"
  let s0 ← get
  let before := s0.messages
  let infoBefore := s0.infoState
  let scopesBefore := s0.scopes
  modify fun s => { s with messages := {} }
  try
    let parseLog ← withScope (fun sc => { header := "", opts := sc.opts.setBool `Elab.async false }) do
      withReader ({ · with fileMap := FileMap.ofString text, fileName := "<assay>" }) do
        loop inputCtx {} {}
    let errors := (parseLog ++ (← get).messages).toList.filter (·.severity matches .error)
    errors.head?.mapM fun m => m.data.toString
  finally
    modify fun s => { s with messages := before, infoState := infoBefore, scopes := scopesBefore }
where
  loop (inputCtx : InputContext) (state : ModuleParserState) (log : MessageLog) :
      CommandElabM MessageLog := do
    let (cmd, state, log) := parseCommand inputCtx { env := ← getEnv, options := ← getOptions } state log
    if isTerminalCommand cmd then return log
    elabCommand cmd
    loop inputCtx state log

end Leanassay
