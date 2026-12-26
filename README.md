<p align="center">
  <img src="docs/assets/banner.png" alt="leanassay: run broken implementations against your Lean theorems" width="880">
</p>

<p align="center"><strong>Do your Lean theorems pin down your implementation?</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leanassay/tags"><img src="https://img.shields.io/github/v/tag/conao3/lean-leanassay" alt="Latest tag"></a>
  <a href="https://github.com/conao3/lean-leanassay/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leanassay/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/lean-leanassay" alt="License: Apache-2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean v4.35.0"></a>
  <a href="https://github.com/conao3/lean-leanassay/stargazers"><img src="https://img.shields.io/github/stars/conao3/lean-leanassay?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#install">Install</a> |
  <a href="#what-it-checks">What it checks</a> |
  <a href="#options">Options</a> |
  <a href="#limits">Limits</a> |
  <a href="#development">Development</a>
</p>

# leanassay

Check whether your Lean theorems pin down your implementation, by running broken implementations
against them.

A proof that goes through says nothing about the implementation if a broken implementation
satisfies the same theorems. `#assay f` breaks `f` in many small ways, runs every theorem about
`f` against each broken version, and reports the broken versions that satisfy every theorem but
change what `f` returns on an input that satisfies a theorem's hypotheses.

It doesn't need the proofs: it decides the statements on concrete inputs, so it also works on
theorems that are still `sorry`.

The name pairs `lean` with `assay`, the test of a metal's purity, sharing the same testing metaphor
as [rust-lsp-touchstone](https://github.com/conao3/rust-lsp-touchstone).

```lean
import Leanassay
import MyProject.Progress

#assay proved.step
```

```
theorems, run on the original functions:
  T1 ended_accepts_nothing: 3/3 all inputs satisfy the hypotheses
  T2 only_begin_leaves_created.1: 1/9 all inputs satisfy the hypotheses
  …

mutant                                                        T1  T2  T3  T4  T5  T6  T7   verdict
step := fun _ _ => none                                       ·   ?   ?   ·   ·   ?   ✗    killed
step: 19:3: add | .begun, .begin => some .begun               ·   ·   ·   ·   ·   ·   ·    HOLE
…

19 mutants: 17 killed, 2 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
warning: hole: `step: 19:3: add | .begun, .begin => some .begun` satisfies every theorem but changes the output on an input that satisfies the hypotheses of begun_never_returns_to_created: k := proved.ProgressKind.begin
```

The full outputs for 3 files of [lsp-touchstone](https://github.com/conao3/rust-lsp-touchstone)
are the tests in [`LeanassayTest/`](LeanassayTest).

## Install

Lean 4.35.0. Add the package to `lakefile.toml`:

```toml
[[require]]
name = "leanassay"
git = "https://github.com/conao3/lean-leanassay"
rev = "v0.4.0"
```

Run `#assay` in a file of its own: it derives the instances it needs (`Repr`, `DecidableEq`,
plausible's `Arbitrary` and `Shrinkable`) for the types of the audited package that the statements
use, and for the types of their fields first, where a deriving handler applies; those instances
stay in that file. For a recursive type it writes the `Arbitrary` generator itself (see
[What it checks](#what-it-checks)), and for a nested one the `DecidableEq` instance too.

## What it checks

For `#assay f g …`:

1. It collects the theorems in the modules of `f`, `g`, … whose statements mention them or a
   definition that calls them. `#assay f g … using t₁ t₂ …` takes the theorems `t₁`, `t₂`, …
   instead, from any module. A proposition defined in the modules of the functions and the theorems
   that a conclusion is gets unfolded, so `theorem p_proven : P` with `def P : Prop := ∀ x, …` is
   read as `∀ x, …`; the propositions inside the conclusion stay folded.
   Each conjunct of a conclusion is a column of the table, also after unfolding `let` and `have`
   and under binders and hypotheses (`H → A ∧ B` gives `H → A` and `H → B`).
   - A hypothesis may be passed to the functions as a precondition (`f xs h` with
     `h : f_precond xs`). A column computes its conclusion only on inputs that satisfy the
     hypotheses, with the proofs replaced by the axiom `Leanassay.assumed`, which the compiler erases.
   - A `structure … : Prop` with proof fields is checked field by field, including fields from
     `extends`. A field that uses an earlier proof is checked only when its prerequisites hold.
     In the audited modules, structure conclusions get one column per conjunct, and a theorem
     can be found through a function mentioned in a structure's fields.
2. It runs every column on the original functions. A column that fails on the original or isn't
   executable gets a warning, and is `?` for every broken version it depends on, so that such a
   version isn't reported as a hole. A column whose hypotheses no input satisfies is reported as
   possibly vacuous.
3. It breaks each function:
   - whole replacements: `default`, each constructor of the result type (and `some c` for each
     constructor `c` without fields), an argument returned unchanged, `xs.take 1` and `xs.reverse`
     of a list argument;
   - edits of the body: swapping a comparison, arithmetic or boolean operator, moving a numeric
     literal by one, swapping `take`/`drop`, `min`/`max` and similar pairs, swapping the operands
     of `++`, `-`, `/`, `%`, `^`, giving a match arm the result of another arm, adding an
     arm before the catch-all arm for a combination of constructors that has none, and swapping the
     branches of an `if`.
4. Each broken version is elaborated next to the original under a new name, together with the
   definitions between it and the theorems: those the statements reach that call it, directly or
   through each other, in any module of the same package. For a whole replacement in a
   `mutual` block, the other members are elaborated together with calls redirected to the
   replacement. Body edits are elaborated with the entire block. Versions that don't typecheck, or whose
   type is no longer the original's, are counted as `stillborn`. The function is also elaborated once
   without any change; if that fails, a warning says so, because the edits of its body are then
   stillborn for lack of their context (such as a `local notation`) and not for what they change.
   A version is `unwired`, and isn't run, when one of the copies still uses an original definition,
   such as a caller that reaches the function through a notation. A version on which `#assay` itself
   fails is an `error`. Both get a warning.
5. Every column is run on the broken version. A cell is `✗` when an input satisfies the hypotheses
   but not the conclusion, `·` when enough inputs satisfied the hypotheses and the conclusion held,
   `?` when too few inputs satisfied the hypotheses or the column doesn't run, and `-` when the
   column doesn't depend on the function.

A broken version is a `HOLE` when every column that depends on it held and, on an input that
satisfies the hypotheses of some column, a function it changes returns a different value from the
original. The warning names that theorem and input. A version whose output equals the original on
every value of its arguments (when they are few enough to try them all), or on every input tried
that satisfies the hypotheses of the columns, is counted as equivalent and isn't shown. Outputs are
compared where their type has decidable equality; a version that holds every column while none of
the outputs in the statements can be compared is reported as `untested`. Leanassay supplies
low-priority decidable equality for `Except ε α` when both payload types have it. This also
allows equations with `.ok` and `.error` to run without a user-provided instance.

How many inputs a column tries is fixed by the options, not by the clock. `assay.timeout` is a safety
net for versions that don't terminate: each broken version has that many milliseconds to run the
columns, and each column has as many to run on the original functions. The inputs run on a thread of
their own, which is abandoned at the deadline even in the middle of an input. A version that isn't
killed before then is reported as `timeout`, with a warning.

A function none of whose broken versions is killed gets a warning: the theorems are not shown to
constrain it. A column that kills no broken version also gets a warning when it held on a version
that another column killed, such as a tautology next to a theorem that kills every version. A
column that timed out or found no satisfying input on the original, or that held only on versions
reported as `untested`, `timeout` or `HOLE`, gets no such warning: the other warnings cover it.
Original columns that time out or generate no inputs warn and cannot be used to declare a hole.
With the warnings for holes, for versions that are `timeout`, `unwired` or `error`, for columns that
aren't executable and for hypotheses that no input satisfies, this makes `lake build --wfail` on a file of `#assay` commands a check that the
theorems about each audited function run, rule out a broken version, each rule one out when the
others do, and leave no hole among the versions tried. Versions that are `untested` get a warning only
with `assay.warnOnUntested`.

The warning for a hole is at the place in the source that the version changes when the function is in
the same file as `#assay`, and at the `#assay` command otherwise. The other messages are at the
command.

Inputs are random, from a fixed seed, so a run always gives the same table. When every binder has
a type whose constructors have no fields, and the product of their sizes is at most
`assay.enumLimit`, every input is tried instead. A column whose hypotheses few random inputs satisfy
can get more attempts, up to `assay.maxSamples` (never fewer than `assay.samples`). Failed draws
are counted separately from inputs that did not satisfy the hypotheses; a failed draw advances the
random stream before the next attempt. The `Char` generator mixes ASCII with characters of
every UTF-8 and UTF-16 width and the code points at the boundaries between widths.
The `UInt8`, `UInt16`, `UInt32`, `UInt64` and `BitVec n` generators mix size-limited and
full-width random draws with values just below and at the midpoint and maximum, plus zero
and one. These generators replace plausible's instances only while `#assay` runs, at a priority below
the default one: an `Arbitrary` instance that you declare for one of these types is used instead,
also for the fields of a structure whose generator `#assay` derives. A binder of type `Fin n` can be sampled when its bound is another input. A draw
with bound zero fails because the type is empty.

The generator of a recursive type (a constructor field's type mentions the type, or one declared
with it in a `mutual` block) shrinks the size on the way to every recursive field. A field of the
type itself gets the size left after the constructor, split among the constructor's recursive
fields. A field that holds the type inside another one (`children : List Node`, `Option Node`)
gets the square root of the size, for the container and the values in it: a type with one such
field comes out with 1 to 15 nodes at size 30, the default bound. At size 0 a constructor
without recursive fields is picked, or the containers come out empty. This covers nested
inductive types and recursive structures, for which plausible's derived generator draws the
container at the full size at every level and doesn't stop.

Lean's deriving handler for `DecidableEq` refuses nested inductive types. For them `#assay` writes
one structurally recursive function for the type and one for each container it is nested in, so that
outputs such as a syntax tree with `children : List Node` can be compared.

## Proving that a specification rejects a mutant

`#assay_witness name : spec, implementation, mutant` declares a theorem of type
`Leanassay.Witness spec implementation mutant`. The specification takes an implementation
and returns a proposition. The theorem has two projections, `name.holds : spec implementation`
and `name.differs : ¬ spec mutant`. No generator, sampling or equality test on functions is needed.

```lean
import Leanassay

def step (n : Nat) : Option Nat := some (n + 1)
def stuck (n : Nat) : Option Nat := some n

def atZero (f : Nat → Option Nat) := f 0 = some 1
#assay_witness observed : atZero, step, stuck

def alwaysSteps (f : Nat → Option Nat) := ∀ n, f n = some (n + 1)
#assay_witness allInputs : alwaysSteps, step, stuck

def tick : StateM Nat Nat := do let n ← get; set (n + 1); return n
def peek : StateM Nat Nat := get
def advances (m : StateM Nat Nat) := ∀ s, (m.run s).2 = s + 1
#assay_witness monadic : advances, tick, peek
```

Without a proof, Lean tries reflexivity and kernel reduction of decidable goals, and then two
tactics, which you can also use in a proof of your own:

- `assay_refute` proves `¬ spec mutant` for a specification over infinite types. It puts small
  closed terms in place of the binders, in a fixed order and without a generator, until the kernel
  evaluates an instance to false: numbers near 0 and near the literals of the specification and the
  mutant, constructor applications, and the identity and constant functions. An equation between
  functions, such as two `StateM` actions, is refuted at an argument, and one between constructor
  applications without decidable equality at a field. It stops after `assay.witnessTries` instances.
- `assay_holds` proves `spec implementation` by unfolding the definitions and calling `simp`,
  `omega` and `grind`. It does no induction, so a universal claim about a recursive function
  usually needs a proof.

When one of them fails, supply a proof with `:= ⟨holds, differs⟩` or a tactic block, such as
`:= ⟨step_correct, by assay_refute⟩`.
The kernel checks the theorem and the command rejects axiom dependencies other than
`propext`, `Classical.choice` and `Quot.sound`.

## Options

| Option | Default | Meaning |
|---|---|---|
| `assay.samples` | 1000 | random inputs per column |
| `assay.maxSamples` | 30000 | ceiling for increasing random attempts when few inputs satisfy the hypotheses |
| `assay.minSatisfied` | 20 | inputs that must satisfy the hypotheses before a cell counts as `·` |
| `assay.enumLimit` | 4096 | largest number of inputs tried exhaustively, also the limit per enumerated quantifier |
| `assay.maxSize` | 30 | bound of the sizes passed to the generators: input `i` of `n` (from 0) has size `i * maxSize / n`, rounded down, so the largest is just below it |
| `assay.seed` | 0 | seed of the random inputs |
| `assay.timeout` | 30000 | milliseconds a broken version may spend running the columns, and each column on the original functions |
| `assay.witnessTries` | 512 | instances of a specification that `assay_refute` evaluates before it gives up |
| `assay.failOnHole` | false | report holes as errors, so that `lake build` fails |
| `assay.warnOnUntested` | false | warn about the broken versions reported as `untested` |
| `assay.verbose` | false | also show the `equivalent` and `stillborn` versions in the table, with the first error of each stillborn one |

## Limits

- Only executable statements. A hypothesis or conclusion runs when it has a `Decidable` instance,
  or when it is built from such parts with `∧`, `∨`, `¬`, `→`, `↔`, `∃ xs, e = c … xs ∧ …` for a
  constructor `c` (`∃ t, f x = .ok t`), `∀ xs, e = c … xs → …` with the same constructor guard,
  `∃ x, x ∈ l ∧ …` and `∀ x, x ∈ l → …` over a list that
  does not depend on `x`, a `match` on a value of a non-recursive type, and non-recursive
  definitions. A non-recursive, index-free proposition with one constructor and only proof fields
  also runs when those fields do. The list membership guard in an existential may occur anywhere
  in its conjunction.
  Nested `∀` and `∃` over small enum types and `Fin n` with a known bound run by testing
  each value up to `assay.enumLimit` unless Lean already supplies a `Decidable` instance. This supports statements such as
  `∃ state : State, step input = state ∧ valid state`, where `State` has only nullary constructors
  and `valid state` is executable. Theorems about real numbers or other noncomputable definitions
  are reported as not executable.
- For random inputs, `#assay` first tries `SampleableExt`. If Lean selects a custom instance or a
  built-in proxy instance, such as one for a function type, `#assay` uses it. Otherwise it tries
  a direct `Arbitrary` instance for the binder's type, which can generate values without
  `Shrinkable` or `Repr`. A custom `Arbitrary (List T)` or other container override takes
  precedence over Plausible's generic container instances.
- With generic `List`, `Array`, `Option`, `Prod`, `Sum`, non-dependent `Sigma`, `ULift`, and
  `NoShrink`, `#assay` resolves each element generator by the same rules, so overrides apply
  inside nested containers. If it cannot build a sampler this way, it uses a synthesized
  `SampleableExt` or `Arbitrary` instance, in that order.
- A statement over a type runs over `Int`: its binders of type `Type` are set to `Int`, its
  universes to 0, and its instance binders to the instances of `Int`.
- Random inputs only show that no counterexample was found among the inputs tried. "Equivalent"
  means the same output on every input tried.
- The outputs of a type that holds functions (such as `next : Nat → Node`) are not compared,
  because it has no decidable equality, so a broken version that returns such a type and holds every
  column is `untested` unless the statements also mention a function with a comparable output.
- Without `using`, the theorems about a function are those that mention it or a definition that
  calls it, directly or through other definitions, including the functions of its `mutual` block.
- The broken versions are elaborated from the source text, with the `open`, `universe` and
  `variable` commands in scope at the declaration.
- Lean cannot stop a computation from outside, so an input that is abandoned at `assay.timeout` keeps
  its thread busy, and may keep allocating memory, until it ends or the process exits. An input that
  overflows the stack still ends the process.
- `assay.timeout` does not include the time to elaborate the broken versions.

## Development

```sh
nix develop -c make check                  # format, dep parity, lint, build, proof audit, tests
nix develop -c scripts/update-expected.sh  # rewrite the expected output of LeanassayTest/
nix build                                  # build and test inside the Nix sandbox (without leankeel)
```

`make check` checks `plausible` revision parity (`check-deps`), runs `shellcheck`, Python syntax
validation, and `actionlint` (`lint`), builds `Leanassay` and `Examples`, runs Leankeel on the
elaborated Lean environment (`audit`), and runs `lake test`. `Examples/`,
`Leanassay.lean`, and every file under `Leanassay/` except `Leanassay/Runtime.lean` and
`Leanassay/Check.lean` reject `sorry`, custom axioms, dependencies on non-standard
axioms, unsafe declarations, `@[extern]`, and `@[implemented_by]`.
`Leanassay/Runtime.lean` (which declares `Leanassay.assumed`), `Leanassay/Check.lean`
(which evaluates checks via `unsafe` / `@[implemented_by]`), and the non-`#assay` tests in
`LeanassayTest/` reject `sorry`, `@[extern]`, and axiom dependencies outside
`Leanassay/leankeel.toml`'s allowlist.

`Examples/LspTouchstone/` holds the Lean files of lsp-touchstone at commit
[`3c19dae`](https://github.com/conao3/rust-lsp-touchstone/tree/3c19daee54f248abfad0f7540e3b65f11602375d/lean/LeanRustGen/Embed/lsp_touchstone),
and `Examples/LspTouchstoneFixed/` the progress and position files at commit
[`f77cc2b`](https://github.com/conao3/rust-lsp-touchstone/tree/f77cc2b/lean/LeanRustGen/Embed/lsp_touchstone),
which adds the theorems that kill the holes `#assay` found in the earlier files.
`Examples/Forms/` holds small files covering individual features and shapes:
precondition proofs (`Precond.lean`), top-level proposition definitions (`PropDef.lean`),
proposition structures (`PropStruct.lean`), theorems in another module calling the audited function
(`Split/`), `Except` results (`ExceptResult.lean`), fixed-width unsigned boundaries
(`Unsigned.lean`), finite `Fin` and enum quantifiers (`FiniteGuards.lean`, `Quantifiers.lean`),
statements without a `Decidable` instance or over a type variable (`Shapes.lean`), recursive and
mutually recursive types (`Recursive.lean`), custom `Arbitrary` and `SampleableExt` container
overrides (`SamplerOverrides.lean`), prefixed theorem names (`Prefixed.lean`), outputs without
decidable equality or with noncomputable equality (`Uncompared.lean`, `UntestableCompare.lean`),
non-executable statements (`Untestable.lean`), zero-kill theorems (`ZeroKill.lean`), and baseline
warning, scope, renaming, and boundary regression cases (`Diagnostics.lean`), and `Arbitrary`
instances that win over the boundary generators (`GeneratorPriority.lean`), and functions that
return nested inductive types (`Nested.lean`).
`Examples/Verina/A35.lean` is the
task `verina_advanced_35` of [VERINA](https://github.com/sunblaze-ucb/verina) at commit `66b3ce5`,
without its benchmark markers.

## License

Apache-2.0
