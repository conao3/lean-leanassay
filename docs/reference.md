# leanassay Reference

## What `#assay` Checks

For `#assay f g ...`:

1. **Collect theorems**: Finds theorems in the modules of `f`, `g`, ... whose statements mention them or a caller (`#assay f g ... using t1 t2 ...` selects explicit theorems from any module). Unfolds top-level proposition definitions in the audited modules, splits conjuncts into table columns, replaces precondition proofs with `Leanassay.assumed`, and checks `structure ... : Prop` field by field.
2. **Check baseline**: Runs every column on the original functions. Non-executable or failing columns warn and show `?` for mutants; columns with zero satisfying inputs warn as possibly vacuous.
3. **Generate mutants**:
   - Whole replacements: `default`, each constructor of the result type (and `some c` for nullary constructors), returning an argument unchanged, `xs.take 1`, `xs.reverse`.
   - Body edits: swapping comparison/arithmetic/boolean operators, shifting numeric literals by 1, swapping `take`/`drop` or `min`/`max`, swapping operands of `++`, `-`, `/`, `%`, `^`, returning another match arm's result, inserting a missing constructor arm before a catch-all, and swapping `if` branches.
4. **Elaborate**: Elaborates each mutant alongside definitions between it and the theorems (including `mutual` blocks). Type errors count as `stillborn`; references to an original definition count as `unwired`; internal failures count as `error`.
5. **Evaluate**: Runs every column on each mutant. Cells show `✗` (falsified), `.` (held on enough valid inputs), `?` (too few valid inputs or non-executable), or `-` (independent column).

A mutant is a **`HOLE`** when every dependent column holds and the mutant returns a different value than the original on a hypothesis-satisfying input. Outputs are compared via `DecidableEq` (including low-priority `DecidableEq (Except ε α)` and auto-generated instances for nested inductive types). Mutants with incomparable outputs that pass all columns are reported as `untested`.

With `lake build --wfail`, warnings for holes, timeouts, unwired/error mutants, non-executable columns, vacuous hypotheses, unconstrained functions, and zero-kill columns turn `#assay` into a CI gate.

## Sampling and Generators

Inputs are drawn deterministically from `assay.seed` (or exhaustively when all binders are nullary enums with product <= `assay.enumLimit`). `Char`, `UInt8`..`UInt64`, and `BitVec n` use boundary-aware generators at low priority so user-declared `Arbitrary` instances win. Recursive and nested inductive types automatically shrink size across recursive fields (`sqrt(size)` for container-nested fields like `children : List Node`), avoiding infinite recursion.

## Proving Mutant Rejection (`#assay_witness`)

`#assay_witness name : spec, implementation, mutant` declares `Leanassay.Witness spec implementation mutant` with projections `name.holds : spec implementation` and `name.differs : ¬ spec mutant`:

```lean
import Leanassay

def step (n : Nat) : Option Nat := some (n + 1)
def stuck (n : Nat) : Option Nat := some n
def alwaysSteps (f : Nat → Option Nat) := ∀ n, f n = some (n + 1)

#assay_witness allInputs : alwaysSteps, step, stuck
```

Built-in tactics:
- `assay_refute`: Instantiates binders with small closed terms in a fixed order (up to `assay.witnessTries`) until the kernel evaluates `spec mutant` to false.
- `assay_holds`: Unfolds definitions and runs `simp`, `omega`, and `grind`.

Custom proofs can be supplied with `:= ⟨holds, differs⟩` or `:= ⟨step_correct, by assay_refute⟩`. The command rejects axiom dependencies outside `propext`, `Classical.choice`, and `Quot.sound`.

## Options

| Option | Default | Meaning |
|---|---|---|
| `assay.samples` | 1000 | random inputs per column |
| `assay.maxSamples` | 30000 | cap on random attempts when few inputs satisfy hypotheses |
| `assay.minSatisfied` | 20 | minimum hypothesis-satisfying inputs before a cell counts as passing |
| `assay.enumLimit` | 4096 | maximum inputs tried exhaustively (and per enumerated quantifier) |
| `assay.maxSize` | 30 | size bound passed to generators |
| `assay.seed` | 0 | random seed |
| `assay.timeout` | 30000 | milliseconds per mutant and per baseline column |
| `assay.witnessTries` | 512 | instances `assay_refute` tries before giving up |
| `assay.failOnHole` | false | report holes as errors so `lake build` fails |
| `assay.warnOnUntested` | false | warn on `untested` mutants |
| `assay.verbose` | false | include `equivalent` and `stillborn` mutants in the table |

## Limits

- Only executable statements run (`Decidable` instances, boolean/propositional connectives, constructor-guarded `∃`/`∀`, list-membership `∃`/`∀`, finite enum/`Fin n` quantifiers up to `assay.enumLimit`). Noncomputable definitions (such as reals) are reported as not executable.
- Polymorphic `Type` binders are instantiated to `Int` at universe `0`.
- Random sampling shows no counterexample was found among tried inputs; `equivalent` means identical outputs on all tried inputs.
- Function-valued outputs cannot be compared via `DecidableEq` (`untested` unless another comparable output appears).
- `assay.timeout` abandons the worker thread at the deadline (excluding elaboration time); Lean cannot forcibly kill a running thread, and stack overflows terminate the process.

## Examples Catalog

- `Examples/LspTouchstone/` and `Examples/LspTouchstoneFixed/`: Real-world audit before and after closing specification holes.
- `Examples/Forms/`: Focused regression cases (`Precond`, `PropDef`, `PropStruct`, `Split/`, `ExceptResult`, `Unsigned`, `FiniteGuards`, `Quantifiers`, `Shapes`, `Recursive`, `SamplerOverrides`, `Prefixed`, `Uncompared`, `Untestable`, `ZeroKill`, `Diagnostics`, `GeneratorPriority`, `Nested`).
- `Examples/Verina/A35.lean`: `verina_advanced_35` from VERINA.
