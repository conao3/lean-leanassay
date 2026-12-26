# Stage 1 audit

Five findings for independent review. No production or test changes.

## A1 Late completion can contribute counts

`Leanassay/Runtime.lean#L76-L81` (high)

The polling loop tests hasFinished before checking the clock. A task that finishes after the deadline during the polling pause bypasses the timeout return. The probe returned 30 held results out of 30 runs where the worker waited past the deadline. Expect zero. Record completion time inside the worker and reject late summaries even if the next poll sees completion.

Run separately with `lake env lean /tmp/Probe.lean` after building the library.

```lean
import Leanassay
#eval (do
  let mut hits := 0
  for _ in [0:30] do
    let d := (← IO.monoMsNow) + 13
    let s ← Leanassay.isolated d fun _ => do
      while (← IO.monoMsNow) < d + 1 do pure ()
      return {held := 1}
    hits := hits + s.held
  return hits : IO Nat)
```

## A2 Root-qualified declaration rejected as stale

`Leanassay/Source.lean#L110-L130` (medium)

The parsed identifier includes _root_ while the environment name Foo.double omits it. The suffix test rejects the command even in the file currently being elaborated. The probe failed at line 6 with the stale .olean diagnostic. Normalize explicit root qualification before matching and computing the namespace. Expect the same assay as for a definition of Foo.double at top level.

Run separately with `lake env lean /tmp/Probe.lean` after building the library.

```lean
import Leanassay
namespace Outer
def _root_.Foo.double (n : Nat) := n + n
end Outer
theorem Foo.spec (n : Nat) : Foo.double n = n + n := rfl
#assay Foo.double
```

## A3 Empty arms already returned

`Leanassay/Mutant.lean#L158-L159` (low)

Successful findIdx? requires at least one arm. Empty input returns out through the preceding pattern failure. Check empty and singleton arrays. The second early exit cannot fire.

## A4 Combination width check is redundant

`Leanassay/Mutant.lean#L162-L175` (low)

columns has exactly width elements. Starting from the empty tuple, each fold step appends one pattern to every emitted tuple. An empty column leaves no tuples to test. By induction every emitted tuple has size width, including width zero. Preserve the existing.contains check.

## A5 Multibyte test never checks a multibyte column

`LeanassayTest/Unit.lean#L58-L63` (low)

Both assertions target column 1. A column computed from the byte offset since the preceding newline also passes both. Line mapping is still covered. Keep the line checks and assert the position immediately after the emoji before the closing quote. Expect 1:13 for twelve preceding characters, versus 1:18 for byte counting.

## Retained coverage

No whole test identified for deletion. The repeated frameInstances check in
GeneratorPriority surrounds another assay and checks that derivation is idempotent.
The two reports in Isolation exercise continued operation after nontermination.
The sole IO.sleep in Runtime is a bounded polling backoff. No unnecessary sleeps
or victim delays flagged. Public helpers with no internal callers (showValue
and dependentsOf) remain in the API inventory because downstream use is unknown.
