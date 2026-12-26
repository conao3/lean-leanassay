# Stage 1 evidence

## A1. A worker finishing late can return counts

Runtime.lean checks the clock only while the task is unfinished. A worker
can finish after the deadline during a polling interval. The next poll
then takes the result directly. Both input loops check time before an
input, so the last input can cross the deadline without another check.

Run this probe with `lake env lean --run /tmp/Deadline.lean`.

```lean
import Leanassay
open Leanassay
def main : IO Unit := do
  for _ in [0:10] do
    let start ← IO.monoMsNow
    let deadline := start + 17
    let s ← isolated deadline fun _ => do
      while (← IO.monoMsNow) < deadline + 1 do pure ()
      return {held := 1}
    IO.println s!"{(← IO.monoMsNow) - start} {s.held} {s.timedOut}"
```

Elapsed milliseconds were 22, 22, 32, 22, 21, 22, 35, 22, 21, 22.
Every worker waited until at least 18 ms and returned one held input.
Every caller accepted it against a 17 ms limit. The expected stopped
summary has zero held inputs. Stage 2 should distinguish a late completion
from a late observation of a timely completion. The adaptive polling
sleep serves a purpose. No victim delay or polling sleep is marked for removal.

## A2. The multibyte column guards miss a byte-count regression

Unit.lean checks file start and the next line's start. Both reset the column.
The prefix `def f := "漢😀` contains 12 code points and 17 UTF-8 bytes.
Check the following position for column 13 versus byte column 18.

## A3. Two public helpers have no in-tree callers

The grep in audit.json finds only the declarations of showValue and
dependentsOf. These may support downstream callers. No deletion proposed
without an API review.

## Test review

No duplicate test recommended for removal. In GeneratorPriority.lean
the two frameInstances expectations bracket another assay and check
instance stability. Isolation.lean exercises nontermination deliberately.
Timeout.lean uses a zero deadline, which skips the in-flight race in A1.
See baseline.json for execution coverage and 10wh.md for the measured
position-formatting candidate.
