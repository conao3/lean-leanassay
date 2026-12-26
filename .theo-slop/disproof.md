# Stage 2 independent review

Auditor commit `15c64cd9a1b840a0755a3095fbce6bb6b4295091`

**2 survived, 2 disproved, 1 vetoed.** Totals include the three audit IDs and one candidate each from 10wh.md and ci-wins.md. The audit IDs alone split 1 survived, 1 disproved and 1 vetoed. Lean, Lake and Nix were unavailable. Checks used source inspection, a polling schedule model, UTF-8 prefix counts and arithmetic on the supplied timings. No fresh Lean execution or hosted timing is claimed.

Victim-Sleep Veto Rule applies to any attempt to shorten or remove the adaptive IO.sleep, spin victim or isolation budgets. None was proposed, so this adds no separate finding. GeneratorPriority.lean:55,75 checks instance stability across a second assay. Keep both checks. Preserve the entire public snapshot.

## A1 (survived) - Late worker results can change a verdict

Leanassay/Runtime.lean:73-81 checks the clock only before launch and on unfinished polls. With a 17 ms deadline, legal polls at 0, 1, 3, 6, 10, 15 and 21 ms accept both a 16 ms completion and an 18 ms completion. Only the latter must stop. A worker still running at 21 ms stops correctly. This control-flow counterexample needs no assumption about typical scheduling.

runAll and runRandom check before each input but can return immediately after the last one or a counterexample. Check.lean:389-390,496-508 sends both through isolated. Command.lean:641-673 can then accept late exhaustive equality or a kill. Timeout.lean uses zero and Isolation.lean:78-89 tests success, error and divergence, missing finite late completion.

Check completion inside the worker. Preserve timely results observed late, error propagation and Summary.stopped with no counts on timeout. Keep the polling sleep and all deliberate nontermination tests.

## A2 (disproved) - Existing reports distinguish bytes from character columns

LeanassayTest/Unit.lean:58-63 alone misses the distinction. The suggested prefix does have 12 characters and 17 bytes. But Examples/Forms/Diagnostics.lean:101 has two multibyte angle brackets before +. Counting its prefix gives column 28 by character and 32 by byte.

LeanassayTest/Diagnostics.lean:242,261 requires 101:28 in two guarded reports. Recursive.lean:25 also expects 34:39 after multibyte brackets. The labels pass through Mutant.lean:117-119,198 and Command.lean:625. A byte-column implementation already fails the suite.

Skip the redundant guard. No production defect established.

## A3 (vetoed) - Both helpers are public

Whole-word git grep across Lean files finds only Runtime.lean:52 and Command.lean:154. Check.lean:372 generates showBinder calls and Command.lean:569 uses dependentsOfMany. Neither replaces the public calling convention of the corresponding helper.

Leanassay.lean imports both modules and api-surface.before.txt lists both names. showValue prints just the value and dependentsOf accepts a single Name. Local usage cannot rule out downstream imports.

Retain both names, types and behavior without deprecation.

## 10wh (survived) - Reuse one FileMap for repeated labels only

Mutant.lean:117-119 rebuilds the map from the entire text. Lines 157, 183, 198, 206, 215, 217 and 228 repeatedly use the same source within editMutants and armMutants. Command.lean:625 consumes these labels. The alternative uses the identical toPosition and column increment on an immutable map.

Recomputing all ten paired ratios from 10wh.md gives minimum 162.616x, second smallest 173.798x and median 194.548x. The reuse batch includes map construction and the probe checks array equality. Even the minimum clears 1.5x for 200 positions on 200000 bytes. Fixed order, shared load and synthetic size limit inference.

Scope reuse to one source traversal including arms. Preserve SourceFile, posOf, editMutants and armMutants signatures and exact guarded labels. No suite or CI speedup claimed.

## CI-cache (disproved) - No verified CI saving

baseline.json compares 36 test modules built in 160.951731240 s against zero in 0.146162830 s. The other four passes rebuild only three modules. The 160.805568410 s difference measures local reuse with concurrent probes on the first pass. It excludes restore and save costs, hit rate and clean versus restored report parity.

.github/workflows/ci.yml runs make check and nix build. Makefile shares build across test and audit. flake.nix:51-94 rewrites the dependency to a sandbox path and tests packaging independently. Source.lean reads source files, so artifact reuse needs validation. There is no measured overlap for cancellation.

Credit zero CI seconds. Keep both checks and the existing workflow and lock.
