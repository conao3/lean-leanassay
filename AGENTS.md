# AGENTS.md

leanassay: the `#assay` command, which runs broken versions of Lean functions against the
theorems about them.

## Layout

- `Leanassay/Runtime.lean`: the values a check returns, the `Leanassay.assumed` hypothesis axiom, the loops that run a check (random or exhaustive), and the thread that isolates a run from its caller.
- `Leanassay/Sample.lean`: low-priority `DecidableEq (Except ε α)`, boundary generators for `Char` and fixed-width unsigned types (definitions, not instances), instances for `Fin n`, and generator components for recursive types.
- `Leanassay/Check.lean`: a theorem as clauses, and a clause as a generated, evaluated check.
- `Leanassay/DecEq.lean`: decidable equality for nested inductive types.
- `Leanassay/Refute.lean`: the `assay_refute` and `assay_holds` tactics.
- `Leanassay/Witness.lean`: `Witness` and the `#assay_witness` command.
- `Leanassay/Collect.lean`: the theorems about the audited functions, the instances their types need, and the exchange of plausible's instances for the boundary generators.
- `Leanassay/Source.lean`: the source of a declaration, and elaborating an edited copy under a new name.
- `Leanassay/Mutant.lean`: the ways a function is broken.
- `Leanassay/Command.lean`: `#assay` and its report.
- `Examples/`: audited code (`LspTouchstone/`, `LspTouchstoneFixed/`, `Forms/`, `Verina/`).
- `LeanassayTest/`: `#guard_msgs` over the full report of each example, plus unit, generator, error, and diagnostic tests.
- `leankeel.toml` and `Leanassay/leankeel.toml`: two-tier Leankeel proof-hygiene configurations.
- `scripts/`: `update-expected.sh` / `update-expected.py` (`#guard_msgs` expectation updater) and `check-deps.py` (`plausible` revision parity check).
- `docs/`: documentation assets (`docs/assets/banner.png`).

## Conventions

- Lean 4.35.0 (`lean-toolchain`), plausible `v4.35.0`.
- A run must be reproducible: the seed is fixed, the number of inputs is fixed by the options, and the
  report does not depend on timing. `assay.timeout` only stops runs that don't terminate, and a run it
  stops reports no counts.
- When the report changes on purpose, rewrite the expected outputs with
  `nix develop -c scripts/update-expected.sh` and read the diff.

## Verification

- `nix develop -c make check`: runs `format-check` (`treefmt --ci`), `check-deps` (`flake.lock` vs `lake-manifest.json` revision parity for `plausible`), `lint` (`shellcheck`, Python AST syntax check, `actionlint`), `lake build Leanassay Examples`, `audit` (two-tier `leankeel` proof-hygiene check), and `lake test`.
  - Tier 1 (`leankeel.toml`) checks `Examples/`, `Leanassay.lean`, and every file under `Leanassay/` except `Leanassay/Runtime.lean` and `Leanassay/Check.lean`, rejecting `sorry`, custom axioms, non-standard axioms, `unsafe`, `@[extern]`, and `@[implemented_by]`.
  - Tier 2 (`Leanassay/leankeel.toml`) checks `Leanassay/Runtime.lean` (which declares `Leanassay.assumed`), `Leanassay/Check.lean` (which evaluates checks via `unsafe def evalSummaryImpl` and `@[implemented_by]`), and the non-`#assay` tests in `LeanassayTest/`, rejecting `sorry`, `@[extern]`, and axiom dependencies outside the allowlist (`propext`, `Classical.choice`, `Quot.sound`, `Leanassay.assumed`).
- `nix build`: builds `Leanassay` and `Examples` and runs `lake test` inside the Nix sandbox (without running `leankeel`, `treefmt`, or lint tools).
