<p align="center">
  <img src="docs/assets/banner.png" alt="leanassay: run broken implementations against your Lean theorems" width="880">
</p>

<p align="center"><strong>Do your Lean theorems pin down your implementation?</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leanassay/tags"><img src="https://img.shields.io/github/v/tag/conao3/lean-leanassay" alt="Latest tag"></a>
  <a href="https://github.com/conao3/lean-leanassay/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leanassay/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/lean-leanassay" alt="License: Apache-2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.37.1-blue" alt="Lean v4.37.1"></a>
  <a href="https://github.com/conao3/lean-leanassay/stargazers"><img src="https://img.shields.io/github/stars/conao3/lean-leanassay?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#quick-start">Quick start</a> |
  <a href="#key-capabilities">Capabilities</a> |
  <a href="#documentation">Docs</a> |
  <a href="#development">Development</a> |
  <a href="#license">License</a>
</p>

# leanassay

A passing proof says nothing about your code if a broken implementation satisfies the same theorems. `leanassay` mutates your Lean 4 functions in small ways (`#assay f`), tests every theorem about `f` against each mutant, and reports any broken version that still satisfies all theorems while changing output on valid inputs. Because it decides statements on concrete inputs, it even works on theorems still marked `sorry`.

## Quick start

Add `leanassay` (Lean 4.37.1) to `lakefile.toml`:

```toml
[[require]]
name = "leanassay"
git = "https://github.com/conao3/lean-leanassay"
rev = "v0.4.0"
```

Create a dedicated audit file and run `#assay` on the functions you want to check:

```lean
import Leanassay
import MyProject.Progress

#assay proved.step
```

Running `lake build --wfail` prints the mutation matrix and flags specification holes with the exact counterexample input:

```text
theorems, run on the original functions:
  T1 ended_accepts_nothing: 3/3 all inputs satisfy the hypotheses
  T2 only_begin_leaves_created.1: 1/9 all inputs satisfy the hypotheses
  ...

mutant                                                        T1  T2  T3  T4  T5  T6  T7   verdict
step := fun _ _ => none                                       ok  ?   ?   ok  ok  ?   ✗    killed
step: 19:3: add | .begun, .begin => some .begun               ok  ok  ok  ok  ok  ok  ok   HOLE

19 mutants: 17 killed, 2 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
warning: hole: `step: 19:3: add | .begun, .begin => some .begun` satisfies every theorem but changes the output on an input that satisfies the hypotheses of begun_never_returns_to_created: k := proved.ProgressKind.begin
```

Full sample outputs across 3 modules of [lsp-touchstone](https://github.com/conao3/rust-lsp-touchstone) live in [`LeanassayTest/`](LeanassayTest).

## Key capabilities

- **Automated mutation testing (`#assay`)**: Generates whole-function replacements and body edits (operators, literals, `if` branches, match arms, missing catch-all cases), re-elaborates dependent definitions, and reports `killed`, `HOLE`, `equivalent`, `untested`, or `timeout`.
- **Kernel-checked witness proofs (`#assay_witness`)**: Prove `Leanassay.Witness spec implementation mutant` with built-in `assay_holds` and `assay_refute` tactics (no random generator required) to certify that a spec rejects a broken version.
- **Zero-boilerplate generators & `DecidableEq`**: Automatically derives `Arbitrary`, `Shrinkable`, `Repr`, and `DecidableEq` for audited types, including size-shrinking generators and structural equality for recursive and nested inductive types.
- **CI-ready diagnostics**: Combine `lake build --wfail` with `assay.failOnHole` to fail builds on specification holes, vacuous hypotheses, or zero-kill tautologies.

## Documentation

- [Reference guide](docs/reference.md): Full `#assay` mechanics, `#assay_witness` tactics, all 11 `assay.*` options, executable limits, and the `Examples/` catalog.

## Development

```sh
nix develop -c make check                  # format, dep parity, lint, build, leankeel audit, tests
nix develop -c scripts/update-expected.sh  # update expected outputs in LeanassayTest/
nix build                                  # build and test in Nix sandbox
```

## License

[Apache-2.0](LICENSE)
