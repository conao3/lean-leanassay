# CI execution time

## One measured opportunity

Cache Lake build outputs for an exact input match in the make check job.
With Leanassay and Examples built, fresh test elaboration took 160.951731 s
and immediate reuse of all test artifacts took 0.146163 s on this VM.
The gross opportunity per matching run is **160.805568 execution seconds**
before cache transfer and validation. The first pass shared CPU with probes.
This is a local comparison, not a hosted-runner prediction. No queue time
is included. See baseline.json for the raw measurements.

Key by runner architecture, toolchain, dependency pins, Lake configuration
and all library, example and test inputs. Preserve the independent Nix check.
Validate a restored build against a clean run before enabling reuse, since
assays inspect source text. A changed input should force a fresh run.

## Workflow review

.github/workflows/ci.yml installs Nix and runs make check then nix build.
There is no explicit build cache step or concurrency group. Cancel superseded
PR runs only if desired. Without overlap data the credited saving is zero.
The job has a 60 minute timeout and no single-job flag. Make shares its
build prerequisite. The Nix derivation in flake.nix lines 51-94 repeats
build and test in a sandbox with a rewritten dependency path, providing
packaging coverage. No savings credited for removing it. Nix was unavailable
locally. No workflow or actions.lock change in this stage. Adding a cache
action later would require updating the action lock.
