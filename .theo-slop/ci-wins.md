# CI execution time

## One measured opportunity

CI runs `nix develop -c make check` followed by `nix build`.
The Makefile test target invokes `lake test`. The package builds Leanassay
and Examples and runs the same suite in a separate sandbox (flake.nix lines
88-94). Make already shares the build prerequisite within one invocation.

For CI, run `nix develop -c make format-check check-deps lint audit` and keep
`nix build` with doCheck enabled. Keep local make check intact. This trades
the dev-shell test pass for coverage by the package pass alone. The package
uses a path dependency while the shell uses the pinned Git checkout, so retain
check-deps and verify parity. The audit target still needs the shell build.

Estimated saving per clean job is **183.411 execution seconds** for one
avoided test compilation (range 167.874 to 202.949). This is the
VM median of ten fresh test builds with dependencies, library and Examples
already built, matching the shell test step. See baseline.json. A separate
unchanged Lake replay took 0.147 s and was excluded. Nix was unavailable.
These are native VM estimates, excluding runner queue time, setup and any
unmeasured GitHub runner differences.

## Other checks

ci.yml sets timeout-minutes to 60 and has no single-job build flag.
There is no explicit build cache or concurrency group. PR-scoped cancellation
could drop superseded runs, but overlap rates and cache transfer costs are
unknown. No additional seconds credited. No action references change in
the measured proposal, so actions.lock requires no update.
