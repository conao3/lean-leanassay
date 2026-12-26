# Run the targets inside the dev shell: `nix develop -c make check`.

.PHONY: build
build:
	lake build Leanassay Examples

.PHONY: test
test: build
	lake test

.PHONY: format
format:
	treefmt

.PHONY: format-check
format-check:
	treefmt --ci

.PHONY: check-deps
check-deps:
	python3 scripts/check-deps.py

.PHONY: lint
lint:
	shellcheck scripts/*.sh
	python3 -B -c 'import ast, pathlib; [ast.parse(p.read_text(encoding="utf-8"), str(p)) for p in sorted(pathlib.Path("scripts").glob("*.py"))]'
	actionlint

.PHONY: audit
audit: build
	leankeel --output text source check-source --config leankeel.toml --paths Examples Leanassay.lean $$(find Leanassay -name '*.lean' ! -name 'Runtime.lean' ! -name 'Check.lean' | sort)
	leankeel --output text source check-source --config Leanassay/leankeel.toml --paths Leanassay/Runtime.lean Leanassay/Check.lean LeanassayTest/Runtime.lean LeanassayTest/UnsignedGenerators.lean LeanassayTest/ExceptOverride.lean LeanassayTest/Unit.lean LeanassayTest/NestedDecEq.lean LeanassayTest/Refute.lean LeanassayTest/Witness.lean

.PHONY: check
check: format-check check-deps lint build audit test
