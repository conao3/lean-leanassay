# Run the targets inside the dev shell: `nix develop -c make check`.

.PHONY: build test format format-check audit check

build:
	lake build Leanassay Examples

test: build
	lake test

format:
	treefmt

format-check:
	treefmt --ci

audit: build
	leankeel --output text source check-source --config leankeel.toml --paths Examples Leanassay.lean $$(find Leanassay -name '*.lean' ! -name 'Runtime.lean' ! -name 'Check.lean' | sort)
	leankeel --output text source check-source --config Leanassay/leankeel.toml --paths Leanassay/Runtime.lean Leanassay/Check.lean

check: format-check build audit test
