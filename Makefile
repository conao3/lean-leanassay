# Run the targets inside the dev shell: `nix develop -c make check`.

.PHONY: build test format format-check audit check

build:
	lake build Assay Examples

test: build
	lake test

format:
	treefmt

format-check:
	treefmt --ci

audit: build
	leankeel --output text source check-source --config leankeel.toml --paths Examples Assay.lean $$(find Assay -name '*.lean' ! -name 'Runtime.lean' ! -name 'Check.lean' | sort)
	leankeel --output text source check-source --config Assay/leankeel.toml --paths Assay/Runtime.lean Assay/Check.lean

check: format-check build audit test
