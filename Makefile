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

audit:
	@status=0; grep -nE '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$$)' Assay.lean $$(find Assay Examples AssayTest -name '*.lean') || status=$$?; test "$$status" -eq 1

check: format-check audit test
