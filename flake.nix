{
  description = "leanassay: check whether Lean theorems pin down an implementation, by running broken implementations against them";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix.url = "github:numtide/treefmt-nix";
    leankeel = {
      url = "github:conao3/rust-leankeel";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    plausible = {
      url = "github:leanprover-community/plausible/v4.35.0";
      flake = false;
    };
  };

  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      imports = [ inputs.treefmt-nix.flakeModule ];

      systems = [
        "x86_64-linux"
        "aarch64-darwin"
      ];

      perSystem =
        {
          pkgs,
          config,
          system,
          ...
        }:
        {
          packages.default = pkgs.stdenv.mkDerivation {
            pname = "leanassay";
            version = "0.4.0";
            src = pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.unions [
                ./lakefile.toml
                ./lean-toolchain
                ./Leanassay.lean
                ./Leanassay
                ./Examples
                ./LeanassayTest
              ];
            };
            nativeBuildInputs = [ pkgs.lean4 ];
            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              cp -r "${inputs.plausible}" "$TMPDIR/plausible"
              chmod -R u+w "$TMPDIR/plausible"
              PLAUSIBLE_DIR="$TMPDIR/plausible" awk '
                BEGIN { q = sprintf("%c", 34) }
                function flush(i, line) {
                  if (!n) return
                  for (i = 1; i <= n; i++) {
                    line = buf[i]
                    if (in_req && is_plausible) {
                      if (line ~ /^git[[:space:]]*=/) {
                        print "path = " q ENVIRON["PLAUSIBLE_DIR"] q
                        continue
                      }
                      if (line ~ /^rev[[:space:]]*=/) continue
                    }
                    print line
                  }
                  n = 0
                  in_req = 0
                  is_plausible = 0
                }
                substr($0, 1, 2) == "[[" {
                  flush()
                  in_req = ($0 == "[[require]]")
                }
                {
                  buf[++n] = $0
                  if (in_req && $0 == ("name = " q "plausible" q)) {
                    is_plausible = 1
                  }
                }
                END { flush() }
              ' lakefile.toml > "$TMPDIR/lakefile.toml"
              mv "$TMPDIR/lakefile.toml" lakefile.toml
              lake build Leanassay Examples
              runHook postBuild
            '';
            doCheck = true;
            checkPhase = ''
              runHook preCheck
              lake test
              runHook postCheck
            '';
            installPhase = ''
              runHook preInstall
              mkdir -p "$out"
              cp -r Leanassay.lean Leanassay lakefile.toml lean-toolchain "$out/"
              cp -r .lake/build "$out/build"
              runHook postInstall
            '';
          };

          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              pkgs.actionlint
              pkgs.lean4
              pkgs.python3
              pkgs.shellcheck
              (inputs.leankeel.packages.${system}.default.overrideAttrs { doCheck = false; })
              config.treefmt.build.wrapper
            ];
          };
        };
    };
}
