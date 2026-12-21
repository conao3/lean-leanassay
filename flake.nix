{
  description = "leanassay: check whether Lean theorems pin down an implementation, by running broken implementations against them";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix.url = "github:numtide/treefmt-nix";
    leankeel = {
      url = "github:conao3/rust-leankeel/a5815bf6a1432902444e14514e26b9421ea0a1f0";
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
              export HOME=$TMPDIR
              cp -r ${inputs.plausible} $TMPDIR/plausible
              chmod -R u+w $TMPDIR/plausible
              sed -i 's|^git = .*|path = "'$TMPDIR'/plausible"|; /^rev = /d' lakefile.toml
              lake build Leanassay Examples
              lake test
            '';
            installPhase = ''
              mkdir -p $out
              cp -r Leanassay.lean Leanassay lakefile.toml lean-toolchain $out/
              cp -r .lake/build $out/build
            '';
          };

          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              pkgs.lean4
              inputs.leankeel.packages.${system}.default
              config.treefmt.build.wrapper
            ];
          };
        };
    };
}
