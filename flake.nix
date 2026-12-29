{
  description = "Concrete trace investigation development tools";
  inputs.ifrl.url = "github:heartpunk/ifrl/main";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  inputs.rust-overlay.follows = "ifrl/rust-overlay";
  outputs = { nixpkgs, rust-overlay, ifrl, ... }:
    let systems = [ "x86_64-linux" "aarch64-darwin" ];
    in { devShells = nixpkgs.lib.genAttrs systems (system:
      let pkgs = import nixpkgs { inherit system; overlays = [ rust-overlay.overlays.default ]; };
        leanPkgs = import nixpkgs {
          inherit system;
          overlays = [
            (ifrl.inputs.lean4-nix.readToolchainFile {
              toolchain = ./lean-toolchain;
              binary = true;
            })
          ];
        };
      in {
        lean = leanPkgs.mkShell {
          packages = [ leanPkgs.lean leanPkgs.git ];
        };
        default = pkgs.mkShell {
          inputsFrom = [ ifrl.devShells.${system}.default ];
          packages = [ pkgs.python3 pkgs.rust-bin.stable."1.95.0".default pkgs.cmake pkgs.gcc pkgs.pkg-config pkgs.git pkgs.rsync pkgs.binutils pkgs.perl ];
          shellHook = "export LEAN_NUM_THREADS=4";
        };
      }); };
}
