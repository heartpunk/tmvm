{
  description = "Concrete trace investigation development tools";
  inputs.ifrl.url = "git+ssh://git@github.com/heartpunk/ifrl.git?rev=c69a322ec903672a2def1841be661eb6a339c89b";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  inputs.rust-overlay.follows = "ifrl/rust-overlay";
  outputs = { nixpkgs, rust-overlay, ifrl, ... }:
    let systems = [ "x86_64-linux" "aarch64-darwin" ];
    in { devShells = nixpkgs.lib.genAttrs systems (system:
      let pkgs = import nixpkgs { inherit system; overlays = [ rust-overlay.overlays.default ]; };
      in { default = pkgs.mkShell {
        inputsFrom = [ ifrl.devShells.${system}.default ];
        packages = [ pkgs.python3 pkgs.rust-bin.stable."1.95.0".default pkgs.cmake pkgs.gcc pkgs.pkg-config pkgs.git pkgs.rsync pkgs.binutils pkgs.perl ];
        shellHook = "export LEAN_NUM_THREADS=4";
      }; }); };
}
