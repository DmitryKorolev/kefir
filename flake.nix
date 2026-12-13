{
  # Build environment for kefir's Arena entry. The compiler comes
  # from rust-toolchain.toml, the same pin rustup enforces for development, so
  # the two cannot drift; rust-overlay supplies the official release binaries.
  description = "kefir build environment";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { nixpkgs, rust-overlay, ... }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forEach = f: nixpkgs.lib.genAttrs systems (system: f (import nixpkgs {
        inherit system;
        overlays = [ rust-overlay.overlays.default ];
      }));
    in {
      devShells = forEach (pkgs: {
        default = pkgs.mkShell {
          packages = [
            # `extensions` replaces the file's component list, so it repeats
            # clippy and rustfmt; llvm-tools supplies the llvm-profdata that
            # matches this compiler's LLVM.
            ((pkgs.rust-bin.fromRustupToolchainFile ./rust-toolchain.toml).override {
              extensions = [ "clippy" "rustfmt" "llvm-tools-preview" ];
            })
          ];
        };
      });
    };
}
