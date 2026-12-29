{
  description = "Laconic: an Internet Computer Canister Development Kit for Lean 4";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in
    {
      packages = forAllSystems (pkgs: {
        # A local replica for the tests. nixpkgs does not package it.
        pocket-ic = pkgs.callPackage ./nix/pocket-ic.nix { };
      });

      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = [
            pkgs.nodejs_24
            pkgs.elan
            self.packages.${pkgs.stdenv.hostPlatform.system}.pocket-ic
            # For the website.
            pkgs.mdbook
          ];
          # To compile doc-gen4, Lean loads libraries that Lake has linked without all of their symbols, which `bindnow` does not allow.
          hardeningDisable = [ "bindnow" ];
          POCKET_IC_BIN = pkgs.lib.getExe self.packages.${pkgs.stdenv.hostPlatform.system}.pocket-ic;
        };
      });
    };
}
