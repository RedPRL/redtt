{
  description = "redtt: The redtt proof assistant";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/b1b875982b17dabde9b4a37f3e229e74913e6db3";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        op = pkgs.ocamlPackages;
        pkg = op.buildDunePackage {
          pname = "redtt";
          version = "0.0";
          src = ./.;
          nativeBuildInputs = [ op.menhir ];
          propagatedBuildInputs = [
            op.cmdliner
            op.uuseg
            op.uutf
            op.lwt
            op.menhirLib
            op.ezjsonm
            op.ezgzip
          ];
        };
      in
      {
        packages.default = pkg;
        devShells.default = pkgs.mkShell {
          inputsFrom = [ pkg ];
        };
      }
    );
}
