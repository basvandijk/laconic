# The PocketIC server, from the binaries of its GitHub release: the same version that `IC.PocketIC` installs elsewhere.
{ lib, stdenv, fetchurl, autoPatchelfHook, gzip }:

let
  inherit (builtins.fromJSON (builtins.readFile ../pocket-ic/release.json)) version url sha256;
  names = { x86_64-linux = "x86_64-linux"; aarch64-linux = "arm64-linux"; x86_64-darwin = "x86_64-darwin"; aarch64-darwin = "arm64-darwin"; };
  name = names.${stdenv.hostPlatform.system} or (throw "PocketIC has no release for ${stdenv.hostPlatform.system}");
in
stdenv.mkDerivation {
  pname = "pocket-ic";
  inherit version;

  src = fetchurl {
    url = "${url}/${version}/pocket-ic-${name}.gz";
    sha256 = sha256.${name};
  };

  nativeBuildInputs = [ gzip ] ++ lib.optional stdenv.hostPlatform.isLinux autoPatchelfHook;
  buildInputs = lib.optional stdenv.hostPlatform.isLinux stdenv.cc.cc.lib;

  dontUnpack = true;
  dontStrip = true;
  installPhase = ''
    runHook preInstall
    mkdir -p $out/bin
    gzip -dc $src > $out/bin/pocket-ic
    chmod +x $out/bin/pocket-ic
    runHook postInstall
  '';

  meta = {
    description = "Local Internet Computer replica for canister tests";
    homepage = "https://github.com/dfinity/pocketic";
    license = lib.licenses.asl20;
    mainProgram = "pocket-ic";
    platforms = builtins.attrNames names;
  };
}
