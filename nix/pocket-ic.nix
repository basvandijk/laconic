# The PocketIC server, from the hash-pinned binaries of its GitHub release.
{ lib, stdenv, fetchurl, autoPatchelfHook, gzip }:

let
  version = "16.1.0";
  binaries = {
    x86_64-linux = { name = "x86_64-linux"; hash = "sha256:131219d90dcf9bf6f3ed8ee02d8f55504ea24a6db382f5680675b7bd6b7ed3bf"; };
    aarch64-linux = { name = "arm64-linux"; hash = "sha256:83e16ef92cafab5a0b155b8db868c28191b92915e4fba04c76544cca09081ab1"; };
    x86_64-darwin = { name = "x86_64-darwin"; hash = "sha256:af9ad2d781530a43556ef2d1c8f93db99a2425c6cabdc78520f61922399ed530"; };
    aarch64-darwin = { name = "arm64-darwin"; hash = "sha256:9ae843fbb7ae6c6eb30137671c8629a80ef53b3a3652eb85b344847ac39f9fcd"; };
  };
  binary = binaries.${stdenv.hostPlatform.system} or (throw "PocketIC has no release for ${stdenv.hostPlatform.system}");
in
stdenv.mkDerivation {
  pname = "pocket-ic";
  inherit version;

  src = fetchurl {
    url = "https://github.com/dfinity/pocketic/releases/download/${version}/pocket-ic-${binary.name}.gz";
    inherit (binary) hash;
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
    platforms = builtins.attrNames binaries;
  };
}
