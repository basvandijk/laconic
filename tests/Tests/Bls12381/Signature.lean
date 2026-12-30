/-
Signatures of subnets: the pairing and signatures that others have made, laws, tried with random keys, and signatures with a mistake.
-/
import Tests.Bls12381.Curve
import Tests.Bls12381.Noble

namespace Tests.Bls12381
open IC IC.Bls12381

/-! ## The pairing -/

/-- The product of the pairings, with points instead of lines. -/
private def pair (pairs : List (G1 × G2)) : Fp12 := pairing (pairs.map fun (P, Q) => (P, G2.lines Q))

/-- An element of `Fp12` from the coefficients of `1`, `w`, `w²` and so on. -/
private def ofCoefficients (cs : List (Nat × Nat)) : Fp12 :=
  let c (i : Nat) : Fp2 := ⟨⟨cs[i]!.1⟩, ⟨cs[i]!.2⟩⟩
  ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩

/-- The pairing of the two generators in the draft "Pairing-Friendly Curves" of the IETF, Appendix B. The draft has the coefficients for `1`, `w²`, `w⁴`,
and then those for `w`, `w³`, `w⁵`. This is the pairing without the third power. -/
private def ofGenerators : Fp12 := ofCoefficients [
  (0x11619b45f61edfe3b47a15fac19442526ff489dcda25e59121d9931438907dfd448299a87dde3a649bdba96e84d54558,
    0x153ce14a76a53e205ba8f275ef1137c56a566f638b52d34ba3bf3bf22f277d70f76316218c0dfd583a394b8448d2be7f),
  (0x01ecfcf31c86257ab00b4709c33f1c9c4e007659dd5ffc4a735192167ce197058cfb4c94225e7f1b6c26ad9ba68f63bc,
    0x08890726743a1f94a8193a166800b7787744a8ad8e2f9365db76863e894b7a11d83f90d873567e9d645ccf725b32d26f),
  (0x095668fb4a02fe930ed44767834c915b283b1c6ca98c047bd4c272e9ac3f3ba6ff0b05a93e59c71fba77bce995f04692,
    0x16deedaa683124fe7260085184d88f7d036b86f53bb5b7f1fc5e248814782065413e7d958d17960109ea006b2afdeb5f),
  (0x0e61c752414ca5dfd258e9606bac08daec29b3e2c57062669556954fb227d3f1260eedf25446a086b0844bcd43646c10,
    0x0fe63f185f56dd29150fc498bbeea78969e7e783043620db33f75a05a0a2ce5c442beaff9da195ff15164c00ab66bdde),
  (0x09c92cf02f3cd3d2f9d34bc44eee0dd50314ed44ca5d30ce6a9ec0539be7a86b121edc61839ccc908c4bdde256cd6048,
    0x111061f398efc2a97ff825b04d21089e24fd8b93a47e41e60eae7e9b2a38d54fa4dedced0811c34ce528781ab9e929c7),
  (0x10900338a92ed0b47af211636f7cfdec717b7ee43900eee9b5fc24f0000c5874d4801372db478987691c566a8c474978,
    0x1454814f3085f0e6602247671bc408bbce2007201536818c901dbd4d2095dd86c1ec8b888e59611f60a301af7776be3d)]

private def power (a : Fp12) (n : Nat) : Fp12 := if n == 0 then 1 else ladder n Fp12.square (· * a) a
private def e : Fp12 := pair [(G1.generator, G2.generator)]

#guard e == ofGenerators * ofGenerators * ofGenerators
#guard !(e == 1) && power e r == 1
#guard
  let (a, b, coefficients) := Noble.pairing
  pair [(G1.generator.mul a, G2.generator.mul b)] == ofCoefficients coefficients && power e (a * b % r) == ofCoefficients coefficients
#guard pair [] == 1

def pairings : Gen (Option String) := do
  let (a, b, c, d) := (← below r, ← below r, ← below r, ← below r)
  let (P, Q, P', Q') := (G1.generator.mul a, G2.generator.mul b, G1.generator.mul c, G2.generator.mul d)
  let one := pair [(P, Q)]
  unless one == power e (a * b % r) do return "the pairing of multiples"
  unless pair [(P + P', Q)] == one * pair [(P', Q)] && pair [(P, Q + Q')] == one * pair [(P, Q')] do return "the pairing of a sum"
  unless pair [(P, Q), (P', Q')] == one * pair [(P', Q')] do return "the pairings of two pairs"
  unless pair [(P, Q), (-P, Q)] == 1 && pair [(-P, Q)] == pair [(P, -Q)] && pair [(-P, Q)] == one.conj do return "the pairing of a negative"
  unless pair [(.infinity, Q)] == 1 && pair [(P, Q), (.infinity, Q')] == one do return "the pairing of infinity"
  -- `a * b + c * d - (a * b + c * d) = 0`
  unless pair [(P, Q), (P', Q'), (-G1.generator.mul ((a * b + c * d) % r), G2.generator)] == 1 do return "the pairings of three pairs"
  return none

/-! ## Signatures -/

/-- Signatures that others have made: public keys, messages and signatures. -/
def signatures : List (ByteArray × ByteArray × ByteArray) := Noble.signatures ++ [
  -- Round 1000 of drand's network quicknet. The message is the SHA-256 hash of `00000000000003e8`.
  (hex! "83cf0f2896adee7eb8b5f01fcad3912212c437e0073e911fb90022d3e760183c8c4b450b6a0a6c3ac6a5776a2d1064510d1fec758c921cc22b0e17e63aaf4bcb5ed66304de9cf809bd274ca73bab4af5a6e9c76a4bc09e76eae8991ef5ece45a",
    hex! "f652498d092acd949bad74e40683bf3824fb817980504a0c7e6722cfc5a9c0a3",
    hex! "b44679b9a59af2ec876b1a6b1ad52ea9b1615fc3982b19576350f93447cb1125e342b73a8dd2bacbe47e4b6b63ed5e39"),
  -- Three in the tests of the Rust crate ic-verify-bls-signature. The first was made with the implementation of the Internet Computer. The last is
  -- by the root subnet of the mainnet.
  (hex! "87033f48fd8f327ff5d164e85af31433c6a8c73fc5a65bad5d472127205c73c5168a45e862f5af6d0da5676df45d0a5f1293a530d5498f812a34a280f6bef869e4ca9b7c275554456d8770733d72ac4006777382fa541873fe002adb12184268",
    hex! "e751fdb69185002b13c8d2954c7d0c39546402ecdde9c2a9a2c624293535a5ca2f560a582f705580448fbe1ccdc0e86af3ba4c487a7f73bc9c312556",
    hex! "98733cc2b312d5787cd4dba6ea0e19a1f1850b9e8c6d5112f12e12db8e7413a4ecb4096c23730566c67d9b2694e4e179"),
  (hex! "9933e1f89e8a3c4d7fdcccdbd518089e2bd4d8180a261f18d9c247a52768ebce98dc7328a39814a8f911086a1dd50cbe015e2a53b7bf78b55288893daa15c346640e8831d72a12bdedd979d28470c34823b8d1c3f4795d9c3984a247132e94fe",
    hex! "0d69632d73746174652d726f6f74b294b418b11ebe5dd7dd1dcb099e4e0372b9a42aef7a7a37fb4f25667d705ea9",
    hex! "89a2be21b5fa8ac9fab1527e041327ce899d7da971436a1f2165393947b4d942365bfe5488710e61a619ba48388a21b1"),
  (hex! "814c0e6ec71fab583b08bd81373c255c3c371b2e84863c98a4f1e08b74235d14fb5d9c0cd546d9685f913a0c0b2cc5341583bf4b4392e467db96d65b9bb4cb717112f8472e0d5a4d14505ffd7484b01291091c5f87b98883463f98091a0baaae",
    hex! "0d69632d73746174652d726f6f74e6c01e909b4923345ce5970962bcfe3004bfd8474a21dae28f50692502f46d90",
    hex! "ace9fcdd9bc977e05d6328f889dc4e7c99114c737a494653cb27a1f55c06f4555e0f160980af5ead098acc195010b2f7")]
#guard signatures.length == 14 && signatures.all fun (key, message, signature) => verify key message signature

-- This one is in the tests of that crate too, made with the implementation of the Internet Computer. There is only one right signature.
#guard sign 0x6f3977f6051e184b2c412daa1b5c0115ef7ab347cac8d808ffa2c26bd0658243 (hex! "50484522ad8aede64ec7f86b9273b7ed3940481acf93cdd40a2b77f2be2734a14012b2492b6363b12adaeaf055c573e4611b085d2e0fe2153d72453a95eaebf350ac3ba6a26ba0bc79f4c0bf5664dfdf5865f69f7fc6b58ba7d068e8") ==
  hex! "8f7ad830632657f7b3eae17fd4c3d9ff5c13365eea8d33fd0a1a6d8fbebc5152e066bb0ad61ab64e8a8541c8e3f96de9"

-- Infinity is refused, as a key and as a signature.
#guard
  let infinity (size : Nat) : ByteArray := ⟨#[0xc0] ++ .replicate (size - 1) 0⟩
  !verify (infinity 96) .empty (infinity 48) && !verify (publicKey 1) .empty (infinity 48) && !verify (infinity 96) .empty (sign 1 .empty)

/-- A signature is right for one key and one message, and no other one is. -/
def signing : Gen (Option String) := do
  let secret := (← below (r - 1)) + 1
  let message ← anyBytes (← below 200)
  let (key, signature) := (publicKey secret, sign secret message)
  let others := signatures.toArray
  let made := (key, message, signature)
  for (key, message, signature) in [made, ← pick others] do
    unless verify key message signature do return s!"a signature of {message} with {key}"
    if verify key (message.push 0) signature || verify key (⟨#[0]⟩ ++ message) signature then return s!"another message than {message}"
    if verify (publicKey (secret % (r - 1) + 1)) message signature then return s!"another key than {key}"
    let some S := G1.decompress? signature | return s!"the encoding of a signature: {signature}"
    for wrong in [-S, S + S, S + G1.generator] do
      if verify key message (compressG1 wrong) then return s!"another signature than {signature}"
    -- These have the same pairings, so it is only the check of the group that refuses them.
    let q ← pick g1.divisors.toArray
    if verify key message (compressG1 (S + (← anyPointOfOrder g1 q))) then return s!"a signature with a point of order {q} added to it: {signature}"
  return none

/-- With any bit changed, nothing fits any more. -/
def damagedSignatures : IO Unit := do
  let some (key, message, signature) := signatures.getLast? | throw (.userError "there are no signatures")
  let bits (bytes : ByteArray) := List.range (8 * bytes.size)
  if let some bit := firstWrong (bits signature) fun bit => !verify key message (flip signature bit) then throw (.userError s!"bit {bit} of the signature")
  if let some bit := firstWrong (bits key) fun bit => !verify (flip key bit) message signature then throw (.userError s!"bit {bit} of the key")
  if let some bit := firstWrong (bits message) fun bit => !verify key (flip message bit) signature then throw (.userError s!"bit {bit} of the message")

end Tests.Bls12381
