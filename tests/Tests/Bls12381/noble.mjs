// Makes Noble.lean with another implementation of these signatures, the npm package @noble/curves:
//   node noble.mjs FOLDER_OF_NOBLE_CURVES > Noble.lean
const { bls12_381: bls } = await import(`${process.argv[2]}/bls12-381.js`);
const { signatures, G1, G2 } = { signatures: bls.shortSignatures, G1: bls.G1.Point, G2: bls.G2.Point };
const hex = bytes => Buffer.from(bytes).toString('hex');
const number = n => '0x' + n.toString(16);
// Just numbers that look random, but are the same each time.
const secret = i => G1.Fn.create(0x1f3c5a79be08d24617935ecbafd0862b4c9e13578adf02466b90e1d3587acf24n * BigInt(i + 1) ** 5n);

console.log(`/-
What another implementation gives, version 2.5.2 of the npm package @noble/curves. \`noble.mjs\` has made this file.
-/
import IC.Principal

namespace Tests.Bls12381.Noble
open IC

/-- Public keys, messages and signatures. The sizes of the messages are where they take one more block of SHA-256, which first gets 64 zeros, and some others. -/
def signatures : List (ByteArray × ByteArray × ByteArray) := [`);
const sizes = [0, 1, 8, 9, 17, 72, 73, 136, 137, 1000];
console.log(sizes.map((size, i) => {
  const message = Uint8Array.from({ length: size }, (_, k) => k * k + 7 * i & 255);
  const key = G1.Fn.toBytes(secret(i)), hash = signatures.hash(message);
  const signature = signatures.sign(hash, key), publicKey = signatures.getPublicKey(key);
  if (!signatures.verify(signature, hash, publicKey)) throw new Error('noble does not accept its own signature');
  return `  (hex! "${publicKey.toHex()}",\n    hex! "${hex(message)}",\n    hex! "${signature.toHex()}")`;
}).join(',\n') + ']');

const [a, b] = [secret(100), secret(200)];
const e = bls.pairing(G1.BASE.multiply(a), G2.BASE.multiply(b));
// noble has polynomials in w of degree 1, whose coefficients are polynomials in w² of degree 2.
const coefficients = [0, 1, 2].flatMap(i => [e.c0, e.c1].map(c => c[`c${i}`]));
console.log(`
/-- Two numbers \`a\` and \`b\`, and the pairing of \`a * G1.generator\` and \`b * G2.generator\`: the coefficients for \`1\`, \`w\`, \`w²\` and so on. -/
def pairing : Nat × Nat × List (Nat × Nat) := (${number(a)},
  ${number(b)}, [
${coefficients.map(c => `    (${number(c.c0)},\n      ${number(c.c1)})`).join(',\n')}])

end Tests.Bls12381.Noble`);
