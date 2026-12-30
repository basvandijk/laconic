// The code that the guide has for clients, in the chapter "Certified answers", which uses DFINITY's library.
// It reads questions, { name, arguments, proof }, and answers each with { value } or { error }: what the function of this name gives.
// If there is a proof, { certificate, witness, canisterId, rootKey }, it is verified, and the first argument is the tree that comes of it.
import { mkdirSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { Principal } from '@icp-sdk/core/principal';

const file = path => new URL(`../../${path}`, import.meta.url);
const chapter = readFileSync(file('docs/guide.md'), 'utf8').split(/^## /m).find(chapter => chapter.startsWith('Certified answers'));
const code = [...chapter.matchAll(/^```js\n([^]*?)^```$/gm)].map(match => match[1]).filter(code => code.includes('export'));
// Next to the packages, so that Node.js finds them. Several tests can do this at the same time, so the file gets its name when it is complete.
const build = file('tests/node/build/'), own = new URL(`client-${process.pid}.mjs`, build);
mkdirSync(build, { recursive: true });
writeFileSync(own, code.join('\n'));
renameSync(own, new URL('client.mjs', build));
const { verify, ...functions } = await import(new URL('client.mjs', build));
/** What is between two labels, as the guide shows it: with the contents at each. */
const entries = (...range) => functions.entriesBetween(...range).map(([label, tree]) => [label, functions.lookup(tree, [])]);
/** The tree itself, as the library has read it. */
const tree = tree => tree;

// JSON has no bytes and no large numbers. A `Buffer` is what Node.js has for bytes, while a web page only has `Uint8Array`s.
const bytes = text => new Uint8Array(Buffer.from(text, 'base64'));
const read = (_, value) => value?.bytes !== undefined ? bytes(value.bytes) :
  value?.buffer !== undefined ? Buffer.from(value.buffer, 'base64') :
  value?.principal !== undefined ? Principal.fromUint8Array(bytes(value.principal)) :
  value?.number !== undefined ? BigInt(value.number) : value;
const write = (_, value) => value instanceof Uint8Array ? { bytes: Buffer.from(value).toString('base64') } :
  typeof value === 'bigint' ? { number: `${value}` } : value;
for await (const line of createInterface({ input: process.stdin })) {
  const { name, arguments: values, proof } = JSON.parse(line, read);
  let answer;
  try {
    const proved = proof ? [await verify(proof, { ...proof, canisterId: Principal.fromUint8Array(proof.canisterId) })] : [];
    answer = { value: { ...functions, entries, tree }[name](...proved, ...values) ?? null };
  } catch (error) { answer = { error: `${error}` }; }
  console.log(JSON.stringify(answer, write));
}
