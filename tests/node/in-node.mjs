// Runs a canister in Node, without the limits of a replica: node in-node.mjs main.wasm
// The canister has 64-bit addresses. Of the System API there is only what such a test needs.
// It reads calls, { method, argument }, and answers each with { reply } or { trap }. Bytes are in base64.
import { readFileSync } from 'node:fs';
import { createInterface } from 'node:readline';

let argument = Buffer.from('DIDL\0\0'), reply, stable = new Uint8Array();
const bytes = (address, size) => new Uint8Array(exports.memory.buffer, Number(address), Number(size));
const system = {
  msg_arg_data_size: () => BigInt(argument.length),
  msg_arg_data_copy: (to, from, size) => bytes(to, size).set(argument.subarray(Number(from), Number(from + size))),
  msg_reply_data_append: (address, size) => reply.push(Buffer.from(bytes(address, size))),
  msg_reply() {}, debug_print() {}, time: () => 0n, stable64_size: () => BigInt(stable.length / 65536),
  stable64_grow(pages) {
    const old = stable;
    stable = new Uint8Array(old.length + Number(pages) * 65536);
    stable.set(old);
    return BigInt(old.length / 65536);
  },
  // A read may go beyond the end. Then the bytes from there on stay as they are.
  stable64_read: (to, from, size) => bytes(to, size).set(stable.subarray(Number(from), Number(from + size))),
  stable64_write: (to, from, size) => stable.set(bytes(from, size), Number(to)),
  trap(address, size) { throw new Error(Buffer.from(bytes(address, size)).toString()); },
};
const module = new WebAssembly.Module(readFileSync(process.argv[2]));
const ic0 = Object.fromEntries(WebAssembly.Module.imports(module).map(({ name }) =>
  [name, system[name] ?? (() => { throw new Error(`the System API of this script has no ${name}`); })]));
const { exports } = new WebAssembly.Instance(module, { ic0 });
exports.canister_init();

const execute = ({ method, argument: text }) => {
  [argument, reply] = [Buffer.from(text, 'base64'), []];
  try { (exports[`canister_update ${method}`] ?? exports[`canister_query ${method}`])(); }
  catch (error) { return { trap: error.message }; }
  return { reply: Buffer.concat(reply).toString('base64') };
};
for await (const line of createInterface({ input: process.stdin })) console.log(JSON.stringify(execute(JSON.parse(line))));
