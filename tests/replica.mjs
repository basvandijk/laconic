// What the canister tests have in common: compiling canisters, and calling them in PocketIC by the
// interface in their .did file, which DFINITY's own parser reads and DFINITY's own codec speaks.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { after } from 'node:test';
import { generate } from '@icp-sdk/bindgen/core';
import { compile, output, wasm64 } from './compile.mjs';
import { startServer, PocketIc, CallError, IDL, Principal } from './pocket-ic.mjs';

export { CallError, IDL, Principal };

const built = new Map();
/** Compiles a canister, from `tests/canisters` or `examples`. */
export function canister(name, directory, options = { wasm64 }) {
  const key = options.wasm64 ? `${name}64` : name;
  if (!built.has(key)) built.set(key, compile(name, directory, options).then(files => load(key, files)));
  return built.get(key);
}
/** A canister with 32-bit addresses, and the same one with 64-bit addresses. */
export const both = name => Promise.all([32, 64].map(async bits => {
  const program = await canister(name, undefined, { wasm64: bits === 64 });
  assert.equal(program.addressBits, bits);
  return program;
}));
/** The canister in a directory that `lake exe ic build` has written: { name, wasm, addressBits, did, service, init }. */
export async function load(name, files) {
  const javascript = join(output, 'javascript', name);
  await generate({ didFile: join(files, 'main.did'), outDir: javascript, output: { force: true, actor: { disabled: true }, declarations: { flat: true } } });
  const { idlFactory, init } = await import(pathToFileURL(join(javascript, 'main.did.js')));
  const { link: { addressBits } } = JSON.parse(readFileSync(join(files, 'build-info.json'), 'utf8'));
  return { name, wasm: readFileSync(join(files, 'main.wasm')), addressBits, did: readFileSync(join(files, 'main.did'), 'utf8'),
    service: idlFactory({ IDL }), init: init({ IDL }) };
}

const encode = (types, values) => new Uint8Array(IDL.encode(types, values));
const decode = (types, bytes) => { const values = IDL.decode(types, bytes); return values.length > 1 ? values : values[0]; };

/** A canister that has been installed. It has its methods as functions:
 *   await counter.add(5n)              calls the method, a query as a query
 *   await counter.as(alice).add(5n)    calls it as another user
 *   await counter.submit.add(5n)       sends an update call; `result()` of what this gives waits for its result */
class Installed {
  constructor(pic, id, program) {
    Object.assign(this, { pic, id });
    this.use(program);
  }
  use(program) {
    this.program = program;
    Object.assign(this, this.as(Principal.anonymous()));
  }
  as(sender, options = {}) {
    const methods = {}, submit = {};
    for (const [name, type] of this.program.service._fields) {
      const send = async (...values) => {
        const call = await this.pic.submit(this.id, name, encode(type.argTypes, values), { sender, ...options });
        return { result: async () => decode(type.retTypes, await this.pic.await(call)), status: () => this.pic.status(call) };
      };
      submit[name] = send;
      const isQuery = type.annotations.some(annotation => annotation.includes('query'));
      methods[name] = isQuery ? async (...values) => decode(type.retTypes, await this.pic.query(this.id, name, encode(type.argTypes, values), { sender }))
        : async (...values) => (await send(...values)).result();
    }
    return { ...methods, submit };
  }
  /** Replaces the program, and keeps the state. */
  async upgrade(program = this.program, { args = [], options } = {}) {
    for (let rounds = 0; ; rounds++) {
      try { await this.pic.upgrade(this.id, program.wasm, { arg: encode(program.init, args), options }); break; }
      catch (error) {
        // After an installation with many instructions the canister has to wait for some rounds.
        if (error.errorCode !== 'CanisterInstallCodeRateLimited' || rounds === 1000) throw error;
        await this.pic.tick();
      }
    }
    this.use(program);
  }
  logs() { return this.pic.logs(this.id); }
  cycles() { return this.pic.cycles(this.id); }
}

/** A local Internet Computer for one test file, which ends with it. */
export async function replica(options) {
  const server = await startServer(), pic = await PocketIc.create(server, options);
  after(async () => { await pic.close(); server.close(); });
  return Object.assign(pic, {
    /** Makes a canister. `subnet` is the number of an application subnet. */
    async deploy(program, { args = [], subnet = 0, ...options } = {}) {
      const subnets = Object.entries(pic.topology.subnet_configs).filter(([, { subnet_kind }]) => subnet_kind === 'Application');
      const id = await pic.createCanister({ effective: { SubnetId: Buffer.from(Principal.fromText(subnets[subnet][0]).toUint8Array()).toString('base64') }, ...options });
      await pic.install(id, program.wasm, { arg: encode(program.init, args) });
      return new Installed(pic, id, program);
    },
    async ticks(n) { for (let i = 0; i < n; i++) await pic.tick(); },
    /** The request over HTTP that a canister is waiting for: any, or the one for `url`. */
    async outcall(url) {
      for (let i = 0; i < 20; i++) {
        const request = (await pic.httpRequests()).find(request => !url || request.url === url);
        if (request) return request;
        await pic.tick();
      }
      throw new Error('no request was made');
    },
  });
}

/** Some user. */
export const user = n => Principal.selfAuthenticating(new Uint8Array(32).fill(n));
/** Expects a call to fail with a text that matches. */
export const failure = pattern => error => {
  if (!(error instanceof CallError)) throw error;
  if (!pattern.test(error.message)) throw new Error(`the call failed otherwise: ${error.message}`);
  return true;
};
