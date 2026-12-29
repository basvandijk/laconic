// A small client for the PocketIC server, a local Internet Computer for tests
// (https://github.com/dfinity/pocketic). It speaks the server's REST API with Node's own fetch.
// The messages of the management canister are encoded by @icp-sdk/core.
import { spawn } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { request } from 'node:http';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { gzipSync } from 'node:zlib';
import { IDL } from '@icp-sdk/core/candid';
import { Principal } from '@icp-sdk/core/principal';

export { IDL, Principal };
const sleep = ms => new Promise(resolve => setTimeout(resolve, ms));
const base64 = bytes => Buffer.from(bytes).toString('base64');
// A copy with a buffer of its own: @icp-sdk/core decodes from the start of a view's buffer.
const bytesOf = text => new Uint8Array(Buffer.from(text, 'base64'));
const management = Principal.fromText('aaaaa-aa');
/** A call was rejected, or its method trapped. */
export class CallError extends Error {
  constructor({ reject_code, reject_message, error_code, certified }) {
    super(`${error_code}: ${reject_message}`);
    Object.assign(this, { rejectCode: reject_code, rejectMessage: reject_message, errorCode: error_code, certified });
  }
}

/** Starts a server process; stops when the returned object is closed. */
export async function startServer({ binary = process.env.POCKET_IC_BIN || 'pocket-ic', showLogs = false } = {}) {
  const directory = mkdtempSync(join(tmpdir(), 'pocket-ic-')), portFile = join(directory, 'server.port');
  // Without requests it stops after --ttl seconds, also if its tests have crashed. Those of the documentation
  // compile canisters between their requests, which takes minutes on a new machine.
  const server = spawn(binary, ['--port-file', portFile, '--ttl', '600'], { stdio: ['ignore', 'ignore', 'pipe'] });
  let errors = '', failure;
  server.on('error', error => { failure = error; });
  server.stderr.on('data', data => { errors = (errors + data).slice(-20000); if (showLogs) process.stderr.write(data); });
  /** What the server says about itself when it has failed. Then it does not react to SIGTERM. */
  const panic = () => errors.match(/^thread .* panicked at .*(\n.*)?/m)?.[0];
  const close = () => { server.kill(panic() ? 'SIGKILL' : 'SIGTERM'); rmSync(directory, { recursive: true, force: true }); };
  let port;
  for (let i = 0; !port; i++) {
    if (failure || server.exitCode !== null || i > 1000) {
      close();
      throw new Error(failure ? `PocketIC did not start (${failure.message}). Put pocket-ic in the PATH, or its place in POCKET_IC_BIN; nix develop does it, and tests/node/run.mjs installs it`
        : `PocketIC did not start:\n${errors}`);
    }
    await sleep(10);
    try { const text = readFileSync(portFile, 'utf8'); if (text.endsWith('\n')) port = Number(text); } catch { /* not yet */ }
  }
  return { url: `http://127.0.0.1:${port}`, errors: () => errors, panic, close };
}

const subnet = { state_config: 'New', dts_flag: 'Enabled', instruction_config: 'Production', cost_schedule: 'Normal' };

export class PocketIc {
  static async create(server, { applicationSubnets = 1, nns = false, withKeys = false, config } = {}) {
    const pic = new PocketIc();
    pic.url = server.url;
    pic.panic = server.panic;
    const created = await pic.request('POST', '/instances', { subnet_config_set: { nns: nns ? subnet : undefined,
      // Canisters get the keys of the Internet Identity subnet on the others as well.
      ii: withKeys ? subnet : undefined,
      system: [], cloud_engine: [], verified_application: [], application: Array(applicationSubnets).fill(subnet) }, ...config });
    if (created.Error) throw new Error(created.Error.message);
    pic.instance = `/instances/${created.Created.instance_id}`;
    pic.topology = created.Created.topology;
    return pic;
  }

  async request(method, path, body) {
    const options = { method, headers: { 'content-type': 'application/json' }, body: body === undefined ? undefined
      : JSON.stringify(body, (_, value) => typeof value === 'bigint' ? JSON.rawJSON(value.toString()) : value) };
    let status, text;
    const ask = async (path, options) => { const response = await fetch(this.url + path, options); status = response.status; text = await response.text(); };
    const wait = async () => {
      const panic = this.panic();
      if (panic) throw new Error(`PocketIC ${method} ${path}: ${panic}`);
      await sleep(5);
    };
    await ask(path, options);
    // The server is at another request.
    while (status === 409) { await wait(); await ask(path, options); }
    if (status === 202) {
      // This one takes long. Its result has an address, where nothing is found until it is there.
      const { state_label, op_id } = JSON.parse(text);
      do { await wait(); await ask(`/read_graph/${state_label}/${encodeURIComponent(op_id)}`); } while (status === 404);
    }
    if (status !== 200 && status !== 201) throw new Error(`PocketIC ${method} ${path}: HTTP ${status} ${text}`);
    return text ? JSON.parse(text, (_, value, context) => typeof value === 'number' && !Number.isSafeInteger(value) && /^-?\d+$/.test(context.source) ? BigInt(context.source) : value) : null;
  }
  post(path, body = {}) { return this.request('POST', this.instance + path, body); }

  #call(path, { canister, method, arg, sender = Principal.anonymous(), effective = { CanisterId: base64(canister.toUint8Array()) }, senderInfo }) {
    return this.post(path, { sender_info: senderInfo && { info: base64(senderInfo.info), signer: base64(senderInfo.signer.toUint8Array()) }, sender: base64(sender.toUint8Array()), canister_id: base64(canister.toUint8Array()), method, payload: base64(arg), effective_principal: effective });
  }
  static #ok(result) { if (result.Err) throw new CallError(result.Err); return result.Ok; }
  async query(canister, method, arg = empty, options = {}) {
    return bytesOf(PocketIc.#ok(await this.#call('/read/query', { canister, method, arg, ...options })));
  }
  async submit(canister, method, arg = empty, options = {}) {
    return PocketIc.#ok(await this.#call('/update/submit_ingress_message', { canister, method, arg, ...options }));
  }
  async await(call) { return bytesOf(PocketIc.#ok(await this.post('/update/await_ingress_message', call))); }
  async status(call) {
    const result = await this.post('/read/ingress_status', { raw_message_id: call });
    return result === null ? null : bytesOf(PocketIc.#ok(result));
  }
  async update(canister, method, arg = empty, options = {}) { return this.await(await this.submit(canister, method, arg, options)); }

  tick() { return this.post('/update/tick'); }
  async time() { return BigInt((await this.request('GET', this.instance + '/read/get_time')).nanos_since_epoch); }
  async advance(ns) { return this.post('/update/set_time', { nanos_since_epoch: await this.time() + BigInt(ns) }); }
  async cycles(canister) { return BigInt((await this.post('/read/get_cycles', { canister_id: base64(canister.toUint8Array()) })).cycles); }
  /** The HTTP requests that canisters have made and that nobody has answered yet. */
  httpRequests() { return this.request('GET', this.instance + '/read/get_canister_http'); }
  answerHttpRequest({ subnet_id, request_id }, response) {
    return this.post('/update/mock_canister_http', { subnet_id, request_id, additional_responses: [], response: httpReply(response) });
  }
  /** Answers a flexible request, with a response from each node. */
  answerFlexibleHttpRequest({ subnet_id, request_id }, responses) {
    return this.post('/update/mock_flexible_canister_http', { subnet_id, request_id, responses: responses.map(httpReply) });
  }
  async stableMemory(canister) { return bytesOf((await this.post('/read/get_stable_memory', { canister_id: base64(canister.toUint8Array()) })).blob); }

  /** Starts an HTTP gateway, as there is one between browsers and canisters. From now on time passes by
   * itself. Gives a function that sends an HTTP request to a canister. */
  async gateway() {
    await this.post('/auto_progress', { artificial_delay_ms: null });
    const { Created, Error: error } = await this.request('POST', '/http_gateway', { ip_addr: null, port: null,
      forward_to: { PocketIcInstance: Number(this.instance.split('/')[2]) }, domains: null, https_config: null, domain_custom_provider_local_file: null });
    if (error) throw new Error(error.message);
    return (canister, path, { method = 'GET', headers = {}, body = '' } = {}) => new Promise((resolve, reject) => {
      const sent = request({ host: '127.0.0.1', port: Created.port, path, method, headers: { ...headers, host: `${canister.toText()}.localhost:${Created.port}`, 'content-length': Buffer.byteLength(body) } }, response => {
        const chunks = [];
        response.on('data', chunk => chunks.push(chunk));
        response.on('end', () => resolve({ status: response.statusCode, headers: response.headers, body: Buffer.concat(chunks).toString('utf8') }));
      });
      sent.on('error', reject);
      sent.end(body);
    });
  }

  /** A call to the management canister. */
  async manage(method, argType, arg, resultType, options = {}) {
    const reply = await this.update(management, method, new Uint8Array(IDL.encode([argType], [arg])), { effective: 'None', ...options });
    return resultType ? IDL.decode([resultType], reply)[0] : undefined;
  }
  async createCanister({ cycles = 1_000_000_000_000_000n, settings, effective } = {}) {
    const { canister_id } = await this.manage('provisional_create_canister_with_cycles', IDL.Record({ settings: IDL.Opt(Settings), amount: IDL.Opt(IDL.Nat), specified_id: IDL.Opt(IDL.Principal) }),
      { settings: settings ? [{ ...noSettings, ...settings }] : [], amount: [cycles], specified_id: [] }, IDL.Record({ canister_id: IDL.Principal }), effective ? { effective } : {});
    return canister_id;
  }
  async install(canister, wasm, { arg = empty, mode = { install: null } } = {}) {
    const module = wasm.length > 1_900_000 ? gzipSync(wasm) : wasm;
    await this.manage('install_code', InstallCode, { mode, canister_id: canister, wasm_module: module, arg, sender_canister_version: [] }, null,
      { effective: { CanisterId: base64(canister.toUint8Array()) } });
  }
  upgrade(canister, wasm, { arg, options } = {}) { return this.install(canister, wasm, { arg, mode: { upgrade: options ? [options] : [] } }); }
  async logs(canister) {
    const reply = await this.query(management, 'fetch_canister_logs', new Uint8Array(IDL.encode([IDL.Record({ canister_id: IDL.Principal })], [{ canister_id: canister }])),
      { effective: { CanisterId: base64(canister.toUint8Array()) } });
    const { canister_log_records } = IDL.decode([IDL.Record({ canister_log_records: IDL.Vec(IDL.Record({ idx: IDL.Nat64, timestamp_nanos: IDL.Nat64, content: IDL.Vec(IDL.Nat8) })) })], reply)[0];
    return canister_log_records.map(record => Buffer.from(record.content).toString('utf8'));
  }
}
const httpReply = ({ status = 200, headers = [], body = '' }) =>
  ({ CanisterHttpReply: { status, headers: headers.map(([name, value]) => ({ name, value })), body: base64(Buffer.from(body)) } });
const empty = new Uint8Array();
const Settings = IDL.Record({ controllers: IDL.Opt(IDL.Vec(IDL.Principal)), freezing_threshold: IDL.Opt(IDL.Nat),
  wasm_memory_limit: IDL.Opt(IDL.Nat), wasm_memory_threshold: IDL.Opt(IDL.Nat),
  environment_variables: IDL.Opt(IDL.Vec(IDL.Record({ name: IDL.Text, value: IDL.Text }))) });
const noSettings = { controllers: [], freezing_threshold: [], wasm_memory_limit: [], wasm_memory_threshold: [], environment_variables: [] };
const Persistence = IDL.Variant({ keep: IDL.Null, replace: IDL.Null });
const InstallCode = IDL.Record({ mode: IDL.Variant({ install: IDL.Null, reinstall: IDL.Null,
  upgrade: IDL.Opt(IDL.Record({ skip_pre_upgrade: IDL.Opt(IDL.Bool), wasm_memory_persistence: IDL.Opt(Persistence) })) }),
canister_id: IDL.Principal, wasm_module: IDL.Vec(IDL.Nat8), arg: IDL.Vec(IDL.Nat8), sender_canister_version: IDL.Opt(IDL.Nat64) });
