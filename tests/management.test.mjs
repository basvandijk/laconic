import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createHash, createPublicKey, verify } from 'node:crypto';
import { canister, failure, IDL, Principal, replica, user } from './replica.mjs';

const program = await canister('Management');
const ic = await replica({ withKeys: true });
const c = await ic.deploy(program);

/** A Wasm module that does nothing, with a custom section. */
const section = (name, content) => {
  const text = Buffer.from(name), body = Buffer.concat([Buffer.from([text.length]), text, Buffer.from(content)]);
  return Buffer.concat([Buffer.from([0, body.length]), body]);
};
const wasm = new Uint8Array(Buffer.concat([Buffer.from([0, 0x61, 0x73, 0x6d, 1, 0, 0, 0]), section('icp:public hello', 'world')]));
const sha256 = bytes => new Uint8Array(createHash('sha256').update(bytes).digest());
const upgrade = { upgrade: [] }, none = { sender_canister_version: [] };
const settings = changes => ({ controllers: [], compute_allocation: [], memory_allocation: [], freezing_threshold: [], reserved_cycles_limit: [],
  minimum_incoming_canister_call_cycles: [], log_visibility: [], log_memory_limit: [], snapshot_visibility: [], status_visibility: [],
  wasm_memory_limit: [], wasm_memory_threshold: [], environment_variables: [], ...changes });

test('a canister makes a canister with cycles, and pays for it', async () => {
  const before = await c.cycles();
  const id = await c.spawn(wasm);
  const spent = before - await c.cycles(), child = await ic.cycles(id);
  assert(child > 990_000_000_000n && child <= 1_000_000_000_000n, `the child has ${child}`);
  // A canister costs 500 billion cycles.
  assert(spent > 1_500_000_000_000n && spent < 1_520_000_000_000n, `it cost ${spent}`);
});

test('settings, and what a canister is told of another', async () => {
  const variables = [{ name: 'A', value: '1' }, { name: 'B', value: 'two' }];
  const id = await c.create([settings({ controllers: [[c.id, user(1)]], freezing_threshold: [1000n], environment_variables: [variables],
    log_visibility: [{ allowed_viewers: [user(2)] }] })], 2_000_000_000_000n);
  await c.install({ mode: { install: null }, canister_id: id, wasm_module: wasm, arg: new Uint8Array(), ...none });
  const status = await c.status({ canister_id: id });
  assert.deepEqual(status.status, { running: null });
  assert.deepEqual(status.module_hash, [sha256(wasm)]);
  assert.deepEqual(status.settings.controllers.map(String).sort(), [c.id, user(1)].map(String).sort());
  assert.equal(status.settings.freezing_threshold, 1000n);
  assert.deepEqual(status.settings.environment_variables, variables);
  assert.deepEqual(status.settings.log_visibility, { allowed_viewers: [user(2)] });
  assert.equal(status.memory_metrics.custom_sections_size > 0n, true);

  await c.change({ canister_id: id, settings: settings({ freezing_threshold: [2000n], environment_variables: [[]] }), ...none });
  const changed = await c.status({ canister_id: id });
  assert.equal(changed.settings.freezing_threshold, 2000n);
  assert.deepEqual(changed.settings.environment_variables, []);
  assert.deepEqual(changed.settings.log_visibility, { allowed_viewers: [user(2)] });

  const cycles = await ic.cycles(id);
  await c.deposit({ canister_id: id }, 5_000_000_000n);
  await c.topUp({ canister_id: id, amount: 1_000_000_000n });
  const more = await ic.cycles(id) - cycles;
  assert(more > 5_900_000_000n && more <= 6_000_000_000n, `there are ${more} more`);

  const info = await c.info({ canister_id: id, num_requested_changes: [10n] });
  assert.deepEqual(info.recent_changes.map(change => Object.keys(change.details)[0]), ['creation', 'code_deployment']);
  assert.deepEqual(info.recent_changes[1].details.code_deployment.module_hash, sha256(wasm));
  assert.deepEqual(info.module_hash, [sha256(wasm)]);
  assert.equal(info.recent_changes[0].origin.from_canister.canister_id.toText(), c.id.toText());

  await c.stop({ canister_id: id });
  assert.deepEqual((await c.status({ canister_id: id })).status, { stopped: null });
  await c.start({ canister_id: id });
  await c.uninstall({ canister_id: id, ...none });
  assert.deepEqual((await c.status({ canister_id: id })).module_hash, []);
  await c.stop({ canister_id: id });
  await c.delete({ canister_id: id });
  await assert.rejects(c.status({ canister_id: id }), failure(/not found/));
});

test('a program in chunks', async () => {
  const id = await c.create([], 2_000_000_000_000n);
  const parts = [wasm.slice(0, 20), wasm.slice(20)];
  for (const chunk of parts) assert.deepEqual(await c.upload({ canister_id: id, chunk }), { hash: sha256(chunk) });
  assert.deepEqual(new Set((await c.chunks({ canister_id: id })).map(({ hash }) => Buffer.from(hash).toString('hex'))), new Set(parts.map(p => Buffer.from(sha256(p)).toString('hex'))));
  await c.installChunks({ mode: { install: null }, target_canister: id, store_canister: [], chunk_hashes_list: parts.map(p => ({ hash: sha256(p) })),
    wasm_module_hash: sha256(wasm), arg: new Uint8Array(), ...none });
  assert.deepEqual((await c.status({ canister_id: id })).module_hash, [sha256(wasm)]);
  await c.clearChunks({ canister_id: id });
  assert.deepEqual(await c.chunks({ canister_id: id }), []);
});

test('snapshots', async () => {
  const id = await c.create([], 5_000_000_000_000n);
  await c.install({ mode: { install: null }, canister_id: id, wasm_module: wasm, arg: new Uint8Array(), ...none });
  await c.stop({ canister_id: id });
  const snapshot = await c.takeSnapshot({ canister_id: id, replace_snapshot: [], uninstall_code: [], ...none });
  assert.deepEqual((await c.snapshots({ canister_id: id })).map(s => s.id), [snapshot.id]);
  const read = await c.snapshotMetadata({ canister_id: id, snapshot_id: snapshot.id });
  assert.equal(read.wasm_module_size, BigInt(wasm.length));
  const { chunk } = await c.snapshotData({ canister_id: id, snapshot_id: snapshot.id, kind: { wasm_module: { offset: 0n, size: BigInt(wasm.length) } } });
  assert.deepEqual(chunk, wasm);
  await c.uninstall({ canister_id: id, ...none });
  await c.loadSnapshot({ canister_id: id, snapshot_id: snapshot.id, ...none });
  assert.deepEqual((await c.status({ canister_id: id })).module_hash, [sha256(wasm)]);
  await c.deleteSnapshot({ canister_id: id, snapshot_id: snapshot.id });
  assert.deepEqual(await c.snapshots({ canister_id: id }), []);
});

test('logs, metadata and metrics', async () => {
  const other = await ic.deploy(await canister('Timers'));
  await ic.manage('update_settings', IDL.Record({ canister_id: IDL.Principal, settings: IDL.Record({ controllers: IDL.Opt(IDL.Vec(IDL.Principal)) }) }),
    { canister_id: other.id, settings: { controllers: [[c.id]] } }, null, { effective: { CanisterId: Buffer.from(other.id.toUint8Array()).toString('base64') } });
  const { value } = await c.metadata({ canister_id: other.id, name: 'candid:service' });
  assert.equal(Buffer.from(value).toString(), other.program.did);
  assert.deepEqual((await c.logs({ canister_id: other.id, filter: [] })).canister_log_records, []);
  await c.metrics({ canister_id: other.id });
  assert.deepEqual((await c.statusInQuery({ canister_id: other.id })).settings.controllers.map(String), [c.id.toText()]);
});

test('the subnet, and random bytes', async () => {
  const subnet = ic.topology.subnet_configs, id = Object.keys(subnet).find(id => subnet[id].subnet_kind === 'Application');
  assert((await c.subnet({ subnet_id: Principal.fromText(id) })).replica_version.length > 0);
  assert((await c.subnetNumbers({ subnet_id: Principal.fromText(id) })).num_canisters >= 1n);
  const [first, second] = [await c.randomness(), await c.randomness()];
  assert.equal(first.length, 32);
  assert.notDeepEqual(first, second);
});

/** The request that a canister is waiting for. */
const outcall = async () => {
  for (let i = 0; i < 20; i++) { const [request] = await ic.httpRequests(); if (request) return request; await ic.tick(); }
  throw new Error('no request was made');
};

test('a request over HTTP, whose response a method of the canister transforms', async () => {
  const call = await c.submit.fetch('https://example.com/');
  const request = await outcall();
  assert.equal(request.url, 'https://example.com/');
  assert.equal(request.max_response_bytes, 2000);
  await ic.answerHttpRequest(request, { status: 201, headers: [['date', 'today']], body: 'Hello' });
  const response = await call.result();
  assert.deepEqual(response, { status: 201n, headers: [], body: new Uint8Array(Buffer.from('Hello!')) });
});

test('a response to a canister that has been upgraded does no harm', async () => {
  const c = await ic.deploy(program);
  const old = await c.submit.fetch('https://old.example/'), oldRequest = await outcall();
  await c.upgrade();
  const other = await c.submit.fetch('https://new.example/');
  let requests = [];
  while (requests.length < 2) { await ic.tick(); requests = await ic.httpRequests(); }
  await ic.answerHttpRequest(oldRequest, { body: 'old' });
  await assert.rejects(old.result(), failure(/does not know/));
  assert.equal(await c.getAnswers(), 0n);
  await ic.answerHttpRequest(requests.find(r => r.url === 'https://new.example/'), { body: 'new' });
  assert.deepEqual((await other.result()).body, new Uint8Array(Buffer.from('new!')));
  assert.equal(await c.getAnswers(), 1n);
});

test('a response to a canister whose state is again that of a snapshot does no harm', async () => {
  const c = await ic.deploy(program);
  const manage = (method, fields, arg, result) => ic.manage(method, IDL.Record(fields), arg, result, { effective: { CanisterId: Buffer.from(c.id.toUint8Array()).toString('base64') } });
  const first = await c.submit.fetch('https://first.example/');
  await ic.answerHttpRequest(await outcall(), { body: 'first' });
  await first.result();
  const { id } = await manage('take_canister_snapshot', { canister_id: IDL.Principal, replace_snapshot: IDL.Opt(IDL.Vec(IDL.Nat8)) }, { canister_id: c.id, replace_snapshot: [] }, IDL.Record({ id: IDL.Vec(IDL.Nat8) }));
  const old = await c.submit.fetch('https://old.example/'), oldRequest = await outcall();
  await manage('load_canister_snapshot', { canister_id: IDL.Principal, snapshot_id: IDL.Vec(IDL.Nat8) }, { canister_id: c.id, snapshot_id: id });
  const other = await c.submit.fetch('https://new.example/');
  let requests = [];
  while (requests.length < 2) { await ic.tick(); requests = await ic.httpRequests(); }
  await ic.answerHttpRequest(oldRequest, { body: 'old' });
  await assert.rejects(old.result(), failure(/does not know/));
  await ic.answerHttpRequest(requests.find(r => r.url === 'https://new.example/'), { body: 'new' });
  assert.deepEqual((await other.result()).body, new Uint8Array(Buffer.from('new!')));
  assert.equal(await c.getAnswers(), 2n);
});

test('what a request costs, and one that cannot be made', async () => {
  const args = { url: 'https://example.com/', max_response_bytes: [1000n], method: { get: null }, headers: [], body: [], transform: [], is_replicated: [], pricing_version: [2] };
  const costs = [];
  for (const seconds of [60n, 5n]) {
    const call = await c.submit.request(args, seconds);
    const request = await outcall();
    await ic.answerHttpRequest(request, { body: 'x' });
    const [response, cost] = await call.result();
    assert.equal(response.Ok.status, 200n);
    costs.push(cost);
  }
  // What the request could have taken, and did not, came back.
  for (const cost of costs) assert(cost > 1_000_000n && cost < 200_000_000n, `it cost ${cost}`);
  const [refused] = await c.request({ ...args, max_response_bytes: [2_000_001n] }, 60n);
  assert.match(refused.Err, /max_response_bytes/);
});

test('a request for which each node gives its own response', async () => {
  const call = await c.submit.flexible({ url: 'https://example.com/', max_response_bytes: [1000n], method: { get: null }, headers: [], body: [], transform: [], replication: [] });
  const request = await outcall();
  assert.deepEqual(request.replication, { Flexible: { total_requests: 13, min_responses: 9, max_responses: 13 } });
  const bodies = Array.from({ length: 13 }, (_, i) => `node ${i}`);
  await ic.answerFlexibleHttpRequest(request, bodies.map(body => ({ body })));
  assert.deepEqual((await call.result()).ok.map(response => Buffer.from(response.body).toString()), bodies);
});

test('threshold keys', async () => {
  const message = Buffer.from('a message');
  const [ecdsaKey, ecdsaSignature] = await c.signEcdsa('key_1', sha256(message));
  const spki = (prefix, key) => createPublicKey({ key: Buffer.concat([Buffer.from(prefix, 'hex'), key]), format: 'der', type: 'spki' });
  assert(verify('sha256', message, { key: spki('3036301006072a8648ce3d020106052b8104000a032200', ecdsaKey), dsaEncoding: 'ieee-p1363' }, ecdsaSignature));
  const [ed25519Key, ed25519Signature] = await c.signSchnorr({ ed25519: null }, 'key_1', message);
  assert(verify(null, message, spki('302a300506032b6570032100', ed25519Key), ed25519Signature));
  const [bip340Key, bip340Signature] = await c.signSchnorr({ bip340secp256k1: null }, 'key_1', message);
  assert.deepEqual([bip340Key.length, bip340Signature.length], [33, 64]);
  await assert.rejects(c.signEcdsa('no such key', sha256(message)), failure(/no such key/));
  // The generator of the group for the transport key, for which the private key is 1.
  const transport = Buffer.from('97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb', 'hex');
  const [publicKey, encryptedKey] = await c.deriveKey('key_1', Buffer.from('input'), transport);
  assert.deepEqual([publicKey.length, encryptedKey.length], [96, 192]);
});
