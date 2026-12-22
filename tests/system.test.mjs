import { test } from 'node:test';
import assert from 'node:assert/strict';
import { canister, failure, Principal, replica, user } from './replica.mjs';

const [program, globalTimer] = await Promise.all([canister('System'), canister('GlobalTimer')]);
const ic = await replica();
const second = 1_000_000_000n;
const make = (options = {}) => ic.deploy(program, { args: ['x', [5n]], ...options });

test('the hooks of installation and upgrade run in their order', async () => {
  const c = await make();
  const init = ['init x (some 5) for a controller', 'second init'];
  assert.deepEqual(await c.getLog(), init);
  await c.upgrade(program, { args: ['y', []] });
  // canister_init does not run in an upgrade, and post_upgrade has the arguments' first part.
  assert.deepEqual(await c.getLog(), [...init, 'pre_upgrade', 'post_upgrade y']);
});

test('heartbeat', async () => {
  const c = await make(), before = await c.getBeats();
  await ic.ticks(5);
  assert(await c.getBeats() >= before + 4n);
});

test('inspect_message decides about messages of users', async () => {
  const c = await make();
  assert.equal(await c.secret(42n), 42n);
  await assert.rejects(c.secret(41n), failure(/CanisterRejectedMessage/));
});

test('low memory', async () => {
  const c = await make({ settings: { wasm_memory_limit: [100n << 20n], wasm_memory_threshold: [60n << 20n] } });
  await c.fill(10n);
  await ic.ticks(2);
  assert(!(await c.getLog()).includes('low'));
  await c.fill(40n);
  await ic.ticks(3);
  assert.equal((await c.getLog()).filter(event => event === 'low').length, 1);
  await assert.rejects(c.fill(80n), failure(/memory/i));
  assert.equal((await c.getLog()).length, 3);
});

test('what a canister knows of itself and its caller', async () => {
  const variables = [{ name: 'ONE', value: '1' }, { name: 'EMPTY', value: '' }];
  const c = await make({ settings: { environment_variables: [variables], controllers: [[Principal.anonymous(), user(1)]] } });
  for (const [info, replicated] of [[await c.queryInfo(), false], [await c.updateInfo(), true]]) {
    assert.equal(info.caller.toText(), '2vxsx-fae');
    assert.equal(info.self.toText(), c.id.toText());
    assert(Object.keys(ic.topology.subnet_configs).includes(info.subnet.toText()));
    assert.equal(info.isController, true);
    assert.equal(info.time > 1_600_000_000_000_000_000n, true);
    assert(info.balance > info.liquid && info.liquid > 0n);
    assert.equal(info.status, 'IC.CanisterStatus.running');
    assert.equal(info.replicated, replicated);
    assert.deepEqual(new Map(info.variables), new Map([['ONE', ['1']], ['EMPTY', ['']]]));
    assert.deepEqual([info.noVariable, info.deadline], [[], []]);
  }
  assert.equal((await c.as(user(2)).queryInfo()).isController, false);
  assert.equal((await c.as(user(1)).queryInfo()).isController, true);
});

test('what a caller has attached to a message', async () => {
  const c = await make(), info = new Uint8Array([1, 2, 3]);
  assert.deepEqual(await c.attached(), [Principal.fromUint8Array(new Uint8Array()), new Uint8Array()]);
  const options = { senderInfo: { info, signer: c.id } };
  assert.deepEqual(await c.as(user(1), options).attached(), [c.id, info]);
});

test("the system's timer, without the library's timers", async () => {
  const c = await ic.deploy(globalTimer), now = await ic.time();
  assert.equal(await c.wakeMe(now + 1000n * second), 0n);
  await ic.ticks(3);
  assert.equal(await c.getRung(), 0n);
  assert.equal(await c.wakeMe(now + 2000n * second), now + 1000n * second);
  await ic.advance(1500n * second);
  await ic.ticks(3);
  assert.equal(await c.getRung(), 0n);
  await ic.advance(600n * second);
  await ic.ticks(3);
  assert.equal(await c.getRung(), 1n);
});

test('guards', async () => {
  const c = await make();
  assert.equal(await c.forController(), 'welcome');
  await assert.rejects(c.as(user(1)).forController(), failure(/only a controller/));
  assert.equal(await c.as(user(1)).forSigned(), 'welcome');
  await assert.rejects(c.forSigned(), failure(/anonymous/));
});

test('a method with an odd name', async () => {
  const c = await make();
  assert.equal(await c['a méthod, "quoted"'](1n), 2n);
});

test('certified data', async () => {
  const c = await make(), data = new Uint8Array(32).fill(7);
  await c.certify(data);
  await ic.ticks(1);
  const [certificate] = await c.certificate();
  assert(Buffer.from(certificate).includes(Buffer.from(data)));
  assert(Buffer.from(certificate).includes(Buffer.from(c.id.toUint8Array())));
  await assert.rejects(c.certify(new Uint8Array(33)), failure(/at most 32 bytes/));
  assert.equal((await c.getRootKey()).length, 133);
});

test('cycles can be burnt', async () => {
  const c = await make();
  assert.deepEqual(await c.burn(10n ** 9n), [10n ** 9n, 10n ** 9n]);
});

test('what is printed is in the log', async () => {
  const c = await make();
  await c.prints();
  assert.deepEqual(await c.logs(), ['print', 'println', 'in parts', 'eprintln', 'stdout', 'two\nlines']);
});

test('what a canister cannot do fails', async () => {
  const c = await make();
  for (const message of await c.impossible()) assert.match(message, /not available to a canister/);
  await assert.rejects(c.sleeps(), failure(/a canister cannot wait/));
  await assert.rejects(c.exits(), failure(/exit\(0\)/));
  assert.equal(await c.tasks(), 285n);
});

test('recursion', async () => {
  const c = await make();
  assert.equal(await c.deep(10_000n), 10_000n);
  await assert.rejects(c.deep(100_000_000n), failure(/stack|memory|instructions/i));
  assert.equal(await c.deep(1n), 1n);
});

test('instructions are counted', async () => {
  const [now, all] = await (await make()).instructions();
  assert(now > 1000n && now < 10_000_000n && all >= now);
});

const pageSize = 65536n, bucket = 128n * pageSize;
const bytes = (n, seed) => new Uint8Array(Array.from({ length: n }, (_, i) => (i * 31 + seed) & 255));

test('regions of stable memory grow and keep what is in them', async () => {
  const c = await make();
  assert.equal(await c.regionSize(0n), 0n);
  await assert.rejects(c.readRegion(0n, 0n, 1n), failure(/beyond the end/));
  assert.deepEqual(await c.readRegion(0n, 0n, 0n), new Uint8Array());
  await c.writeRegion(0n, 10n, bytes(100, 1));
  await c.writeRegion(1n, 0n, bytes(100, 2));
  assert.equal(await c.regionSize(0n), pageSize);
  // Across the end of a bucket, whose successor lies behind the bucket of region 1.
  await c.writeRegion(0n, bucket - 50n, bytes(100, 3));
  await c.writeRegion(253n, 3n * bucket - 7n, bytes(1000, 4));
  assert.equal(await c.growRegion(1n, 200n), true);
  assert.equal(await c.regionSize(1n), 201n * pageSize);
  const check = async () => {
    assert.deepEqual(await c.readRegion(0n, 10n, 100n), bytes(100, 1));
    assert.deepEqual(await c.readRegion(1n, 0n, 100n), bytes(100, 2));
    assert.deepEqual(await c.readRegion(0n, bucket - 50n, 100n), bytes(100, 3));
    assert.deepEqual(await c.readRegion(253n, 3n * bucket - 7n, 1000n), bytes(1000, 4));
    assert.deepEqual(await c.readRegion(1n, 201n * pageSize - 5n, 5n), new Uint8Array(5));
    await assert.rejects(c.readRegion(1n, 201n * pageSize - 5n, 6n), failure(/beyond the end/));
  };
  await check();
  await c.upgrade(program, { args: ['y', []] });
  await check();
});

test('a region that ends with its bucket', async () => {
  const c = await make();
  assert.equal(await c.growRegion(0n, 128n), true);
  await c.writeRegion(0n, bucket - 5n, bytes(5, 5));
  assert.deepEqual(await c.readRegion(0n, bucket - 5n, 5n), bytes(5, 5));
  assert.equal(await c.regionSize(0n), bucket);
});

test('the regions are those of ic-stable-structures', async () => {
  const c = await make();
  await c.writeRegion(1n, 0n, bytes(100, 5));
  await c.writeRegion(0n, bucket, bytes(100, 6));
  await c.writeRegion(1n, bucket, bytes(100, 7));
  const memory = await ic.stableMemory(c.id), view = new DataView(memory.buffer);
  // As its MemoryManager reads them: header, sizes of the memories in pages, and whose bucket is which.
  assert.equal(Buffer.from(memory.subarray(0, 4)).toString('latin1'), 'MGR\x01');
  assert.equal(view.getUint16(4, true), 4);
  assert.equal(view.getUint16(6, true), 128);
  const pages = i => view.getBigUint64(40 + 8 * i, true);
  assert.deepEqual([pages(0), pages(1), pages(2)], [129n, 129n, 0n]);
  assert.deepEqual([...memory.subarray(40 + 8 * 255, 40 + 8 * 255 + 5)], [1, 0, 0, 1, 255]);
  const at = (bucketNumber, offset) => Number(pageSize + BigInt(bucketNumber) * bucket + offset);
  for (const [bucketNumber, seed] of [[0, 5], [2, 6], [3, 7]]) assert.deepEqual(memory.slice(at(bucketNumber, 0n), at(bucketNumber, 0n) + 100), bytes(100, seed));
});
