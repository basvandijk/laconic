// Canisters with 64-bit addresses (`lake exe ic build --wasm64`), next to those with 32-bit addresses.
// With WASM64=1 in the environment the canisters of the other tests have 64-bit addresses, too.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { both, failure, IDL, replica } from './replica.mjs';

const [[large32, large64], [narrow, wide]] = await Promise.all([both('LargeHeap'), both('Management')]);
const ic = await replica();
const settings = { wasm_memory_limit: [0n] }, limit32 = 2n ** 32n;

test('the heap can grow to 4 GiB', async () => {
  const c = await ic.deploy(large32, { settings });
  assert.equal(await c.grow(50n), 50n);
  await assert.rejects(c.grow(15n), failure(/out of memory/));
  assert.equal(await c.areIntact(), true);
});

test('with 64-bit addresses it can grow further', async () => {
  const c = await ic.deploy(large64, { settings });
  assert.equal(await c.grow(80n), 80n);
  const [chunk, address] = await c.highest();
  assert(address > limit32);
  assert.equal(await c.send(chunk), true);
  const [copy] = await c.store(chunk);
  assert(copy > limit32);
  // Below 4 GiB there is no room any more for a message of nearly 2 MB, the most that a user can send.
  const large = Buffer.alloc(1_900_000, 'some bytes, again and again ');
  assert.equal(await c.isPattern(large), true);
  assert(large.equals(await c.pattern(1_900_000n)));
  // The limit is 6 GiB in PocketIC 16.1.0, and 18 in the network.
  await assert.rejects(c.grow(250n), failure(/out of memory/));
  assert.equal(await c.areIntact(), true);
});

test('it can use more than PocketIC gives it: 16 GiB in Node', () => {
  const module = new WebAssembly.Module(large64.wasm);
  let argument, reply, memory;
  const bytes = (address, size) => new Uint8Array(memory.buffer, Number(address), Number(size));
  const system = {
    msg_arg_data_size: () => BigInt(argument.length),
    msg_arg_data_copy: (to, from, size) => bytes(to, size).set(argument.subarray(Number(from), Number(from + size))),
    msg_reply_data_append: (address, size) => reply.push(...bytes(address, size)),
    msg_reply() {}, debug_print() {}, time: () => 0n, stable64_size: () => 0n,
    trap(address, size) { throw new Error(Buffer.from(bytes(address, size)).toString()); },
  };
  const ic0 = Object.fromEntries(WebAssembly.Module.imports(module).map(({ name }) => [name, system[name] ?? (() => assert.fail(name))]));
  const { exports } = new WebAssembly.Instance(module, { ic0 });
  memory = exports.memory;
  const call = (method, ...values) => {
    const [, { argTypes, retTypes }] = large64.service._fields.find(([name]) => name === method);
    [argument, reply] = [new Uint8Array(IDL.encode(argTypes, values)), []];
    exports[`canister_${method === 'grow' ? 'update' : 'query'} ${method}`]();
    return IDL.decode(retTypes, new Uint8Array(reply));
  };
  argument = new Uint8Array(IDL.encode([], []));
  exports.canister_init();
  assert.deepEqual(call('grow', 200n), [200n]);
  const [[, top]] = call('highest');
  assert(top > 12n * 2n ** 30n);
  assert.deepEqual(call('areIntact'), [true]);
  assert.throws(() => call('grow', 300n), /out of memory/);
});

test('without a setting it can grow to 3 GiB, also with 64-bit addresses', async () => {
  for (const program of [large32, large64]) {
    const c = await ic.deploy(program);
    assert.equal(await c.grow(40n), 40n);
    await assert.rejects(c.grow(10n), failure(/CanisterWasmMemoryLimitExceeded/));
  }
});

for (const [what, before, after] of [['64-bit', narrow, wide], ['32-bit', wide, narrow]]) {
  test(`an upgrade to ${what} addresses keeps the state, and a response to an earlier call does no harm`, async () => {
    const c = await ic.deploy(before);
    /** A call that waits for a web server, and what answers for that. */
    const fetch = async url => {
      const call = await c.submit.fetch(url), request = await ic.outcall(url);
      return { result: call.result, answer: body => ic.answerHttpRequest(request, { body }) };
    };
    const first = await fetch('https://first.example/');
    await first.answer('first');
    await first.result();
    const old = await fetch('https://old.example/');
    await c.upgrade(after);
    assert.equal(await c.getAnswers(), 1n);
    await old.answer('old');
    await assert.rejects(old.result(), failure(/does not know/));
    const next = await fetch('https://next.example/');
    await next.answer('next');
    assert.equal(Buffer.from((await next.result()).body).toString(), 'next!');
    assert.equal(await c.getAnswers(), 2n);
  });
}
