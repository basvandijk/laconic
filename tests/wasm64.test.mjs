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

/** A canister in Node, without the limits of a replica: its methods, and the size of its heap. */
function inNode({ wasm, addressBits, service }) {
  const module = new WebAssembly.Module(wasm);
  let argument, reply, memory;
  const bytes = (address, size) => new Uint8Array(memory.buffer, Number(address), Number(size));
  const system = {
    msg_arg_data_size: () => addressBits === 64 ? BigInt(argument.length) : argument.length,
    msg_arg_data_copy: (to, from, size) => bytes(to, size).set(argument.subarray(Number(from), Number(from + size))),
    msg_reply_data_append: (address, size) => reply.push(...bytes(address, size)),
    msg_reply() {}, debug_print() {}, time: () => 0n, stable64_size: () => 0n,
    trap(address, size) { throw new Error(Buffer.from(bytes(address, size)).toString()); },
  };
  const ic0 = Object.fromEntries(WebAssembly.Module.imports(module).map(({ name }) => [name, system[name] ?? (() => assert.fail(name))]));
  const { exports } = new WebAssembly.Instance(module, { ic0 });
  memory = exports.memory;
  argument = new Uint8Array(IDL.encode([], []));
  exports.canister_init();
  return {
    call(method, ...values) {
      const [, { argTypes, retTypes }] = service._fields.find(([name]) => name === method);
      [argument, reply] = [new Uint8Array(IDL.encode(argTypes, values)), []];
      (exports[`canister_update ${method}`] ?? exports[`canister_query ${method}`])();
      return IDL.decode(retTypes, new Uint8Array(reply));
    },
    size: () => memory.buffer.byteLength,
  };
}

test('it can use more than PocketIC gives it: 16 GiB in Node', () => {
  const { call } = inNode(large64);
  assert.deepEqual(call('grow', 200n), [200n]);
  const [[, top]] = call('highest');
  assert(top > 12n * 2n ** 30n);
  assert.deepEqual(call('areIntact'), [true]);
  assert.throws(() => call('grow', 300n), /out of memory/);
});

for (const program of [large32, large64]) {
  /** Keeps 200 MB in arrays of so many bytes each, and then as much in others in their place. The heap must have less than 1.5 times that size:
   * an array takes up to 1.37 times its own, and the last of the pieces in which the heap grows is not full. */
  const keep = (...sizes) => {
    const canister = inNode(program), total = 200e6;
    for (const size of sizes) canister.call('keep', BigInt(Math.round(total / size)), BigInt(size));
    const times = canister.size() / total;
    assert(times < 1.5, `the heap is ${times.toFixed(2)} times as large as arrays of ${sizes.join(', and then of ')} bytes`);
  };
  test(`arrays take about their own size of a heap with ${program.addressBits}-bit addresses`, () => {
    for (const size of [1000, 8000, 8200, 9000, 12_300, 16_400, 24_600, 32_800, 50_000, 65_536, 100_000, 131_072, 200_000, 262_144, 350_000,
      500_000, 524_288, 600_000, 1_000_000, 1_048_576, 2_097_152]) keep(size);
  });
  test(`what is freed is used for arrays of other sizes, with ${program.addressBits}-bit addresses`, () => {
    for (const sizes of [[1000, 500_000], [500_000, 1000], [9000, 1_000_000], [50_000, 200_000], [200_000, 9000]]) keep(...sizes);
  });
}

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
