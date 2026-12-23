// Errors and calls, against what the Internet Computer promises of the execution of messages. The
// numbers are those of https://docs.internetcomputer.org/references/message-execution-properties/.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { canister, failure, replica } from './replica.mjs';

const program = await canister('Calls');
const ic = await replica({ applicationSubnets: 2 });
const second = 1_000_000_000n;
/** Two canisters on one subnet, and one on another. */
const three = async () => [await ic.deploy(program), await ic.deploy(program), await ic.deploy(program, { subnet: 1 })];

test('an error undoes what the message execution did, and a refusal keeps it (1, 5)', async () => {
  const c = await ic.deploy(program);
  await assert.rejects(c.failing(), failure(/^CanisterCalledTrap: .*nothing of this happened/));
  assert.equal(await c.getCounter(), 0n);
  await assert.rejects(c.trapping(), failure(/^CanisterCalledTrap: .*nor of this/));
  assert.equal(await c.getCounter(), 0n);
  await assert.rejects(c.panicking(5n), failure(/^CanisterCalledTrap: .*index out of bounds/));
  assert.equal(await c.getCounter(), 0n);
  await assert.rejects(c.refusing(), error => error.rejectCode === 'CanisterReject' && /but this did/.test(error.message));
  assert.equal(await c.getCounter(), 7n);
  assert.deepEqual(await c.excepting(0n), { Err: { none: null } });
  assert.equal(await c.getCounter(), 7n);
  assert.deepEqual(await c.excepting(11n), { Err: { tooMany: { limit: 10n } } });
  assert.equal(await c.getCounter(), 8n);
  assert.deepEqual(await c.excepting(3n), { Ok: 3n });
  assert.equal(await c.catching(), 'caught, and the counter is 9');
});

test('finally runs once, however the block ends', async () => {
  const c = await ic.deploy(program);
  for (const [how, result, count] of [['end', 'ended', 1n], ['return', 'returned', 2n], ['fail', 'failed', 3n]]) {
    assert.equal(await c.inTheEnd(how), result);
    assert.equal(await c.getCleaned(), count);
  }
});

test('other messages come between the parts of a method (2, 4)', async () => {
  const [a, , c] = await three();
  const calls = [await a.submit.around(c.id, 'first'), await a.submit.around(c.id, 'second')];
  for (const call of calls) await call.result();
  // Nothing says which of the two messages is executed first, or gets its answer first.
  const events = await a.getEvents();
  assert.deepEqual([events.slice(0, 2).sort(), events.slice(2).sort()], [['first begins', 'second begins'], ['first ends', 'second ends']]);
});

test('calls of one canister by another arrive in their order (3)', async () => {
  for (const other of (await three()).slice(1)) {
    const a = await ic.deploy(program);
    assert.deepEqual(await a.many(other.id, 100n), Array.from({ length: 100 }, (_, i) => BigInt(i + 1)));
    assert.deepEqual(await other.getEvents(), Array.from({ length: 100 }, (_, i) => String(i)));
  }
});

test('an error after an await undoes only what came after it (5)', async () => {
  for (const [how, kept] of [['fail', 101n], ['trap', 101n], ['reject', 111n]]) {
    const [a, b] = await three();
    await assert.rejects(a.failsLater(b.id, how), failure(/later/));
    // The finalizer ran once: after `fail` and `trap` in a message execution of its own.
    assert.equal(await a.getCleaned(), 1n, how);
    assert.equal(await a.getCounter(), kept, how);
    assert.equal(await a.around(b.id, 'afterwards'), 1n);
  }
});

test('every call has one response, which says what went wrong (7)', async () => {
  const [a, ...others] = await three();
  for (const other of others) {
    const patterns = [/^ok 1$/, /^not clean: .*CANISTER_ERROR.*on purpose/, /^not clean: .*CANISTER_REJECT.*on purpose/, /^not clean: .*CANISTER_ERROR.*arguments cannot be read/s,
      /^not clean: the reply was not understood/, /^not clean: .*CANISTER_ERROR.*(no|not).*method.*nothing/is, /^ok 3$/, /^clean: .*DESTINATION_INVALID/s,
      /^clean: the call was not made: it needs 10{18}\d+ cycles/, /^clean: the call was not made: too many cycles/, /^clean: the call was not made: the name of the method is too long/, /^clean: the call was not made: no price/];
    const results = await a.results(other.id);
    for (const [i, pattern] of patterns.entries()) assert.match(results[i], pattern);
  }
  assert.equal(await a.getCounter(), 0n);
});

test('an error thrown by await', async () => {
  const [a, b] = await three();
  assert.match(await a.awaitFailure(b.id, true), /^caught: .*CANISTER_ERROR.*on purpose/s);
  await assert.rejects(a.awaitFailure(b.id, false), failure(/CANISTER_ERROR.*on purpose/));
  assert.equal(await a.getCounter(), 2n);
});

test('futures', async () => {
  const [a, b] = await three();
  // The other canister counts 1, 10, 100 and then 1000.
  const [sum, failed] = await a.futures(b.id);
  assert.equal(await b.getCounter(), 1111n);
  assert.deepEqual([sum, failed], [1n + 1n + 11n + 111n + 1111n + 5n, 'failed']);
  assert.deepEqual(await a.getEvents(), ['everything has started']);
  assert.deepEqual(await a.someFail(b.id), [true, false, false]);
});

test('a trap among several responses ends the method, and its caller learns of it', async () => {
  const [a, b] = await three();
  await ic.advance(second);
  const call = await a.submit.trapsAmongMany(b.id);
  await ic.ticks(5);
  assert.equal(await a.getCleaned(), 1n);
  assert.equal(await call.status(), null);
  const [request] = await ic.httpRequests();
  await ic.answerHttpRequest(request, { body: '' });
  await assert.rejects(call.result(), failure(/trapped while it waited/));
  assert.equal(await a.getCleaned(), 1n);
  assert.equal(await a.around(b.id, 'afterwards'), 2n);
});

test('cleaning up is for the blocks that are open', async () => {
  const [a, b] = await three();
  await assert.rejects(a.cleansOnce(b.id), failure(/after the first block/));
  assert.equal(await a.getCleaned(), 111n);
  assert.deepEqual(await a.getEvents(), ['cleaning up: the call was not made: the method has trapped, and only cleans up']);
  assert.equal(await b.getCounter(), 2n);
});

test('a future belongs to the call of a method that started it', async () => {
  const [a, b] = await three();
  await assert.rejects(a.awaitsKept(), failure(/there is none/));
  await a.keeps(b.id);
  await assert.rejects(a.awaitsKept(), failure(/a future can only be awaited by the call of the method that started it/));
});

test('detached code goes on after the answer', async () => {
  const [a, , c] = await three();
  assert.equal(await a.leaves(c.id), 'answer');
  assert.deepEqual(await a.getEvents(), ['answered']);
  await ic.ticks(10);
  assert.deepEqual(await a.getEvents(), ['answered', 'done']);
});

test('a call without a response', async () => {
  const [a, b] = await three();
  await a.sends(b.id);
  await ic.ticks(5);
  assert.equal(await b.getCounter(), 1n);
});

test('cycles are accepted or come back (10)', async () => {
  const [a, ...others] = await three();
  for (const other of others) {
    for (const [offered, taken] of [[10n ** 12n, 4n * 10n ** 11n], [10n ** 11n, 10n ** 12n], [0n, 5n]]) {
      const [took, refunded, cost] = await a.pay(other.id, offered, taken);
      const least = offered < taken ? offered : taken;
      assert.equal(took, least);
      assert.equal(refunded, offered - least);
      assert(cost >= least && cost < least + 10n ** 9n, `it cost ${cost}`);
    }
    assert.deepEqual(await a.meet(other.id, 1000n, 1000n), { Ok: null });
    assert.match((await a.meet(other.id, 1000n, 999n)).Err, /this call costs 1000 cycles, and came with 999/);
  }
});

test('a lock keeps others out until the method ends or traps', async () => {
  const [a, , c] = await three();
  const calls = [await a.submit.exclusive(c.id, 'x', false), await a.submit.exclusive(c.id, 'x', false), await a.submit.exclusive(c.id, 'y', false)];
  // Messages of users come in any order, so it can be either of the first two that waits for `x`.
  const results = await Promise.allSettled(calls.map(call => call.result()));
  assert.deepEqual(results.slice(0, 2).map(r => r.status).sort(), ['fulfilled', 'rejected']);
  failure(/busy/)(results.find(r => r.status === 'rejected').reason);
  assert.equal(results[2].status, 'fulfilled');
  await assert.rejects(a.exclusive(c.id, 'x', true), failure(/with the lock/));
  assert.equal(await a.exclusive(c.id, 'x', false), 4n);
});

test('a call that is too large is not made', async () => {
  const [a, ...others] = await three();
  const limit = 10n * 1024n * 1024n - 3n;
  for (const other of others) assert.match(await a.sized(other.id, limit + 1n), /was not made: the argument is too large/);
  assert.match(await a.sized(others[0].id, limit), /magic number/);
  assert.match(await a.sized(others[1].id, limit), /exceeding the limit/);
});

test('a call with a bounded wait ends without a response (8, 9)', async () => {
  const [a, , c] = await three();
  const call = await a.submit.impatient(c.id), request = await ic.outcall();
  const before = await ic.time();
  await ic.advance(20n * second);
  const [unknown, [deadline]] = await call.result();
  assert.equal(unknown, true);
  assert(deadline > before - 10n * second && deadline <= before + 11n * second);
  // The other canister did its work all the same.
  assert.equal(await c.getCounter(), 1n);
  await ic.answerHttpRequest(request, { body: '' });
  await ic.ticks(5);
});

test('a reference to a method, for another canister to call', async () => {
  const [a, , c] = await three();
  assert.equal(await a.withReference(c.id, 21n), 42n);
});

test('composite queries', async () => {
  const [a, b] = await three();
  assert.equal(await a.quadruple(b.id, 5n), 20n);
  assert.match(await a.cannotPay(b.id), /cannot send cycles/);
});

test('large messages', async () => {
  const [a, b, c] = await three();
  assert.equal(await a.echoed(b.id, 2_000_000n), true);
  assert.equal(await a.echoed(c.id, 1_900_000n), true);
});

test('long loops take neither stack nor memory', async () => {
  const [a, b] = await three();
  assert.equal(await a.loops(b.id, 300n, 0n), 600n);
  assert.equal(await a.loops(b.id, 0n, 1_000_000n), 500_000n);
});
