import { test } from 'node:test';
import assert from 'node:assert/strict';
import { canister, replica } from './replica.mjs';

const ic = await replica(), second = 1_000_000_000n;
const program = await canister('Timers');
/** Lets time pass, in steps of a second. */
const pass = async seconds => { for (let i = 0; i < seconds; i++) { await ic.advance(second); await ic.ticks(3); } };

test('a timer set in canister_init calls the canister itself', async () => {
  const c = await ic.deploy(program);
  await ic.ticks(3);
  assert.deepEqual(await c.getEvents(), ['started: true']);
});

test('timers run in the order of their times, and a trap in one harms none of the others', async () => {
  const c = await ic.deploy(program);
  await ic.ticks(3);
  await c.several();
  await pass(4);
  assert.deepEqual((await c.getEvents()).slice(1), ['first', 'second', 'third']);
  assert.match((await c.logs()).join('\n'), /a timer that traps/);
});

test('timers that are due at once run in the order of their times', async () => {
  const c = await ic.deploy(program);
  await ic.ticks(3);
  await c.several();
  await ic.advance(5n * second);
  await ic.ticks(3);
  // Their calls are made in this order. The responses come in the same one here, which nothing promises.
  assert.deepEqual((await c.getEvents()).slice(1), ['first', 'second', 'third']);
});

test('a timer sets itself again', async () => {
  const c = await ic.deploy(program);
  await ic.ticks(3);
  await c.startCounting();
  await pass(4);
  assert.deepEqual((await c.getEvents()).slice(1), ['count 2', 'count 1', 'count 0']);
});

test('an interval runs until it is cancelled, and leaves out what it missed', async () => {
  const c = await ic.deploy(program);
  await c.startInterval();
  await pass(3);
  assert.equal(await c.getTurns(), 3n);
  await ic.advance(1000n * second);
  await ic.ticks(10);
  assert.equal(await c.getTurns(), 4n);
  await pass(1);
  assert.equal(await c.getTurns(), 5n);
  assert.equal(await c.stopInterval(), false);
  await pass(3);
  assert.equal(await c.getTurns(), 5n);
});

test('an interval leaves out the turns that come while it is not finished', async () => {
  const c = await ic.deploy(program);
  await c.startSlow();
  await pass(4);
  assert.equal(await c.getTurns(), 1n);
  const [request] = await ic.httpRequests();
  await ic.answerHttpRequest(request, { body: '' });
  await pass(4);
  assert.equal(await c.getTurns(), 2n);
});

test('a timer that has run is not set any more, also if it trapped', async () => {
  const c = await ic.deploy(program);
  await c.startOnce();
  assert.deepEqual(await c.areSet(), [true, true]);
  await pass(2);
  assert.deepEqual(await c.areSet(), [false, false]);
});

test('a trap after an await runs the finalizer, and the interval goes on', async () => {
  const c = await ic.deploy(program);
  await ic.ticks(3);
  await c.late();
  await pass(3);
  assert.deepEqual((await c.getEvents()).slice(1), ['cleaned up', 'cleaned up', 'cleaned up']);
});

test('an interval goes on after a trap before the first await', async () => {
  const c = await ic.deploy(program);
  await c.startTrapping();
  await pass(3);
  assert.equal((await c.logs()).filter(line => line.includes('every second')).length, 3);
});

test('more timers at a time than the system lets a canister call itself', async () => {
  const c = await ic.deploy(program);
  await c.many(1200n);
  await ic.advance(second);
  await ic.ticks(12);
  assert.equal(await c.getTurns(), 1200n);
});

test('an upgrade removes timers, except those of @[every]', async () => {
  const c = await ic.deploy(program);
  await ic.ticks(3);
  await c.startInterval();
  await pass(2);
  await c.upgrade();
  await pass(8);
  assert.equal(await c.getTurns(), 2n);
  assert.deepEqual(await c.getEvents(), ['started: true', 'always']);
  await pass(7);
  assert.deepEqual(await c.getEvents(), ['started: true', 'always', 'always']);
});
