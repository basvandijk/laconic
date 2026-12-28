// Loops in code that may wait.
import { describe, test } from 'node:test';
import assert from 'node:assert/strict';
import { canister, failure, replica } from './replica.mjs';

const program = await canister('Loops');
const ic = await replica();

describe('a million rounds take no stack', { concurrency: true }, () => {
  const nat = type => type.display() === 'nat';
  for (const [name, { argTypes, retTypes, annotations }] of program.service._fields) {
    if (annotations.length === 0 && argTypes.length === 1 && [...argTypes, ...retTypes].every(nat)) {
      test(name, async () => {
        const c = await ic.deploy(program);
        assert.equal(await c[name](1_000_000n), 500_000n);
      });
    }
  }
});

test('they have the elements that they have to', async () => {
  const c = await ic.deploy(program);
  assert.deepEqual(await c.differences(false), []);
  assert.deepEqual(await c.differences(true), []);
});

test('giving back the stack changes nothing else', async () => {
  const deploy = () => ic.deploy(program);
  assert.deepEqual(await (await deploy()).starts(), ['the future', 'the method']);
  assert.deepEqual(await (await deploy()).share(), ['first', 'second']);
  assert.deepEqual(await (await deploy()).catches(), ['finally', 'caught: an error']);
  const c = await deploy();
  await assert.rejects(c.undone(), failure(/after 2000 rounds/));
  assert.equal(await c.getCount(), 0n);
  await assert.rejects(c.cleans(), failure(/after waiting/));
  assert.equal(await c.getCount(), 4000n);
  assert.deepEqual(await c.getEvents(), ['inner', 'outer']);
});
