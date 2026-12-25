// Large values where the compiler makes no code for their types.
import { describe, test } from 'node:test';
import assert from 'node:assert/strict';
import { canister, replica } from './replica.mjs';

const program = await canister('Unspecialized');
const ic = await replica();

const n = 100_000, texts = Array.from({ length: n }, (_, i) => `${i}`), entries = texts.map((text, i) => [text, BigInt(i)]);
const kinds = { Array: texts, List: texts, HashMap: entries, HashSet: texts, TreeMap: entries, TreeSet: texts, Page: { items: texts, next: [] } };
/** Are these the elements? A hash table has them in an order of its own, and a tree in that of the keys. (`deepEqual` would take
 * very much memory to explain a difference.) */
const same = (name, a, b) => {
  const [x, y] = [a, b].map(value => { const elements = (value.items ?? value).map(String); return /Hash|Tree/.test(name) ? elements.sort() : elements; });
  return x.length === y.length && x.every((element, i) => element === y[i]);
};

for (const [name, value] of Object.entries(kinds)) {
  describe(`${name}, with an instance into which the compiler does not see`, () => {
    test('in messages', async () => {
      const c = await ic.deploy(program);
      await c[`set${name}`](value);
      assert.ok(same(name, await c[`get${name}`](), value));
    });
    test('in an upgrade', async () => {
      const c = await ic.deploy(program);
      await c[`set${name}`](value);
      for (let i = 0; i < 2; i++) await c.upgrade();
      assert.ok(same(name, await c[`get${name}`](), value));
    });
  });
}

for (const name of ['numbers', 'hashed', 'bytes']) test(`${name}, with an instance that is an argument`, async () => {
  assert.equal(await (await ic.deploy(program))[name](BigInt(n)), BigInt(n));
});
