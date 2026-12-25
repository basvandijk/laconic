import { test } from 'node:test';
import assert from 'node:assert/strict';
import { canister, failure, replica, user } from './replica.mjs';

const [first, second, wrong, loss, order, missing, ownMemory] =
  await Promise.all(['Upgrade1', 'Upgrade2', 'UpgradeWrong', 'UpgradeLoss', 'UpgradeOrder', 'UpgradeMissing', 'OwnMemory'].map(name => canister(name)));
const ic = await replica();
const make = async () => { const c = await ic.deploy(first); await c.add(user(1), 10n); await c.add(user(2), 20n); return c; };

test('the state stays in an upgrade to the same version, but for what is transient', async () => {
  const c = await make();
  assert.deepEqual(await c.get(), [2n, 'first', 2n, 2n]);
  for (let i = 0; i < 3; i++) await c.upgrade();
  assert.deepEqual(await c.get(), [2n, 'first', 0n, 2n]);
  await c.add(user(3), 30n);
  assert.deepEqual(await c.get(), [3n, 'first', 1n, 3n]);
});

test('a new version reads the state with its own types', async () => {
  const c = await make();
  await c.upgrade(second);
  assert.deepEqual(await c.get(), [2n, 'first', 100n, 35n, 42n]);
  assert.deepEqual(await c.getEntries(), [{ owner: user(1), amount: 10n, comment: [] }, { owner: user(2), amount: 20n, comment: [] }]);
  assert.deepEqual(await c.getHistory(), ['post_upgrade, removed: (some 35)']);
  assert.deepEqual(await c.look(user(2).toText()), [20n]);
  // What the first version had and this one dropped is gone by the next upgrade.
  await c.upgrade();
  assert.deepEqual(await c.getHistory(), ['post_upgrade, removed: (some 35)', 'post_upgrade, removed: none']);
  assert.deepEqual(await c.get(), [2n, 'first', 100n, 35n, 42n]);
});

test('a version that cannot read the state does not replace the old one', async () => {
  const c = await make();
  await assert.rejects(c.upgrade(wrong), failure(/the saved value of the variable `name` cannot be read/));
  assert.deepEqual(await c.get(), [2n, 'first', 2n, 2n]);
  await assert.rejects(c.upgrade(loss), failure(/the saved value of the variable `name` cannot be read: .*expected nat, got text/));
  assert.deepEqual(await c.get(), [2n, 'first', 2n, 2n]);
  await assert.rejects(c.upgrade(order), failure(/the saved value of the variable `index` cannot be read: .*of its 2 entries only 1 would be left/));
  assert.deepEqual(await c.get(), [2n, 'first', 2n, 2n]);
  await assert.rejects(c.upgrade(missing), failure(/the old version has a variable `.*`, and the new one does not.*former state/s));
  assert.deepEqual(await c.get(), [2n, 'first', 2n, 2n]);
  await c.upgrade(second);
  assert.equal((await c.get())[0], 2n);
});

test('an error in pre_upgrade stops the upgrade', async () => {
  const c = await make();
  await c.trapNextTime(true);
  await assert.rejects(c.upgrade(second), failure(/not now/));
  assert.deepEqual(await c.get(), [2n, 'first', 2n, 2n]);
  // Without the hook the state is not saved. The new version notices, rather than begin with old values, or with the
  // initial ones if no version has saved anything yet.
  const skipping = { options: { skip_pre_upgrade: [true], wasm_memory_persistence: [] } };
  await assert.rejects(c.upgrade(second, skipping), failure(/did not save its state/));
  await c.trapNextTime(false);
  await c.upgrade();
  await assert.rejects(c.upgrade(second, skipping), failure(/did not save its state/));
  assert.deepEqual(await c.get(), [2n, 'first', 0n, 2n]);
  // The same goes for a state that came with an upgrade.
  const other = await ic.deploy(ownMemory);
  await other.upgrade(missing);
  await assert.rejects(other.upgrade(missing, skipping), failure(/did not save its state/));
});

test('stable memory that the canister uses in its own way', async () => {
  const c = await ic.deploy(ownMemory), data = new TextEncoder().encode('something else');
  await c.put(data);
  // Without variables there is nothing to save and nothing to read.
  for (let i = 0; i < 2; i++) await c.upgrade();
  assert.deepEqual(await c.look(14n), data);
  // A version with variables could not save them in the next upgrade, so this one fails already.
  await assert.rejects(c.upgrade(missing), failure(/stable memory has contents that are not divided into regions/));
  assert.deepEqual(await c.look(14n), data);
  // A canister with variables has page 0 from its installation on. Saving them must not overwrite a page behind it that
  // the canister has taken for itself.
  const other = await make();
  await other.takePage();
  await assert.rejects(other.upgrade(), failure(/stable memory has contents that are not divided into regions/));
});

test('a state with more values without bytes than a message may have', async () => {
  const c = await make();
  await c.addUnits(1_000_000n);
  await c.upgrade();
  await c.upgrade(second);
  assert.equal(await c.countUnits(), 1_000_000n);
});

test('a large state', async () => {
  const c = await make();
  await c.addMany(200_000n);
  const before = await c.cycles();
  await c.upgrade();
  console.log('an upgrade with 200,000 entries costs', before - await c.cycles(), 'cycles');
  assert.deepEqual(await c.get(), [2n, 'first', 0n, 200_002n]);
});
