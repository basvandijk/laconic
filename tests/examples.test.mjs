import { test } from 'node:test';
import assert from 'node:assert/strict';
import { canister, failure, Principal, replica, user } from './replica.mjs';

const [Counter, Ledger, Vault, Guestbook, OddLedger] = await Promise.all([...['Counter', 'Ledger', 'Vault', 'Guestbook'].map(name => canister(name, 'examples')), canister('OddLedger')]);
const ic = await replica();
const second = 1_000_000_000n, day = 86400n * second;
const [alice, bob, minter] = [user(1), user(2), user(3)];
const account = (owner, subaccount) => ({ owner, subaccount: subaccount ? [subaccount] : [] });
const transfer = (to, amount, rest = {}) => ({ from_subaccount: [], to, amount, fee: [], memo: [], created_at_time: [], ...rest });

test('Counter', async () => {
  const c = await ic.deploy(Counter);
  assert.equal(await c.add(5n), 5n);
  assert.equal(await c.add(10n ** 30n), 10n ** 30n + 5n);
  assert.equal(await c.subtract(10n ** 30n), 5n);
  await assert.rejects(c.subtract(6n), failure(/the count is only 5/));
  await c.upgrade();
  assert.equal(await c.get(), 5n);
  await ic.advance(day + second);
  await ic.ticks(3);
  assert.equal(await c.get(), 4n);
  await assert.rejects(c.as(alice).reset(), failure(/only a controller/));
  await c.reset();
  assert.equal(await c.get(), 0n);
});

const newLedger = async (fee = 10n) => {
  const ledger = await ic.deploy(Ledger, { args: [{ name: 'Test', symbol: 'TST', decimals: 8, fee, minting_account: account(minter) }] });
  return Object.assign(ledger, { mint: (to, amount) => ledger.as(minter).icrc1_transfer(transfer(to, amount)), balance: (...of) => ledger.icrc1_balance_of(account(...of)) });
};

test('Ledger: mint, transfer and burn', async () => {
  const ledger = await newLedger();
  assert.deepEqual(await Promise.all([ledger.icrc1_name(), ledger.icrc1_symbol(), ledger.icrc1_decimals(), ledger.icrc1_fee(), ledger.icrc1_total_supply()]), ['Test', 'TST', 8, 10n, 0n]);
  assert.deepEqual((await ledger.icrc1_metadata())[2], ['icrc1:decimals', { Nat: 8n }]);
  assert.deepEqual(await ledger.icrc1_minting_account(), [account(minter)]);
  assert.equal((await ledger.icrc1_supported_standards())[0].name, 'ICRC-1');

  assert.deepEqual(await ledger.mint(account(alice), 1000n), { Ok: 0n });
  assert.deepEqual(await ledger.as(alice).icrc1_transfer(transfer(account(bob), 100n)), { Ok: 1n });
  assert.deepEqual([await ledger.balance(alice), await ledger.balance(bob), await ledger.icrc1_total_supply()], [890n, 100n, 990n]);
  // To oneself it costs the fee.
  assert.deepEqual(await ledger.as(alice).icrc1_transfer(transfer(account(alice), 880n)), { Ok: 2n });
  assert.equal(await ledger.balance(alice), 880n);
  assert.deepEqual(await ledger.as(bob).icrc1_transfer(transfer(account(minter), 60n)), { Ok: 3n });
  assert.deepEqual([await ledger.balance(bob), await ledger.balance(minter), await ledger.icrc1_total_supply()], [40n, 0n, 920n]);

  assert.deepEqual(await ledger.as(bob).icrc1_transfer(transfer(account(alice), 31n)), { Err: { InsufficientFunds: { balance: 40n } } });
  assert.deepEqual(await ledger.as(bob).icrc1_transfer(transfer(account(alice), 1n, { fee: [9n] })), { Err: { BadFee: { expected_fee: 10n } } });
  assert.deepEqual(await ledger.as(minter).icrc1_transfer(transfer(account(alice), 1n, { fee: [10n] })), { Err: { BadFee: { expected_fee: 0n } } });
  assert.deepEqual(await ledger.as(bob).icrc1_transfer(transfer(account(minter), 9n)), { Err: { BadBurn: { min_burn_amount: 10n } } });
  assert.deepEqual(await ledger.as(minter).icrc1_transfer(transfer(account(minter), 100n)), { Err: { InsufficientFunds: { balance: 0n } } });
  await ledger.upgrade(Ledger, { args: [{ name: 'Ignored', symbol: '', decimals: 0, fee: 0n, minting_account: account(bob) }] });
  assert.deepEqual([await ledger.icrc1_name(), await ledger.balance(alice), await ledger.icrc1_total_supply()], ['Test', 880n, 920n]);
});

test('Ledger: subaccounts', async () => {
  const ledger = await newLedger(), one = new Uint8Array(32).fill(1);
  await ledger.mint(account(alice), 1000n);
  await ledger.as(alice).icrc1_transfer(transfer(account(alice, one), 500n));
  assert.deepEqual([await ledger.balance(alice), await ledger.balance(alice, one), await ledger.balance(alice, new Uint8Array(32))], [490n, 500n, 490n]);
  assert.deepEqual(await ledger.as(alice).icrc1_transfer(transfer(account(bob), 400n, { from_subaccount: [one] })), { Ok: 2n });
  assert.equal(await ledger.balance(alice, one), 90n);
  // Not the default account instead.
  await assert.rejects(ledger.as(alice).icrc1_transfer(transfer(account(bob, new Uint8Array(31)), 1n)), failure(/args\.to\.subaccount: a subaccount has 32 bytes, not 31/));
  await assert.rejects(ledger.as(alice).icrc1_transfer(transfer(account(bob), 1n, { from_subaccount: [new Uint8Array()] })), failure(/args\.from_subaccount: a subaccount has 32 bytes, not 0/));
});

test('Ledger: a transfer that is sent again is not done again', async () => {
  const ledger = await newLedger(), now = await ic.time();
  await ledger.mint(account(alice), 1000n);
  const at = (time, rest) => transfer(account(bob), 1n, { created_at_time: [time], ...rest });
  const send = (...args) => ledger.as(alice).icrc1_transfer(at(...args));
  assert.deepEqual(await send(now), { Ok: 1n });
  assert.deepEqual(await send(now), { Err: { Duplicate: { duplicate_of: 1n } } });
  assert.deepEqual(await send(now, { memo: [new Uint8Array([1])] }), { Ok: 2n });
  assert.deepEqual(await send(now + 1n), { Ok: 3n });
  assert.deepEqual(await send(now - day - 200n * second), { Err: { TooOld: null } });
  assert('CreatedInFuture' in (await send(now + 1000n * second)).Err);
  await ic.advance(day);
  assert.deepEqual(await send(now), { Err: { Duplicate: { duplicate_of: 1n } } });
  await ic.advance(121n * second);
  assert.deepEqual(await send(now), { Err: { TooOld: null } });
  await assert.rejects(send(now, { memo: [new Uint8Array(33)] }), failure(/longer than 32 bytes/));
});

test('Ledger: the balances add up after any transfers', async () => {
  const ledger = await newLedger(3n), users = [1, 2, 3, 4, 5].map(user), subaccounts = [undefined, new Uint8Array(32).fill(9)];
  let state = 1;
  const below = n => { state = (Math.imul(state, 1103515245) + 12345) >>> 0; return (state >>> 8) % n; };
  // user(3) mints, and gets what is burnt.
  const results = await Promise.all(Array.from({ length: 300 }, () => ledger.as(users[below(5)])
    .icrc1_transfer(transfer(account(users[below(5)], subaccounts[below(2)]), BigInt(below(200)), { from_subaccount: below(2) ? [subaccounts[1]] : [] }))));
  assert(results.filter(result => 'Ok' in result).length > 50);
  const balances = await Promise.all(users.flatMap(owner => subaccounts.map(subaccount => ledger.balance(owner, subaccount))));
  assert.equal(balances.reduce((a, b) => a + b), await ledger.icrc1_total_supply());
  assert(balances.some(balance => balance > 0n));
});

const newVault = async token => {
  const vault = await ic.deploy(Vault, { args: [token.id] });
  const fund = async (owner, amount) => { await token.mint(await vault.deposit_account(owner), amount); return vault.as(owner).deposit(); };
  return Object.assign(vault, { fund });
};

test('Vault: deposit and withdraw', async () => {
  const token = await newLedger(), vault = await newVault(token);
  assert.deepEqual(await vault.fund(alice, 1000n), { Ok: 990n });
  assert.match((await vault.as(alice).deposit()).Err, /there are 0 tokens/);
  assert.deepEqual(await vault.fund(alice, 510n), { Ok: 500n });
  await vault.upgrade(Vault, { args: [bob] });
  assert.equal(await vault.balance(alice), 1490n);
  assert('Ok' in await vault.as(alice).withdraw(account(bob), 480n));
  assert.deepEqual([await vault.balance(alice), await token.balance(bob), await token.balance(vault.id)], [1000n, 480n, 1000n]);
  assert.match((await vault.as(alice).withdraw(account(bob), 991n)).Err, /you have 1000 tokens, and this takes 1001/);
  assert.match((await vault.as(bob).withdraw(account(bob), 1n)).Err, /you have 0 tokens/);
  await assert.rejects(vault.deposit(), failure(/anonymous/));
});

test('Vault: two calls at the same time', async () => {
  const token = await newLedger(), vault = await newVault(token);
  await vault.fund(alice, 1010n);
  // Either could take all.
  const withdrawals = await Promise.all([1, 2, 3].map(() => vault.as(alice).withdraw(account(bob), 990n)));
  assert.equal(withdrawals.filter(result => 'Ok' in result).length, 1);
  assert.deepEqual([await vault.balance(alice), await token.balance(bob), await token.balance(vault.id)], [0n, 990n, 0n]);
  await token.mint(await vault.deposit_account(alice), 100n);
  const calls = [];
  for (let i = 0; i < 3; i++) calls.push(await vault.as(alice).submit.deposit());
  const deposits = await Promise.allSettled(calls.map(call => call.result()));
  assert.deepEqual(deposits.filter(({ status }) => status === 'fulfilled').map(({ value }) => value), [{ Ok: 90n }]);
  assert(deposits.filter(({ status }) => status === 'rejected').every(({ reason }) => /busy/.test(reason.message)));
  assert.equal(await vault.balance(alice), 90n);
  // The locks are free again.
  assert.match((await vault.as(alice).deposit()).Err, /there are 0 tokens/);
});

test('Vault: a transfer that fails is given back, and an unclear one is not', async () => {
  const odd = Object.assign(await ic.deploy(OddLedger), { mint() {} }), vault = await newVault(odd);
  assert.deepEqual(await vault.fund(alice, 0n), { Ok: 999n });
  assert.match((await vault.as(alice).withdraw(account(bob), 8n)).Err, /the ledger did not do it.*eight/);
  assert.equal(await vault.balance(alice), 999n);
  assert.match((await vault.as(alice).withdraw(account(bob), 7n)).Err, /cannot be understood/);
  assert.equal(await vault.balance(alice), 991n);
  assert.match((await vault.logs()).at(-1), /withdrew 7 with an unclear result/);
  assert.deepEqual(await vault.as(alice).withdraw(account(bob), 9n), { Ok: 1n });
  assert.equal(await vault.balance(alice), 981n);
});

// The last one, since time passes by itself after it.
test('Guestbook, behind an HTTP gateway', async () => {
  const { id } = await ic.deploy(Guestbook), send = await ic.gateway();
  const empty = await send(id, '/');
  assert.deepEqual([empty.status, empty.headers['content-type']], [200, 'text/html; charset=utf-8']);
  assert.match(empty.body, /<ul><\/ul>/);
  const write = text => send(id, '/', { method: 'POST', headers: { 'content-type': 'application/x-www-form-urlencoded' }, body: new URLSearchParams({ text }).toString() });
  const written = await write('Hello & <b>wörld</b> 100%');
  assert.deepEqual([written.status, written.headers.location], [303, '/']);
  assert.match((await send(id, '/')).body, /<li>Hello &amp; &lt;b&gt;wörld&lt;\/b&gt; 100% <small>0 minutes ago/);
  assert.equal((await write(' ')).status, 400);
  assert.equal((await write('x'.repeat(201))).status, 400);
  assert.equal((await send(id, '/', { method: 'DELETE' })).status, 405);
});
