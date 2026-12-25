// Answers of queries with a proof, checked as the guide tells clients to: with the code that is in it, and DFINITY's library.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { output, project } from './compile.mjs';
import { IDL, canister, failure, replica, user } from './replica.mjs';

const guide = readFileSync(join(project, 'docs/guide.md'), 'utf8').split(/^## /m).find(chapter => chapter.startsWith('Certified answers'));
const code = [...guide.matchAll(/^```js\n([^]*?)^```$/gm)].map(match => match[1]).filter(code => code.includes('export'));
mkdirSync(output, { recursive: true });
writeFileSync(join(output, 'client.mjs'), code.join('\n'));
const { verify, lookup, entriesBetween, ...client } = await import(pathToFileURL(join(output, 'client.mjs')));

// One subnet has the keys of the network, and the certificates of the other have a delegation to it.
const ic = await replica({ applicationSubnets: 2 });
const second = 1_000_000_000n, minute = 60n * second;
/** The clock starts in 2021, and clients refuse old certificates. It cannot go back. */
const setTime = async (minutesAgo = 0n) => {
  const difference = BigInt(Date.now()) * 1_000_000n - minutesAgo * minute - await ic.time();
  if (difference > 0n) await ic.advance(difference);
  await ic.ticks(1);
};
const make = async ({ program = 'Certified', ...options } = {}) => {
  const c = await ic.deploy(await canister(program), options);
  return Object.assign(c, { where: { canisterId: c.id, rootKey: await c.getRootKey() } });
};

const [ada, alan, nobody] = [1, 2, 3].map(user);
const text = bytes => bytes && new TextDecoder().decode(bytes);
/** A label for a number. */
const word = n => new Uint8Array([n >>> 24, n >>> 16, n >>> 8, n]);
const number = bytes => bytes && client.number(bytes);
/** `opt`, as Candid's library has it. */
const opt = value => value === undefined ? [] : [value];

/** What an answer proves about a user's name, which has to be what it says. */
const nameOf = async (c, who, answer) => {
  const { value, ...proof } = await (answer ?? c.nameOf(who));
  const name = text(lookup(await verify(proof, c.where), ['names', who.toUint8Array()]));
  assert.deepEqual(value, opt(name));
  return name;
};

test('a client refuses what is not proved', async () => {
  await setTime(6n);
  const c = await make(), other = await make();
  await c.as(ada).setName('Ada');
  const old = await c.nameOf(ada), oldAbsence = await c.nameOf(alan);
  await setTime();
  await c.as(alan).setName('Alan');
  await other.as(ada).setName('Eve');
  const answer = await c.nameOf(ada);
  const changed = (bytes, i) => bytes.map((byte, k) => k === (i + bytes.length) % bytes.length ? byte ^ 1 : byte);
  const at = Buffer.from(answer.witness).indexOf('Ada');
  await assert.rejects(nameOf(c, ada, old), /past/);
  await assert.rejects(nameOf(c, alan, { ...answer, witness: oldAbsence.witness }), /does not belong/);
  await assert.rejects(nameOf(c, ada, { ...answer, witness: changed(answer.witness, at) }), /does not belong/);
  await assert.rejects(nameOf(c, ada, await other.nameOf(ada)), /does not belong/);
  await assert.rejects(nameOf(c, ada, await c.nameOf(alan)), /does not prove/);
  await assert.rejects(nameOf(c, ada, { ...answer, certificate: changed(answer.certificate, -3) }));
  await assert.rejects(verify(answer, { ...c.where, rootKey: changed(c.where.rootKey, -1) }));
  assert.equal(await nameOf(c, ada, answer), 'Ada');
  // It takes bytes as Node has them, but nothing for a label that is not one: that would seem to be absent.
  const tree = await verify({ certificate: Buffer.from(answer.certificate), witness: Buffer.from(answer.witness) }, c.where);
  assert.equal(text(lookup(tree, ['names', ada.toUint8Array()])), 'Ada');
  assert.throws(() => lookup(tree, ['names', ada]), /a label has to be/);
  assert.throws(() => entriesBetween(tree, ['names'], 0n, 9n), /a label has to be/);
  assert.deepEqual(client.label64(2n ** 32n + 5n), new Uint8Array([0, 0, 0, 1, 0, 0, 0, 5]));
  assert.throws(() => client.label64(2n ** 64n), RangeError);
});

for (const program of ['Certified', 'CertifiedByHand']) for (const subnet of [0, 1]) test(`answers are proved, by ${program} on subnet ${subnet}`, async () => {
  await setTime();
  const c = await make({ program, subnet });
  assert.equal(await nameOf(c, ada), undefined);
  await c.as(ada).setName('Ada');
  await c.as(alan).setName('Alan Turing');
  await c.as(ada).setName('Ada Lovelace');
  assert.equal(await nameOf(c, ada), 'Ada Lovelace');
  assert.equal(await nameOf(c, alan), 'Alan Turing');
  assert.equal(await nameOf(c, nobody), undefined);
  await c.upgrade();
  assert.equal(await nameOf(c, ada), 'Ada Lovelace');
  assert.equal(await nameOf(c, nobody), undefined);
});

test('a `state` becomes a `certified state` in an upgrade, and the other way round', async () => {
  await setTime();
  const c = await make({ program: 'NotCertified' });
  await c.as(ada).setName('Ada');
  await c.upgrade(await canister('Certified'));
  assert.equal(await nameOf(c, ada), 'Ada');
  assert.equal(await nameOf(c, nobody), undefined);
  const { witness } = await c.nameOf(ada);
  await c.upgrade(await canister('NotCertified'));
  // Nothing is certified any more. Otherwise a node could go on to prove the old name.
  const [certificate] = await c.certificate();
  await assert.rejects(verify({ certificate, witness }, c.where), /does not belong/);
});

const scores = [[7, 300n], [1, 0n], [256, 12n], [70_000, 2n ** 70n]];

test('entries that go away, maps in maps, and ranges', async () => {
  await setTime();
  const c = await make();
  await c.as(ada).setName('Ada');
  await c.as(alan).setName('Alan');
  await c.as(ada).removeName();
  assert.deepEqual([await nameOf(c, ada), await nameOf(c, alan)], [undefined, 'Alan']);
  await c.as(alan).removeName();
  assert.equal(await nameOf(c, alan), undefined);

  for (const [player, score] of scores) await c.setScore('chess', player, score);
  await c.setScore('go', 7, 1n);
  const scoreOf = async (game, player) => {
    const answer = await c.scoreOf(game, player), score = number(lookup(await verify(answer, c.where), ['games', game, word(player)]));
    assert.deepEqual(answer.value, opt(score));
    return score;
  };
  assert.deepEqual([await scoreOf('chess', 7), await scoreOf('chess', 70_000), await scoreOf('go', 7)], [300n, 2n ** 70n, 1n]);
  assert.deepEqual([await scoreOf('chess', 8), await scoreOf('go', 1), await scoreOf('poker', 7)], [undefined, undefined, undefined]);

  const players = async (game, first, last) => {
    const { value, ...proof } = await c.players(game, first, last), tree = await verify(proof, c.where);
    const shown = entriesBetween(tree, ['games', game], word(first), word(last)).map(([label, leaf]) => [Buffer.from(label).readUInt32BE(), number(lookup(leaf, []))]);
    assert.deepEqual(value, shown);
    // For a question about all players the answer does not do.
    if (shown.length) assert.throws(() => entriesBetween(tree, ['games', game], word(0), word(2 ** 32 - 1)).map(([, leaf]) => lookup(leaf, [])), /left out|does not prove/);
    return shown.map(([player]) => player);
  };
  assert.deepEqual(await players('chess', 2, 300), [7, 256]);
  assert.deepEqual(await players('chess', 7, 7), [7]);
  assert.deepEqual(await players('chess', 8, 9), []);
  assert.deepEqual(await players('poker', 0, 9), []);
  assert.deepEqual(await players('chess', 9, 2), []);
});

test('a part of a value, in a map as well', async () => {
  await setTime();
  const c = await make();
  await c.as(ada).setProfile({ name: 'Ada', age: 36n });
  const of = (who, field) => ['profiles', who.toUint8Array(), field], profile = await verify(await c.profileOf(ada), c.where);
  assert.deepEqual([text(lookup(profile, of(ada, 'name'))), number(lookup(profile, of(ada, 'age')))], ['Ada', 36n]);
  const name = await verify(await c.nameInProfile(ada), c.where);
  assert.equal(text(lookup(name, of(ada, 'name'))), 'Ada');
  assert.throws(() => lookup(name, of(ada, 'age')), /does not prove/);
  assert.equal(lookup(await verify(await c.nameInProfile(alan), c.where), of(alan, 'name')), undefined);

  for (const [token, who, amount] of [['go', ada, 5n], ['go', alan, 7n], ['chess', ada, 9n]]) await c.mintIn(token, who, amount);
  const balance = async (token, who) => {
    const { value, ...proof } = await c.balanceIn(token, who), tree = await verify(proof, c.where);
    const proved = number(lookup(tree, ['ledgers', token, who.toUint8Array()]));
    assert.deepEqual(value, opt(proved));
    // One balance only.
    if (token === 'go') assert.throws(() => lookup(tree, ['ledgers', token, (who === ada ? alan : ada).toUint8Array()]), /does not prove/);
    return proved;
  };
  assert.deepEqual([await balance('go', ada), await balance('go', alan), await balance('chess', alan), await balance('poker', ada)], [5n, 7n, undefined, undefined]);
});

test('a loop that reads certified variables can have any number of rounds', async () => {
  const c = await make();
  await c.setScore('chess', 7, 1n);
  assert.equal((await c.rounds(200_000n)).value, 200n);
});

test('one proof for all that an answer depends on', async () => {
  await setTime();
  const c = await make(), hash = block => createHash('sha256').update(block).digest('hex');
  const hex = bytes => bytes && Buffer.from(bytes).toString('hex');
  await c.as(ada).setName('Ada');
  await c.setScore('go', 7, 1n);
  await c.setScore('chess', 7, 2n);
  const together = async who => {
    const { value: [name, score, last], ...proof } = await c.together(who, 'go', 7), tree = await verify(proof, c.where);
    const proved = [text(lookup(tree, ['names', who.toUint8Array()])), number(lookup(tree, ['games', 'go', word(7)])), hex(lookup(tree, ['last_block_hash']))];
    assert.deepEqual([name, score, last.map(hex)], proved.map(opt));
    assert.throws(() => lookup(tree, ['games', 'chess', word(7)]), /does not prove/);
    return proved;
  };
  assert.deepEqual(await together(ada), ['Ada', 1n, undefined]);
  await c.setLastHash(new Uint8Array([1, 2, 3]));
  assert.deepEqual(await together(alan), [undefined, 1n, hash('\x01\x02\x03')]);
  const [tip] = await c.tip();
  assert.equal(hex(lookup(await verify({ ...tip, witness: tip.hash_tree }, c.where), ['last_block_hash'])), hash('\x01\x02\x03'));

  // An answer that comes from a failure: the witness has what led to it.
  const nobodysName = await c.nameOrNot(nobody);
  assert.equal(nobodysName.value, 'nobody');
  assert.equal(lookup(await verify(nobodysName, c.where), ['names', nobody.toUint8Array()]), undefined);
  await assert.rejects(c.together(ada, 'poker', 7), failure(/no such game/));

  // A part of a state with an invariant.
  await c.mint(ada, 5n);
  await c.mint(ada, 7n);
  for (const [who, balance] of [[ada, 12n], [alan, undefined]]) {
    const answer = await c.balanceOf(who);
    assert.equal(number(lookup(await verify(answer, c.where), ['ledger', who.toUint8Array()])), balance);
    assert.deepEqual(answer.value, opt(balance));
  }
  await assert.rejects(c.revealWrong(), failure(/another root hash/));
  const afterWrong = await c.nameAfterWrong(ada);
  assert.deepEqual(afterWrong.value, ['Ada']);
  assert.equal(text(lookup(await verify(afterWrong, c.where), ['names', ada.toUint8Array()])), 'Ada');

  // The new version begins without a hash.
  await c.upgrade();
  assert.deepEqual(await together(ada), ['Ada', 1n, undefined]);

  // A canister's own tree, and two witnesses in one.
  const byHand = await make({ program: 'CertifiedByHand' });
  await byHand.as(ada).setName('Ada');
  for (const [player, score] of scores) await byHand.setScore('chess', player, score);
  const both = await verify(await byHand.nameAndScore(ada, 'chess', 7), byHand.where);
  assert.equal(text(lookup(both, ['names', ada.toUint8Array()])), 'Ada');
  assert.equal(number(lookup(both, ['scores', 'chess', word(7)])), 300n);
  assert.throws(() => lookup(both, ['scores', 'chess', word(1)]), /does not prove/);
});

test('without a certificate there is no proof', async () => {
  const c = await make();
  const [name, type] = c.program.service._fields.find(([name]) => name === 'nameOf');
  await assert.rejects(ic.update(c.id, name, new Uint8Array(IDL.encode(type.argTypes, [ada]))), failure(/there is no certificate/));
  const [tip, tipType] = c.program.service._fields.find(([name]) => name === 'tip');
  assert.deepEqual(IDL.decode(tipType.retTypes, await ic.update(c.id, tip, new Uint8Array(IDL.encode([], [])))), [[]]);
});

test('after a trap `finally` certifies a moment later, and no timer is lost', async () => {
  await setTime();
  const c = await make();
  await c.ringAfter(100n * second);
  await assert.rejects(c.as(ada).trapsLater('Ada', 1n, []), failure(/later/));
  // Until then queries prove what was certified before.
  assert.equal(await nameOf(c, ada), undefined);
  await ic.ticks(2);
  assert.equal(await nameOf(c, ada), 'Ada');
  // Another timer that the same part sets comes first.
  await assert.rejects(c.as(alan).trapsLater('Alan', 1n, [50n * second]), failure(/later/));
  // So does a change of another variable, which certifies both.
  await c.setLastHash(new Uint8Array([1]));
  assert.equal(await nameOf(c, alan), 'Alan');
  await ic.ticks(2);
  assert.deepEqual(await c.getRings(), []);
  await ic.advance(60n * second); await ic.ticks(3);
  assert.deepEqual(await c.getRings(), [50n * second]);
  await ic.advance(60n * second); await ic.ticks(3);
  assert.deepEqual(await c.getRings(), [50n * second, 100n * second]);
  assert.equal(await nameOf(c, alan), 'Alan');
  // An upgrade in that moment.
  await assert.rejects(c.as(ada).trapsLater('Ada Lovelace', 1n, []), failure(/later/));
  await c.upgrade();
  assert.equal(await nameOf(c, ada), 'Ada Lovelace');
  // However many changes there are, they need no stack, and only one hash of each variable.
  await c.setPage(new Uint8Array(1_000_000));
  await assert.rejects(c.as(ada).trapsLater('Ada', 50_000n, []), failure(/later/));
  await ic.ticks(2);
  assert.equal(await nameOf(c, ada), 'Ada');
});

test('a snapshot that was taken while something waited', async () => {
  await setTime();
  const c = await make(), options = { effective: { CanisterId: Buffer.from(c.id.toUint8Array()).toString('base64') } };
  const manage = (method, fields = {}, values = {}, result) =>
    ic.manage(method, IDL.Record({ canister_id: IDL.Principal, ...fields }), { canister_id: c.id, ...values }, result, options);
  await assert.rejects(c.as(ada).trapsLater('Ada', 1n, []), failure(/later/));
  await manage('stop_canister');
  const { id } = await manage('take_canister_snapshot', { replace_snapshot: IDL.Opt(IDL.Vec(IDL.Nat8)) }, { replace_snapshot: [] }, IDL.Record({ id: IDL.Vec(IDL.Nat8) }));
  await manage('start_canister'); await ic.ticks(2);
  assert.equal(await nameOf(c, ada), 'Ada');
  await manage('stop_canister');
  await manage('load_canister_snapshot', { snapshot_id: IDL.Vec(IDL.Nat8) }, { snapshot_id: id });
  await manage('start_canister'); await ic.ticks(2);
  // The system has not called again. The next change makes it do that, in `finally` as well.
  assert.equal(await nameOf(c, ada), undefined);
  await assert.rejects(c.as(alan).trapsLater('Alan', 1n, []), failure(/later/));
  await ic.ticks(2);
  assert.deepEqual([await nameOf(c, ada), await nameOf(c, alan)], ['Ada', 'Alan']);
});

test('calls that trap in every round do not keep timers from running', async () => {
  const c = await make();
  for (const n of [10n, 20n]) await c.ringAfter(n * second);
  for (let i = 0; i < 30; i++) {
    await c.submit.trapsLater('Eve', 1n, []);
    await ic.advance(second); await ic.tick();
  }
  assert.deepEqual(await c.getRings(), [10n * second, 20n * second]);
});

test('the same by hand, in a canister with a timer of its own', async () => {
  await setTime();
  const c = await make({ program: 'CertifiedByHand' }), never = 0n;
  const inSeconds = async n => await ic.time() + n * second;
  const first = await inSeconds(20n), earlier = await inSeconds(10n);
  assert.equal(await c.wakeMe(first), never);
  await assert.rejects(c.as(ada).trapsLater('Ada', 50_000n, []), failure(/later/));
  await assert.rejects(nameOf(c, ada), /does not belong/);
  await ic.ticks(2);
  assert.equal(await nameOf(c, ada), 'Ada');
  assert.equal(await c.getRung(), 0n);
  // The canister sees its own times only.
  assert.equal(await c.wakeMe(first), first);
  await assert.rejects(c.as(alan).trapsLater('Alan', 1n, [earlier]), failure(/later/));
  assert.equal(await c.getTimerBefore(), first);
  assert.equal(await c.wakeMe(earlier), earlier);
  await ic.ticks(2);
  assert.equal(await nameOf(c, alan), 'Alan');
  assert.equal(await c.getRung(), 0n);
  await ic.advance(10n * second); await ic.ticks(3);
  assert.equal(await c.getRung(), 1n);
  assert.equal(await c.wakeMe(never), never);
  // A heartbeat comes first and certifies, in the round in which the system calls for that as well.
  await c.setBeating(true);
  const later = await inSeconds(10n);
  await c.wakeMe(later);
  for (let i = 0; i < 5; i++) { await c.submit.trapsLater('Ada', 1n, []); await ic.tick(); }
  await ic.ticks(3);
  assert.equal(await c.getRung(), 1n);
  assert.equal(await c.wakeMe(later), later);
  await ic.advance(10n * second); await ic.ticks(3);
  assert.equal(await c.getRung(), 2n);
  await c.setBeating(false);
  // An ordinary change comes before or after the trap, or in the same round. What waits must not undo it.
  for (const rounds of [1, 2, 3]) {
    const name = `after ${rounds} rounds`;
    await c.as(ada).submit.trapsLater(name, 1n, []); await ic.ticks(rounds);
    await c.as(alan).submit.setName(name); await ic.ticks(4);
    assert.deepEqual([await nameOf(c, ada), await nameOf(c, alan)], [name, name]);
  }
  // Its time comes while something waits, and it cannot call itself, because as many calls are open as the system allows.
  await c.wakeMe(await inSeconds(10n));
  await c.submit.deep(500n); await ic.ticks(10);
  await assert.rejects(c.as(ada).trapsLater('Ada Lovelace', 1n, []), failure(/later/));
  await assert.rejects(nameOf(c, ada), /does not belong/);
  await ic.advance(10n * second); await ic.ticks(3);
  assert.equal(await nameOf(c, ada), 'Ada Lovelace');
  assert.equal(await c.getRung(), 3n);
});

test('a timer whose time comes while something waits rings once, or not if the time is moved', async () => {
  await setTime();
  const c = await make({ program: 'CertifiedByHand' }), never = 0n;
  const inSeconds = async n => await ic.time() + n * second;
  for (const rounds of [0, 1, 0, 2]) {
    const soon = await inSeconds(10n), rung = await c.getRung();
    await c.wakeMe(soon);
    await assert.rejects(c.as(ada).trapsLater('Ada', 1n, []), failure(/later/));
    await ic.advance(10n * second); await ic.ticks(rounds);
    const before = await c.wakeMe(await inSeconds(1_000n));
    await ic.ticks(4);
    // Either its code has run before that, or it does not run.
    assert.deepEqual([before, await c.getRung(), await c.getRungEarly()], before ? [soon, rung, 0n] : [never, rung + 1n, 0n]);
  }
  // In a busy subnet the system calls again before the canister's call to itself comes back.
  const rung = await c.getRung();
  await c.wakeMe(await inSeconds(10n));
  await assert.rejects(c.as(ada).trapsLater('Ada', 1n, []), failure(/later/));
  await ic.advance(10n * second);
  for (let i = 0; i < 6; i++) await c.submit.burn();
  await ic.ticks(8);
  assert.equal(await c.getRung(), rung + 1n);
});

test('a trap in the code of a timer does not undo what is certified', async () => {
  await setTime();
  const c = await make({ program: 'CertifiedByHand' }), inSeconds = async n => await ic.time() + n * second;
  await c.setBroken(true);
  // Both have come: what waits, and the canister's own time. In some of the next rounds something waits again, or in none.
  for (const calls of [0, 1, 2]) {
    const name = `Ada ${calls}`;
    await c.wakeMe(await inSeconds(10n));
    await assert.rejects(c.as(ada).trapsLater(name, 1n, []), failure(/later/));
    await ic.advance(10n * second);
    for (let i = 0; i < calls; i++) { await c.as(alan).submit.trapsLater(name, 1n, []); await ic.tick(); }
    await ic.ticks(4);
    assert.deepEqual([await nameOf(c, ada), await nameOf(c, alan)], [name, calls ? name : undefined]);
    // The code has run once for each time.
    const traps = (await c.logs()).filter(line => line.includes('the bell is broken'));
    assert.equal(traps.length, calls + 1);
  }
  // The timer has trapped before.
  await assert.rejects(c.as(ada).trapsLater('Ada Lovelace', 1n, []), failure(/later/));
  await ic.ticks(3);
  assert.equal(await nameOf(c, ada), 'Ada Lovelace');
  // The system calls once for each time, and does not repeat what has trapped.
  await c.wakeMe(await inSeconds(10n));
  await ic.advance(10n * second); await ic.ticks(3);
  await c.setBroken(false);
  await assert.rejects(c.as(ada).trapsLater('Ada', 1n, []), failure(/later/));
  await c.as(alan).setName('Alan');
  await ic.ticks(3);
  assert.deepEqual([await nameOf(c, ada), await nameOf(c, alan), await c.getRung(), await c.wakeMe(0n)], ['Ada', 'Alan', 0n, 0n]);
});
