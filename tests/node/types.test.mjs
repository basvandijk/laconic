// Values of all types, between DFINITY's JavaScript library and Lean. `tests/Tests/Codec.lean` compares the
// codec with the specification in depth; this shows that it works in a canister, and that the .did
// file says what the canister speaks.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { both, canister, failure, IDL, Principal, replica, user } from './replica.mjs';

const [program, large] = await Promise.all([canister('Types'), both('ManyFields')]);
const ic = await replica(), c = await ic.deploy(program);

// The same values every time.
let state = 12345;
const below = n => { state = (Math.imul(state, 1103515245) + 12345) >>> 0; return (state >>> 8) % n; };
const bits = n => { let x = 0n; for (let i = 0; i < n; i += 16) x = x << 16n | BigInt(below(65536)); return x & (1n << BigInt(n)) - 1n; };
const texts = ['', 'a', 'héllo', '日本語', '😀', 'two\nlines', '"quoted"\\', '\u0000'];
const float = new DataView(new ArrayBuffer(8));

/** Makes a value of a type. */
class Random extends IDL.Visitor {
  visitType() { throw new Error('a type without values here'); }
  visitNull() { return null; }
  visitReserved() { return null; }
  visitBool() { return below(2) === 1; }
  visitText() { return texts[below(texts.length)].repeat(1 + below(3)); }
  visitNat() { return bits([1, 7, 8, 32, 64, 200, 1000][below(7)]); }
  visitInt() { return (below(2) ? -1n : 1n) * bits([1, 6, 7, 32, 64, 200][below(6)]); }
  visitFixedNat(t) { const n = [bits(t._bits), 0n, (1n << BigInt(t._bits)) - 1n][below(3)]; return t._bits <= 32 ? Number(n) : n; }
  visitFixedInt(t) { const n = BigInt.asIntN(t._bits, [bits(t._bits), 1n << BigInt(t._bits - 1), -1n][below(3)]); return t._bits <= 32 ? Number(n) : n; }
  visitFloat(t) {
    float.setBigUint64(0, bits(64));
    const x = [t._bits === 32 ? float.getFloat32(0) : float.getFloat64(0), 0, -0, Infinity, NaN, 1.5][below(6)];
    return x;
  }
  visitPrincipal() { return Principal.fromUint8Array(new Uint8Array(Array.from({ length: below(30) }, () => below(256)))); }
  visitVec(t, element, depth) {
    const items = Array.from({ length: depth > 4 ? 0 : below(5) }, () => element.accept(this, depth + 1));
    return element instanceof IDL.Nat8.constructor && element._bits === 8 ? new Uint8Array(items)
      : element instanceof IDL.Nat16.constructor && element._bits === 16 ? new Uint16Array(items) : items;
  }
  visitOpt(t, inner, depth) { return depth > 4 || below(3) === 0 ? [] : [inner.accept(this, depth + 1)]; }
  visitRecord(t, fields, depth) { return Object.fromEntries(fields.map(([name, type]) => [name, type.accept(this, depth + 1)])); }
  visitTuple(t, components, depth) { return components.map(type => type.accept(this, depth + 1)); }
  visitVariant(t, fields, depth) {
    const [name, type] = depth > 4 ? fields[0] : fields[below(fields.length)];
    return { [name]: type.accept(this, depth + 1) };
  }
  visitRec(t, type, depth) { return type.accept(this, depth); }
  visitFunc() { return [this.visitPrincipal(), texts[1 + below(texts.length - 1)]]; }
  visitService() { return this.visitPrincipal(); }
}

const types = Object.fromEntries(program.service._fields);
for (const name of Object.keys(types).filter(name => !name.startsWith('costOf') && !['units', 'nothing', 'set', 'map', 'shown', 'shadowed', 'known', 'readNest', 'nulls', 'wide'].includes(name))) {
  test(`${name}: ${types[name].argTypes.map(type => type.display()).join(', ').slice(0, 90)}`, async () => {
    await Promise.all(Array.from({ length: 25 }, async () => {
      const values = types[name].argTypes.map(type => type.accept(new Random(), 0));
      const result = await c[name](...values);
      assert.deepEqual(result, values.length === 1 ? values[0] : values);
    }));
  });
}

for (const program of large) {
  test(`types with many fields, levels or alternatives, in a canister with ${program.addressBits}-bit addresses`, async () => {
    // The network refuses a module with a function that is too complex, so that this can be installed says the most.
    const c = await ic.deploy(program), { options, mixed } = Object.fromEntries(program.service._fields);
    for (let i = 0; i < 5; i++) {
      const [some, all] = [options, mixed].map(({ argTypes: [type] }) => type.accept(new Random(), 0));
      assert.deepEqual(await c.options(some), some);
      assert.deepEqual(await c.mixed(all), all);
    }
    const numbers = Object.fromEntries(Array.from({ length: 60 }, (_, i) => [`f${i}`, BigInt(i)]));
    assert.deepEqual(await c.numbers(numbers), numbers);
    await assert.rejects(c.numbers({ ...numbers, f59: 1000n }), failure(/x: f59 < 1000 does not hold/));
    // The sender may leave out what is optional, and send more.
    const fields = { f7: IDL.Nat, f198: IDL.Nat, f200: IDL.Text };
    const reply = await c.pic.query(c.id, 'options', new Uint8Array(IDL.encode([IDL.Record(fields)], [{ f7: 7n, f198: 198n, f200: 'more' }])));
    const [read] = IDL.decode(options.retTypes, reply);
    assert.deepEqual(Object.entries(read).filter(([, value]) => value.length), [['f7', [7n]], ['f198', [198n]]]);
    const level = i => i ? { first: level(i - 1), second: level(i - 1), third: i < 3 ? [level(i - 1)] : [] } : 7n;
    assert.deepEqual(await c.levels(level(12)), level(12));
    assert.deepEqual(await c.nested(level(12)), level(12));
    const events = Array.from({ length: 64 }, (_, i) => ({ [`event${i}`]: { number: BigInt(i), text: `${i}`, other: i % 2 ? [BigInt(i)] : [] } }));
    assert.deepEqual(await c.events(events), events);
    // All cases, and for each the numbers next to its own, which the type does not have unless they are those of other cases.
    const hash = name => [...name].reduce((h, c) => (h * 223 + c.charCodeAt(0)) % 2 ** 32, 0);
    const colors = Array.from({ length: 300 }, (_, i) => [hash(`color${i}`), `color${i}`]), names = new Map(colors);
    const ids = [...new Set(colors.flatMap(([id]) => [id - 1, id, id + 1]))];
    const Sent = IDL.Variant(Object.fromEntries(ids.map(id => [`_${id}_`, IDL.Null])));
    const colored = await c.pic.query(c.id, 'colors', new Uint8Array(IDL.encode([IDL.Vec(IDL.Opt(Sent))], [ids.map(id => [{ [`_${id}_`]: null }])])));
    assert.deepEqual(IDL.decode(Object.fromEntries(program.service._fields).colors.retTypes, colored)[0], ids.map(id => names.has(id) ? [{ [names.get(id)]: null }] : []));
  });
}

test('maps and sets', async () => {
  const account = { owner: user(1), subaccount: [new Uint8Array(32)] };
  assert.deepEqual(await c.map([['b', account], ['a', { ...account, subaccount: [] }], ['b', { ...account, subaccount: [] }]]),
    [['a', { ...account, subaccount: [] }], ['b', { ...account, subaccount: [] }]]);
  assert.deepEqual(await c.set([5n, 1n, 5n, 3n]), [1n, 3n, 5n]);
  // Many entries: in the order of their keys, as a canister sends them, and with one that is twice there, or late.
  const entries = Array.from({ length: 1000 }, (_, i) => [String(i).padStart(4, '0'), { owner: user(i % 7), subaccount: [] }]);
  for (const sent of [entries, entries.toReversed(), entries.toSpliced(700, 0, entries[699]), [...entries.toSpliced(3, 1), entries[3]]])
    assert.deepEqual(await c.map(sent), entries);
});

test('elements that come in their order are not searched for their place', async () => {
  const elements = Array.from({ length: 10_000 }, (_, i) => BigInt(i));
  const [ascending, descending] = await Promise.all([elements, elements.toReversed()].map(set => c.costOfSet(new Uint8Array(IDL.encode([IDL.Vec(IDL.Nat)], [set])))));
  assert.ok(3n * ascending < descending, `${ascending} instructions, and ${descending} in the opposite order`);
});

test('the types of references are compared once', async () => {
  const { Nat, Null, Vec, Opt, Rec, Record, Func } = IDL, many = (n, x) => Array(n).fill(x), method = [Principal.managementCanister(), 'm'];
  /** The instructions for each byte of a message. */
  const cost = async (name, type, value) => {
    const message = new Uint8Array(IDL.encode([type], [value]));
    return Number(await c[name](message)) / message.length;
  };
  const Page = Rec(), Account = Rec();
  Page.fill(Record({ items: Vec(Nat), next: Opt(Func([Nat], [Page], ['query'])) }));
  // Methods with different types, which have one with 5,000 fields in common.
  Account.fill(Record({ owner: IDL.Principal, subaccount: Opt(Vec(IDL.Nat8)), ...Object.fromEntries(many(5000, Null).map((type, i) => [`_${i}_`, type])) }));
  let Methods = Null, methods = [];
  for (let i = 0; i < 200; i++) {
    Methods = Record({ method: Func([Account, ...many(i, Null)], [Nat], ['query']), more: Opt(Methods) });
    methods = [{ method, more: methods }];
  }
  const costs = await Promise.all([
    cost('costOfMethod', Vec(Func([Nat, ...many(10_000, Null)], [Nat], ['query'])), many(10_000, method)),
    cost('costOfPages', Vec(Page), many(5000, { items: [], next: [method] })),
    cost('costOfMethods', Methods, methods[0])]);
  assert.ok(costs.every(cost => cost < 4000), `${costs.map(Math.round)} instructions for each byte`);
});

test('a type that another one represents costs as much as that', async () => {
  const message = new Uint8Array(IDL.encode([IDL.Vec(IDL.Nat)], [Array.from({ length: 10_000 }, (_, i) => BigInt(i))]));
  const [numbers, users, ids] = await Promise.all(['costOfNumbers', 'costOfUsers', 'costOfUserIds'].map(async name => (await c[name](message)).map(Number)));
  /** How many times as much it takes, to read or to write. */
  const times = costs => Math.max(...costs.map((cost, i) => cost / numbers[i]));
  assert.ok(times(users) < 1.05, `${users} instructions instead of ${numbers}`);
  // Here the function that reads one of them is called for each.
  assert.ok(times(ids) < 2, `${ids} instructions instead of ${numbers}`);
});

test('parameters without a name, or with that of another one', async () => {
  assert.match(program.did, /units : \(null, reserved, x : nat\) -> /);
  assert.match(program.did, /shadowed : \(nat, bool, y : nat\) -> /);
  assert.equal(await c.shadowed(1n, true, 5n), 5n);
});

test('a parameter whose name has a space, without the marks that Lean needs around it', async () => {
  assert.match(program.did, /spaced : \("a b" : nat\) -> /);
  await assert.rejects(c.pic.query(c.id, 'spaced', new Uint8Array(IDL.encode([IDL.Text], ['x']))), /arguments cannot be read: a b: /);
});

test('values that say nothing', async () => {
  assert.equal(await c.units(null, 'anything at all', 5n), 5n);
  assert.equal(await c.nothing(), undefined);
});

test('long vectors that the canister does not know', async () => {
  const n = 200_000, many = value => Array.from({ length: n }, () => value);
  for (const [type, value] of [[IDL.Nat, 1n], [IDL.Nat8, 1], [IDL.Opt(IDL.Bool), [true]], [IDL.Tuple(IDL.Nat, IDL.Text), [1n, 'a']],
    [IDL.Variant({ a: IDL.Null, b: IDL.Nat }), { b: 1n }], [IDL.Vec(IDL.Nat), [1n, 2n]]]) {
    const message = IDL.encode([IDL.Record({ known: IDL.Nat, more: IDL.Vec(type) })], [{ known: 7n, more: many(value) }]);
    const result = await c.pic.query(c.id, 'known', new Uint8Array(message));
    assert.deepEqual(IDL.decode([IDL.Nat], result), [7n], type.display());
  }
});

const leb = n => n < 128 ? [n] : [n % 128 + 128, ...leb(Math.floor(n / 128))];
const Nest = IDL.Rec();
Nest.fill(IDL.Record({ inside: IDL.Vec(Nest) }));
/** Sends a message of so many bytes to `readNest`. It begins with `levels` arrays in one another, each of which claims to have `claim` elements. */
async function readNest(id, levels, claim, size) {
  const start = new Uint8Array(IDL.encode([Nest], [{ inside: [] }])).slice(0, -1);
  const message = new Uint8Array(size ?? start.length + levels + 1);
  message.set([...start, ...Array(levels).fill(leb(claim)).flat()]);
  return IDL.decode([IDL.Text], await ic.update(id, 'readNest', new Uint8Array(IDL.encode([IDL.Vec(IDL.Nat8)], [message]))))[0];
}

test('a message gets memory for no more values than it has bytes', async () => {
  // Room for 1.9 million values takes 15 MB. The rest of the message is zeros, which are as many empty arrays. With them the heap has up to 78 MiB.
  await Promise.all([32, 1022, 8190, 1_900_000].map(async claim => {
    const { id } = await ic.deploy(program, { settings: { wasm_memory_limit: [100n << 20n] } });
    assert.match(await readNest(id, 2000, claim, 1_900_000), /^malformed Candid at byte \d+: (LEB128 runs past the end of the input|\d+ bytes after the last value)$/, `${claim}`);
  }));
});

/** A message of 1.9 MB: `count` arrays of 1,022 elements, and then a text that the method does not know. `types` are entries of the type table,
 * of which the last is the type of these arrays, and `element` has the bytes of an element. */
function arrays(count, types, element) {
  const inner = new Uint8Array([...leb(1022), ...Array(1022).fill(element).flat()]), n = types.length;
  const start = [...new TextEncoder().encode('DIDL'), n + 1, ...types.flat(), 0x6d, n - 1, 2, n, 0x71, ...leb(count)], end = start.length + count * inner.length;
  const bytes = new Uint8Array(1_900_000);
  bytes.set(start);
  for (let i = 0; i < count; i++) bytes.set(inner, start.length + i * inner.length);
  bytes.set(leb(bytes.length - end - 3), end);
  return bytes;
}

test('nulls get no more memory than if they had a byte', async () => {
  const { id } = await ic.deploy(program, { settings: { wasm_memory_limit: [50n << 20n] } });
  const message = count => arrays(count, [[0x6d, 0x7f]], []);
  assert.deepEqual(IDL.decode([IDL.Nat], await ic.update(id, 'nulls', message(1990))), [1990n]);
  await assert.rejects(ic.update(id, 'nulls', message(2000)), /more values than the limit/);
});

test('fields that the sender leaves out cannot fill the heap', async () => {
  const { id } = await ic.deploy(program, { settings: { wasm_memory_limit: [150n << 20n] } });
  // Records with one byte, in a field that the method does not know.
  const message = count => arrays(count, [[0x6c, 1, 0, 0x7e], [0x6d, 0]], [1]);
  assert.deepEqual(IDL.decode([IDL.Nat], await ic.update(id, 'wide', message(960))), [960n]);
  await assert.rejects(ic.update(id, 'wide', message(970)), /more values than the limit/);
});

test('types take no more memory than they need', async () => {
  const many = byte => [...leb(511), ...Array(511).fill(byte)];
  /** Sends 3,600 such types to a canister whose heap can have so many MiB. */
  const send = async (limit, type) => {
    const { id } = await ic.deploy(program, { settings: { wasm_memory_limit: [limit << 20n] } });
    return ic.update(id, 'nulls', Uint8Array.from([...new TextEncoder().encode('DIDL'), ...leb(3602), 0x6d, 0x7f, 0x6d, 0, ...Array(3600).fill(type).flat(), 1, 1, 0]));
  };
  // Functions with 511 arguments take 60 MiB. An array that has grown to that size has room for 1,022, and then it would be 76.
  assert.deepEqual(IDL.decode([IDL.Nat], await send(68n, [0x6a, ...many(0x7f), 0, 0])), [0n]);
  // With as many annotations it is 24 MiB, and would be 44. A function can have only one, but that is checked after all types have been read.
  await assert.rejects(send(34n, [0x6a, 0, 0, ...many(1)]), /the type table is not well formed/);
});

test('values that are 7,200 levels deep', async () => {
  // This must not become less. Otherwise a new version of a canister could not read the state of the old one.
  assert.equal(await readNest(c.id, 7200, 1), 'a nest');
});

test('sizes and indices with a million digits', async () => {
  // To count down from such a number, or to write it into the error, would take more than the 5 billion instructions of a query.
  // The field `more`, which the canister does not know, comes before `known`.
  const known = [...new Uint8Array(IDL.encode([IDL.Record({ known: IDL.Nat, more: IDL.Vec(IDL.Nat) })], [{ known: 7n, more: [] }]))].slice(4, -2);
  const end = /at byte 1900000: S?LEB128 runs past the end/;
  // What comes before the number, the error, the number's last digit, and what comes after it, again and again.
  for (const [method, start, error, last = 1, after = [0]] of [
    ['text', [0, 1, 0x71], /: about 2\^6300000 bytes run past the end/], ['blob', [1, 0x6d, 0x7b, 1, 0], /at byte 1900000: 1 bytes run past the end/],
    ['principal', [0, 1, 0x68, 1], /a principal of about 2\^6300000 bytes/], ['known', known, end],
    ['error', [1, 0x6b, 1, 5, 0x7f, 1, 0], /variant index about 2\^6300000 /], ['lists', [1, 0x6d, 0x7c, 2, 0, 0], end],
    // In the header: the numbers of types, of values and of fields, two opcodes, and the id of a field.
    ['nat', [], end, 1, [0x6e, 0x7d]], ['nat', [0], end], ['nat', [1, 0x6c], end, 1, [0, 0x7f]], ['nat', [0, 1], /opcode about -2\^6300000 where/, 0x7e],
    ['nat', [1], /opcode about 2\^6300000 is/], ['nat', [1, 0x6c, 1], /field id about 2\^6300000 /]]) {
    const message = new Uint8Array(1_900_000), before = [...new TextEncoder().encode('DIDL'), ...start], next = before.length + 900_001;
    message.fill(255, before.length, next - 1).set(before);
    message[next - 1] = last;
    for (let i = next; i < message.length; i++) message[i] = after[(i - next) % after.length];
    await assert.rejects(ic.query(c.id, method, message), error, `${method} ${start}`);
  }
});

test('the values are the same in Lean', async () => {
  const numbers = { n8: 255, n16: 65535, n32: 4294967295, n64: 18446744073709551615n, i8: -128, i16: -32768, i32: -2147483648, i64: -9223372036854775808n,
    f32: 0.5, f64: -1.25, nat: 10n ** 30n, int: -(10n ** 30n), bool: true };
  const text = await c.shown(numbers, { GenericError: { error_code: 7n, message: 'why' } }, { owner: Principal.fromText('ryjl3-tyaaa-aaaaa-aaaba-cai'), subaccount: [new Uint8Array([1, 171])] });
  assert.equal(text.replace(/\s+/g, ' '), '{ n8 := 255, n16 := 65535, n32 := 4294967295, n64 := 18446744073709551615, i8 := -128, i16 := -32768, i32 := -2147483648, '
    + 'i64 := -9223372036854775808, f32 := 0.500000, f64 := -1.250000, nat := 1000000000000000000000000000000, int := -1000000000000000000000000000000, bool := true } '
    + 'TransferError.GenericError 7 "why" { owner := principal! "ryjl3-tyaaa-aaaaa-aaaba-cai", subaccount := some hex! "01ab" }');
});

test('a message that does not fit is refused, and says where', async () => {
  const { pic, id } = c;
  const send = (...args) => pic.query(id, 'account', new Uint8Array(IDL.encode(...args)));
  await assert.rejects(send([IDL.Text], ['x']), /arguments cannot be read.*x: .*record/s);
  await assert.rejects(send([IDL.Record({ owner: IDL.Text })], [{ owner: 'x' }]), /arguments cannot be read.*owner/s);
  await assert.rejects(pic.query(id, 'account', new Uint8Array([1, 2, 3])), /not a Candid message/);
});
