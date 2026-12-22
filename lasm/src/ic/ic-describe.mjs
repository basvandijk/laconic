// Reading the metadata a canister declares (docs/IC.md): the program is started once at
// build time, on a stand-in for the System API, and asked for its custom sections
// (lasm_ic.c lasm_ic_describe). This also shows at build time that its initializers run.

/** A System API with nothing behind it: queries of the environment answer with nothing or
 * zero, and whatever would have an effect outside the program fails. The addresses and sizes
 * of a 64-bit module are BigInts. */
function standInSystemApi(module, memory, zero) {
  const text = (address, size) => new TextDecoder().decode(new Uint8Array(memory().buffer, Number(address), Number(size)));
  const zero128 = address => { new Uint8Array(memory().buffer, Number(address), 16).fill(0); };
  const printed = [];
  const known = {
    debug_print(address, size) { printed.push(text(address, size)); },
    trap(address, size) { throw new CanisterTrap(text(address, size)); },
    canister_cycle_balance128: zero128, canister_liquid_cycle_balance128: zero128,
    time: () => 0n, canister_version: () => 0n, performance_counter: () => 0n, stable64_size: () => 0n, msg_deadline: () => 0n,
    canister_status: () => 1, in_replicated_execution: () => 1, subnet_self_node_count: () => 0, is_controller: () => 0,
    env_var_count: () => zero, env_var_name_exists: () => 0, data_certificate_present: () => 0, msg_reject_code: () => 0,
  };
  const imports = {};
  for (const { module: from, name } of WebAssembly.Module.imports(module))
    (imports[from] ??= {})[name] = known[name] ?? (name.endsWith('_size') ? () => zero : name.endsWith('_copy') ? () => {} : () => {
      throw new CanisterTrap(`ic0.${name} was called by an initializer. While Lasm reads a canister's metadata there is no Internet Computer `
        + 'behind the System API: make this call from an entry point, for example canister_init');
    });
  return { imports, printed };
}
class CanisterTrap extends Error {}

/** The custom sections the module declares: [{ name, content }]. */
export function describeModule(bytes, { addressBits = 32 } = {}) {
  const module = new WebAssembly.Module(bytes), wide = addressBits === 64;
  let instance;
  const { imports, printed } = standInSystemApi(module, () => instance.exports.memory, wide ? 0n : 0);
  instance = new WebAssembly.Instance(module, imports);
  let at;
  try { at = instance.exports.lasm_ic_describe(); }
  catch (error) {
    throw new Error('The canister stopped while it was started at build time to read its metadata: '
      + `${error instanceof CanisterTrap ? error.message : `${error.name}: ${error.message}`}${printed.length ? `\n${printed.join('\n')}` : ''}`);
  }
  const view = new DataView(instance.exports.memory.buffer);
  const start = wide ? Number(view.getBigUint64(Number(at), true)) : view.getUint32(at >>> 0, true), sections = [];
  let position = start + 4;
  const take = () => {
    const size = view.getUint32(position, true), from = position + 4;
    position = from + size;
    return Buffer.from(instance.exports.memory.buffer.slice(from, position));
  };
  for (let count = view.getUint32(start, true); count--;) sections.push({ name: take().toString('utf8'), content: take() });
  checkSections(sections);
  return sections;
}

/** The interface specification's limits on metadata (canister interface, "WebAssembly module requirements"). */
function checkSections(sections) {
  const seen = new Set();
  let size = 0;
  for (const { name, content } of sections) {
    const match = /^icp:(?:public|private) (.*)$/s.exec(name);
    if (!match) throw new Error(`The metadata section ${JSON.stringify(name)} must be named "icp:public <name>" or "icp:private <name>"`);
    if (seen.has(match[1])) throw new Error(`Two metadata sections are named ${JSON.stringify(match[1])}`);
    seen.add(match[1]);
    size += Buffer.byteLength(match[1]) + content.length;
  }
  if (sections.length > 16) throw new Error(`A canister can have at most 16 metadata sections, not ${sections.length}`);
  if (size > 1048576) throw new Error(`A canister's metadata can have at most 1 MiB in total, not ${size} bytes`);
}
