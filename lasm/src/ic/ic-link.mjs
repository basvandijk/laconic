// The Internet Computer link (docs/IC.md): the Node build's application objects relinked
// with the edge runtime's single-threaded Lean runtime and Lasm's C host for canisters
// (lasm_ic.c) into a module that imports nothing but the System API ("ic0"). The steps
// are the WASI link's (src/wasi/wasi-link.mjs), with two differences: the exports are
// generated from the program's canister_* symbols (ic-entries.mjs), and the program is
// run once, on stub imports, to read the metadata it declares.
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { basename, join } from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { executableName } from '../platform.mjs';
import { glueLinkFlags } from '../lasm-library.mjs';
import { emscriptenResponseFile } from '../link-driver/link.mjs';
import { testUnoptimized } from '../test-switches.mjs';
import { lowerAtomics, moduleImports, keepExports } from '../wasi/lower-atomics.mjs';
import { systemLibraries, inputFeatures, readResponse } from '../wasi/wasi-link.mjs';
import { targetStampObject, targetStampSource } from '../target-stamp.mjs';
import { mimallocSettings, mimallocSources, mimallocClangArguments, mimallocUnits } from '../mimalloc/mimalloc.mjs';
import { canisterEntries, entriesSource } from './ic-entries.mjs';
import { describeModule } from './ic-describe.mjs';

const here = fileURLToPath(new URL('./', import.meta.url));
const hostSources = ['lasm_ic_slots.c', 'lasm_ic.c', 'lasm_ic_libc.c', 'lasm_ic0.c'];
/** The System API for Lean code: linked into every build of a program that declares it. */
export const icGlueSource = join(here, 'lasm_ic0_lean.c');
/** Every file whose contents decide the program: part of its cache identity. */
export const icSources = [...hostSources, 'lasm_ic0_lean.c', 'lasm_ic_mimalloc.c', 'lasm_ic.h', 'ic0.h', 'ic-link.mjs', 'ic-entries.mjs', 'ic-describe.mjs', '../wasi/lower-atomics.mjs',
  ...mimallocSources.map(file => `../mimalloc/${file}`)];

/** The C stack holds Lean's address-taken locals; recursion is bounded by the
 * replica's own limit on the Wasm stack first. The module may use all of the heap that the
 * replica gives it: 4 GiB, or with 64-bit addresses (`wasm64`) 18 GiB at the end of 2026.
 * Then it declares no maximum, so that the replica's holds, and `maximumMiB` is what the
 * memory manager's page map covers: 35 bits.
 *
 * The replica refuses a module with a function that is too complex. By default wasm-opt inlines a
 * function that has only one caller, whatever its size, and so makes such a function of many that
 * are not: one that reads a structure, with all that reads its parts, and theirs. Here a function
 * of more than 3000 expressions stays one, since a call costs next to nothing then, and nothing is
 * inlined into a function that has grown to 100 kB. With 2000 instead of 3000, values could not be
 * nested as deeply, since more of the functions that read them have a frame of their own. */
export const icLinkSettings = wasm64 => ({ stackMiB: 1, initialMiB: 4,
  optimize: ['-O3', '--one-caller-inline-max-function-size=3000', '--inline-max-combined-binary-size=100000'],
  ...(wasm64 ? { addressBits: 64, maximumMiB: 32768, mimalloc: { ...mimallocSettings, addressBits: 35 } }
    : { addressBits: 32, maximumMiB: 4096, mimalloc: mimallocSettings }) });

/** toolchain: provisionLinkToolchain()'s result; linkWork: the Node build's kept link
 * directory (link.rsp, objects); out: a work directory; settings: icLinkSettings(). Returns
 * the linked program and the custom sections it declares. */
export function linkIcProgram({ toolchain, nodeRuntime, edge, linkWork, out, settings, verbose = false }) {
  const MiB = 1048576;
  if (!edge.sysroot) throw new Error('This edge runtime has no system libraries; the Internet Computer link needs them');
  const tool = name => join(toolchain.prefix, 'bin', executableName(name));
  const stdio = verbose ? ['ignore', 'inherit', 'inherit'] : ['ignore', 'pipe', 'pipe'];
  const run = (name, args) => execFileSync(tool(name), args, { env: toolchain.env, stdio, timeout: 1_800_000, maxBuffer: 256 << 20, windowsHide: true });
  mkdirSync(out, { recursive: true });
  const sysroot = join(toolchain.cache, 'sysroot');
  const compile = (source, name, ...flags) => {
    const object = join(out, name);
    run('clang', ['-target', 'wasm64-unknown-emscripten', `--sysroot=${sysroot}`, '-Xclang', '-iwithsysroot/include/compat',
      '-O2', '-DNDEBUG', '-DLEAN_EMSCRIPTEN', `-DLASM_IC_ADDRESS=uint${settings.addressBits}_t`, `-DLASM_IC_MAXIMUM_MEMORY=${settings.maximumMiB}`,
      '-ffunction-sections', '-fdata-sections',
      '-ffile-prefix-map=' + here + '=lasm/', '-I', join(nodeRuntime.directory, 'include'), '-I', here, ...flags, '-c', source, '-o', object]);
    return object;
  };

  // 1. The program's objects, without Lasm.JS's JavaScript glue (as in the WASI link) and
  // without the Node build's copy of the System API for Lean code.
  const nm = (file, ...options) => execFileSync(tool('llvm-nm'), ['--defined-only', ...options, '--just-symbol-name', file],
    { encoding: 'utf8', maxBuffer: 64 << 20, windowsHide: true }).split(/\r?\n/).filter(Boolean);
  const inputs = readResponse(join(linkWork, 'link.rsp'))
    .filter(arg => arg.endsWith('.o') && basename(arg) !== 'reachability.o' && !arg.endsWith('.lasm-member.o')
      || arg.startsWith('-Wl,--wrap=') && !glueLinkFlags.includes(arg))
    .filter(arg => !(arg.endsWith('.o') && nm(arg).some(symbol => symbol === 'lasm_js_available' || symbol === 'lasm_ic0_bindings')))
    .map(arg => arg.startsWith('-Wl,') ? arg.slice(4) : arg);
  const entries = canisterEntries(inputs.filter(arg => arg.endsWith('.o')).flatMap(file => nm(file, '--extern-only')));
  if (!entries.length) throw new Error('The program has no canister entry point. Export one by its C name, for example '
    + '@[export canister_query__greet] def greet : IO Unit := …');

  // 2. The host, the generated exports, mimalloc and the target stamp.
  const objects = hostSources.map(source => compile(join(here, source), source.replace(/\.c$/, '.o')));
  objects.push(compile(icGlueSource, 'lasm_ic0_lean.o', '-DLASM_IC'));
  writeFileSync(join(out, 'entries.c'), entriesSource(entries));
  objects.push(compile(join(out, 'entries.c'), 'entries.o'));
  // Of mimalloc's two parts the first is its own here, and the second (prim.c, for Emscripten's system) is Lasm's.
  for (const [source, name] of [[join(here, 'lasm_ic_mimalloc.c'), 'lasm_ic_mimalloc.o'], mimallocUnits[1]]) {
    const object = join(out, name);
    run('clang', mimallocClangArguments({ sysroot, settings: settings.mimalloc, source, object }));
    objects.push(object);
  }
  const nodeStamp = inputs.findIndex(arg => basename(arg) === targetStampObject);
  if (nodeStamp >= 0) {
    writeFileSync(join(out, 'lasm-target.c'), targetStampSource('ic'));
    inputs[nodeStamp] = compile(join(out, 'lasm-target.c'), targetStampObject);
  }

  // 3. The link. lasm_ic.c defines the functions of runtime/edge.cpp, so that member is not linked.
  const archive = name => edge.libraries[`lib${name}.a`] ?? join(nodeRuntime.directory, 'lib', `lib${name}.a`);
  const libraries = nodeRuntime.manifest.libraries.map(file => file.replace(/^lib\/lib(.+)\.a$/, '$1'))
    .filter(name => name !== 'lasmsymbols').map(archive);
  const linked = join(out, 'linked.wasm'), lowered = join(out, 'lowered.wasm'), program = join(out, 'main.wasm');
  // The callbacks' places in the table (lasm_ic_slots.c) come from its being the first object.
  const [slots, ...host] = objects;
  const linkArgs = ['-o', linked, slots, ...inputs, ...host, '--wrap=__cxa_throw', ...libraries,
    `-L${join(edge.sysroot.cache, 'sysroot', 'lib', edge.sysroot.directory)}`, ...systemLibraries.map(name => `-l${name}`),
    '-mwasm64', '--no-entry', '--stack-first', '-z', `stack-size=${settings.stackMiB * MiB}`,
    `--initial-memory=${settings.initialMiB * MiB}`, ...(settings.addressBits === 64 ? [] : [`--max-memory=${settings.maximumMiB * MiB}`]), '--table-base=1'];
  if (process.platform === 'win32') {
    const responseFile = join(out, 'wasm-ld.rsp');
    writeFileSync(responseFile, emscriptenResponseFile(linkArgs, 'win32'));
    run('wasm-ld', ['@' + responseFile]);
  } else run('wasm-ld', linkArgs);

  // 4. One thread, no exception handling, and 32-bit memory and tables unless the module is to have 64 bits.
  const lowering = [...inputFeatures, '--strip-eh', ...(settings.addressBits === 64 ? [] : ['--memory64-lowering', '--table64-lowering'])];
  const strip = ['--strip-debug', '--strip-producers', '--strip-target-features'];
  const isEntry = name => name === 'memory' || name.startsWith('canister_');
  writeFileSync(lowered, keepExports(lowerAtomics(readFileSync(linked)), name => isEntry(name) || name === 'lasm_ic_callback' || name === 'lasm_ic_describe'));
  const described = join(out, 'described.wasm');
  run('wasm-opt', [...lowering, ...strip, '-O0', lowered, '-o', described]);

  // 5. The metadata, then the program without the function that reads it, optimized. wasm-opt empties
  // functions that are only in the table and that no indirect call of their type can reach. The replica
  // calls a call's callbacks there; the export lasm_ic_callback stands for it until the end.
  const metadata = describeModule(readFileSync(described), settings);
  writeFileSync(lowered, keepExports(readFileSync(lowered), name => isEntry(name) || name === 'lasm_ic_callback'));
  run('wasm-opt', [...lowering, ...(testUnoptimized() ? ['-O0'] : settings.optimize), ...strip, lowered, '-o', program]);
  const bytes = keepExports(readFileSync(program), isEntry);
  checkIcModule(bytes);
  writeFileSync(program, bytes);
  return { program, bytes: bytes.length, entries: entries.map(entry => entry.export), metadata };
}

/** The module must import nothing but the System API's functions. */
export function checkIcModule(bytes) {
  const header = readFileSync(join(here, 'ic0.h'), 'utf8');
  const known = new Set([...header.matchAll(/\bic0_(\w+)\(/g)].map(match => match[1]));
  const unexpected = moduleImports(bytes).filter(i => i.module !== 'ic0' || i.kind !== 0 || !known.has(i.name));
  if (unexpected.length)
    throw new Error(`The program needs imports that the Internet Computer does not provide: ${unexpected.map(i => `${i.module}.${i.name}`).join(', ')}`);
}
