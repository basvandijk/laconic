// Adds the Internet Computer target (`lasm build --target ic`) to an installed @lasm/cli, or to a
// checkout of Lasm's repository, for a fork.
//   node apply.mjs <directory of @lasm/cli, or of the repository>
// src/ic/ and docs/IC.md are new; the edits below hook them into the files that list Lasm's targets.
// Every edit must find its text exactly once, so a Lasm it does not fit is refused, unchanged.
import { cpSync, existsSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

export const lasmVersion = '0.11.0';
const here = dirname(fileURLToPath(import.meta.url));

const edits = {
  'src/cli-names.mjs': [
    [`'wasi', 'fastly', 'wasi-http', 'browser']);`, `'wasi', 'fastly', 'wasi-http', 'ic', 'browser']);`],
    [`export const targetAliases = { `, `export const targetAliases = { icp: 'ic', canister: 'ic', 'internet-computer': 'ic', `],
  ],
  'src/cli-arguments.mjs': [
    ['[--suspend none|jspi] [--bundler]\n', '[--suspend none|jspi] [--bundler] [--wasm64]\n'],
    ['Profiles: lasm build makes release builds', '--wasm64 (ic): 64-bit addresses, for a heap of 18 GiB instead of 4, at twice the price per instruction.\nProfiles: lasm build makes release builds'],
    ["    // --flag=VALUE: the value is everything after `=`", "    // --wasm64 (ic): the module has 64-bit addresses, not lowered to 32 bits.\n"
      + "    if (token === '--wasm64') { result.wasm64 = true; continue; }\n    // --flag=VALUE: the value is everything after `=`"],
    ["  if (result.command === 'build') {\n    // The default target", "  if (result.wasm64 && result.target !== 'ic') throw new Error('--wasm64 applies to lasm build --target ic');\n"
      + "  if (result.command === 'build') {\n    // The default target"],
  ],
  'library/Lasm/Target.lean': [
    [`  | wasiHttp\n  | browser\n`, `  | wasiHttp\n  | ic\n  | browser\n`],
    [`  | .wasiHttp => "wasi-http"\n`, `  | .wasiHttp => "wasi-http"\n  | .ic => "ic"\n`],
  ],
  'src/notices.mjs': [
    [`'fastly', 'wasi-http']);\nexport const noticesSectionName`, `'fastly', 'wasi-http', 'ic']);\nexport const noticesSectionName`],
    [`headers.fastly = (v, label) =>`, `headers.ic = (v, label) => headers.wasi(v, label).replace("Lasm's C WASI host (MIT)", "a C host for Internet Computer canisters, made from Lasm's C WASI host (MIT)");\nheaders.fastly = (v, label) =>`],
  ],
  // Lasm keeps the initializers a program needs and replaces the others by functions that only call
  // the initializers of their module's imports, to reach the kept ones among those: thousands of
  // functions (a third of a small canister) once a macro imports Lean. The order in which the kept
  // ones run is fixed, so here the program's own initializer calls them in that order, before its
  // own calls, and the others do nothing.
  'src/application-initialization.mjs': [
    [`  const inClosure = new Set(closure), definitions = [];\n`, `  const inClosure = new Set(closure), definitions = [];
  const called = new Set(closure.flatMap(name => units.get(name).calls));
  // The kept units that a run from \`root\` initializes before it, in the order in which it finishes them.
  const keptBefore = root => {
    const seen = new Set([root]), order = [];
    const visit = name => {
      for (const call of units.get(name).calls) if (inClosure.has(call) && !seen.has(call)) { seen.add(call); visit(call); if (keep.has(call)) order.push(call); }
    };
    visit(root);
    return order;
  };
`],
    ["    if (keep.has(name)) { definitions.push(`lean_object* __wrap_${name}(uint8_t builtin) { return __real_${name}(builtin); }`); continue; }\n",
      "    if (keep.has(name)) {\n      const before = called.has(name) ? [] : keptBefore(name);\n"
      + "      if (!before.length) { definitions.push(`lean_object* __wrap_${name}(uint8_t builtin) { return __real_${name}(builtin); }`); continue; }\n"
      + "      definitions.push([`lean_object* __wrap_${name}(uint8_t builtin) {`, '  lean_object* res;',\n"
      + "        ...before.map(call => `  res = __wrap_${call}(builtin); if (lasm_initializer_failed(res)) return res;`), `  return __real_${name}(builtin);`, '}'].join('\\n'));\n"
      + "      continue;\n    }\n"
      + "    definitions.push(`lean_object* __wrap_${name}(uint8_t builtin) { (void)builtin; return lasm_initializer_ok(); }`);\n"],
    ["    const lines = [`lean_object* __wrap_${name}(uint8_t builtin) {`, '  static bool done = false;',\n"
      + "      '  if (done) return lasm_initializer_ok();', '  done = true;', '  lean_object* res;'];\n"
      + "    for (const call of units.get(name).calls) if (inClosure.has(call))\n"
      + "      lines.push(`  res = __wrap_${call}(builtin); if (lasm_initializer_failed(res)) return res;`);\n"
      + "    lines.push('  return lasm_initializer_ok();', '}');\n    definitions.push(lines.join('\\n'));\n", ''],
  ],
  // The program's modules are compiled at the same time, and into the store that Lasm keeps for its
  // own generated code, so that the canisters of a project (and other projects) share the objects of
  // the libraries they use.
  'src/application-link.mjs': [
    // With another number nothing is used that was made without copies of the C files (see below), since some of it can be wrong.
    ["update(JSON.stringify({ schema: 1, runtime: runtime.identity, linkDriver,\n      tools: sdk.toolchain ?? sdk.driverIdentity ?? null, flags:",
      "update(JSON.stringify({ schema: 2, runtime: runtime.identity, linkDriver,\n      tools: sdk.toolchain ?? sdk.driverIdentity ?? null, flags:"],
    ["  for (let index = 0; index < sources.length; index++) {\n    progress?.({ stage: `Compiling application module ${index + 1} of ${sources.length}` });\n"
      + "    const object = join(work, `module-${index}.o`);\n    // LASM_TEST_UNOPTIMIZED (src/test-switches.mjs): the program's C at -O0.\n"
      + "    compile(sources[index], object, { optimization: nodeCompile && testUnoptimized() ? probeOptimization : profile === 'dev' && nodeCompile ? devOptimization : undefined });\n"
      + "    objects.push(object);\n  }\n",
    "  progress?.({ stage: `Compiling ${sources.length} application modules` });\n"
      + "  objects.push(...sources.map((_, index) => join(work, `module-${index}.o`)));\n"
      + "  // LASM_TEST_UNOPTIMIZED (src/test-switches.mjs): the program's C at -O0.\n"
      + "  await compileAll(sources.map((source, index) => [source, objects[index]]),\n"
      + "    { optimization: nodeCompile && testUnoptimized() ? probeOptimization : profile === 'dev' && nodeCompile ? devOptimization : undefined });\n"],
  ],
  // A Lake that runs Lasm has compiled the program's modules already. It names a file with them in LASM_MODULES, the main one last:
  // { lean, modules: [{ name, source, c }], cCode }. Lasm asks a Lake of its own only about C code that the packages have, if `cCode` is true.
  'src/application-sources.mjs': [
    [`    let entry = adapterRecord &&`, `    const given = process.env.LASM_MODULES && JSON.parse(readFileSync(process.env.LASM_MODULES, 'utf8'));
    if (given && given.lean !== lean.commit) throw new Error('Lake runs another version of Lean than ' + lean.version + ', which lean-toolchain names');
    let entry = given && !given.cCode ? { module: '/+', native: [], metadataRoots: [] } : adapterRecord &&`],
    [`    const importsRecord = configKey &&`, `    const importsRecord = !given && configKey &&`],
    [`    for (const target of configured ?`, `    for (const target of given ? [] : configured ?`],
    [`    // The imported modules are built: the caller may`, `    if (given) for (const { name, source, c } of given.modules) { sources.push(c); inputs.push({ module: name, source: resolve(source) }); }
    else {
      // Lasm reads each C file several times, and keeps what it makes of it under the hash of the first. In between another Lake, such as
      // that of an editor, can compile a module again. So these are copies.
      const copies = join(work, 'c');
      mkdirSync(copies, { recursive: true });
      sources.forEach((file, i) => writeFileSync(sources[i] = join(copies, i + '.c'), readFileSync(file)));
    }
    // The imported modules are built: the caller may`],
    [`    // The C code Lake would link into a native executable`, `    // A main file that Lake does not know is compiled by \`lake lean\`, and with it all imports that have changed since the copies
    // were made. Then its code does not fit the copies.
    if (!configured) for (let start = 0; start < unique.length; start += 64) {
      const files = queryAll(unique.slice(start, start + 64).map(target => target + ':c'));
      files.forEach((file, i) => {
        if (!readFileSync(resolve(project, file)).equals(readFileSync(sources[start + i])))
          throw new Error(unique[start + i].slice(1) + ' has changed while the canister was compiled. Build again');
      });
    }
    // The C code Lake would link into a native executable`],
  ],
  // The System API for Lean code (src/ic/lasm_ic0_lean.c): linked into programs that declare it.
  'src/application-build.mjs': [
    // Builds with LASM_MODULES have a folder and locks of their own. `lake exe ic build` holds its locks while its Lake runs, and that Lake
    // may have to compile another canister with the facet, which would otherwise wait forever.
    [`join(directory, '.lake/lasm/application-build.lock')`, "join(directory, `.lake/lasm/application-build${process.env.LASM_MODULES ? '-given' : ''}.lock`)"],
    [`digest(source).slice(0, 16)`, `digest(source).slice(0, 16) + (process.env.LASM_MODULES ? '-given' : '')`],
    [`  // npm packages for Lasm.JS: package.json next to the lakefile (or the source).\n`, `  if (generated.sources.some(file => readFileSync(file, 'latin1').includes(' lasm_ic0_'))) {
    const { icGlueSource } = await import('./ic/ic-link.mjs');
    generated = { ...generated, sources: [...generated.sources, icGlueSource], inputs: [...generated.inputs, { module: 'lasm_ic0_lean.c', source: icGlueSource }] };
  }
  // npm packages for Lasm.JS: package.json next to the lakefile (or the source).\n`],
  ],
  // How many bits of an address the memory manager's page map covers: 35 for a 64-bit canister.
  'src/mimalloc/mimalloc.mjs': [
    ['mimallocLibraryFlags({ sliceKiB, arenaMiB }) {', 'mimallocLibraryFlags({ sliceKiB, arenaMiB, addressBits = 32 }) {'],
    ["'-DMI_DEFAULT_VIRTUAL_ADDRESS_BITS=32'", '`-DMI_DEFAULT_VIRTUAL_ADDRESS_BITS=${addressBits}`'],
  ],
  // The WASI link's constants, which the canister link shares.
  'src/wasi/wasi-link.mjs': [
    [`\nconst systemLibraries = [`, `\nexport const systemLibraries = [`],
    [`\nconst inputFeatures = [`, `\nexport const inputFeatures = [`],
    [`\nconst readResponse = `, `\nexport const readResponse = `],
  ],
  'src/application-cli.mjs': [
    [`/** A missing Lean source: say where Lasm looked`, `/** The Internet Computer (docs/IC.md): the program relinked as a canister module with
 * Lasm's C host for canisters. The steps and the reuse are buildWasi's. A project often has
 * several canisters: they are built side by side, but for Lake's part (releaseAfterImports). */
async function buildIc(input, buildOptions, { verbose, wasm64 }) {
  const { readdir, rm } = await import('node:fs/promises');
  const { resolve, dirname, join } = await import('node:path');
  const { createHash } = await import('node:crypto');
  const { findApplicationProject } = await import('./application-sources.mjs');
  const { withApplicationLock } = await import('./application-lock.mjs');
  const source = resolve(input), project = findApplicationProject(source) ?? dirname(source);
  const name = createHash('sha256').update(source).digest('hex').slice(0, 16) + (process.env.LASM_MODULES ? '-given' : '');
  return withApplicationLock(join(project, '.lake/lasm', 'ic-' + name + '.lock'), async () => {
    // Builds that were stopped have left up to 80 MB each, which nothing else deletes.
    if (!process.env.LASM_KEEP_LINK_WORK) for (const part of ['.', 'ic', 'ic-wasm64']) {
      const folder = join(project, '.lake/lasm/applications', name, part);
      for (const left of await readdir(folder).catch(() => [])) if (/^[.]build-|[.]partial$/.test(left)) await rm(join(folder, left), { recursive: true, force: true });
    }
    return buildIcProgram(input, { ...buildOptions, releaseAfterImports: true }, { verbose, wasm64 });
  }, { onWait: () => console.error('[lasm] Waiting for another build of this canister to finish') });
}
async function buildIcProgram(input, buildOptions, { verbose, wasm64 }) {
  const { rm } = await import('node:fs/promises');
  const { dirname, resolve } = await import('node:path');
  const { buildApplicationWithProgress } = await import('./application-build-client.mjs');
  const { edgeRuntime } = await import('./edge/edge-runtime.mjs');
  const { icProgramKey, cachedIcProgram, linkCachedIcProgram, writeIcOutput } = await import('./ic/ic-build.mjs');
  const { icLinkSettings } = await import('./ic/ic-link.mjs');
  const { provisionLinkToolchain } = await import('./managed-link-toolchain.mjs');
  const { applicationRuntime } = await import('./application-runtime.mjs');
  const { selectLeanVersion, toolchainCatalog } = await import('./managed-lean.mjs');
  const { findApplicationProject } = await import('./application-sources.mjs');
  const source = resolve(input), projectDirectory = findApplicationProject(source) ?? dirname(source);
  const selection = await selectLeanVersion(source);
  const nodeRuntime = await applicationRuntime({ ...selection, commit: toolchainCatalog.lean[selection.version].commit });
  // --output names the canister's directory; the Node build it relinks stays in its cache entry.
  const { output, ...nodeOptions } = buildOptions;
  let result = await buildApplicationWithProgress(input, { ...nodeOptions, keepLinkWork: 'if-built' });
  const log = message => console.error('[lasm] ' + message);
  const edge = await edgeRuntime(nodeRuntime, { log });
  const toolchain = await provisionLinkToolchain({ log });
  const settings = icLinkSettings(wasm64);
  let key = icProgramKey({ result, edge, toolchain, settings });
  const cached = cachedIcProgram(result, key, settings);
  let program = cached;
  if (program && result.linkWork && !process.env.LASM_KEEP_LINK_WORK) await rm(result.linkWork, { recursive: true, force: true });
  if (!program) {
    // A Node build reused from its cache kept no link inputs: link it again.
    if (!result.linkWork) {
      result = await buildApplicationWithProgress(input, { ...nodeOptions, keepLinkWork: true });
      key = icProgramKey({ result, edge, toolchain, settings }); // The code can have changed in between.
    }
    try {
      log('Linking for the Internet Computer…');
      const stopTicker = (await import('./elapsed-ticker.mjs')).startElapsedTicker('Linking for the Internet Computer');
      try { program = linkCachedIcProgram({ result, nodeRuntime, edge, toolchain, key, settings, verbose }); }
      finally { stopTicker(); }
    } finally {
      if (result.linkWork && !process.env.LASM_KEEP_LINK_WORK) await rm(result.linkWork, { recursive: true, force: true });
    }
  }
  await rm(resolve(result.cached, '../../c'), { recursive: true, force: true }); // The copies from application-sources.mjs.
  return writeIcOutput({ source, projectDirectory, result, edge, program, settings, output, cacheHit: !!cached });
}

/** A missing Lean source: say where Lasm looked`],
    [`  if (target === 'browser') {\n    await buildEdge(`, `  if (target === 'ic') {
    await buildIc(options.input, buildOptions, options);
    await editor();
    return 0;
  }
  if (target === 'browser') {\n    await buildEdge(`],
  ],
};

export function applyIcTarget(lasm) {
  const { name, version } = JSON.parse(readFileSync(join(lasm, 'package.json'), 'utf8'));
  if (name !== '@lasm/cli' && name !== '@lasm/compiler') throw new Error(`${lasm} is not Lasm`);
  if (version !== lasmVersion) throw new Error(`The Internet Computer target is for Lasm ${lasmVersion}, not ${version} (${lasm})`);
  const written = [];
  for (const [file, replacements] of Object.entries(edits)) {
    const path = join(lasm, file);
    let text = readFileSync(path, 'utf8');
    if (replacements.every(([from, to]) => to ? text.includes(to) : !text.includes(from))) continue;
    for (const [from, to] of replacements) {
      if (text.split(from).length !== 2) throw new Error(`${path} is not the file of Lasm ${lasmVersion}: it has been changed`);
      text = text.replace(from, () => to);
    }
    written.push([path, text]);
  }
  const target = join(lasm, 'src/ic');
  if (written.length && (written.length < Object.keys(edits).length || existsSync(target)))
    throw new Error(`${lasm} has another version of this target already, or a part of it. Start from an unchanged Lasm ${lasmVersion}`);
  if (existsSync(target)) rmSync(target, { recursive: true, force: true });
  cpSync(join(here, 'src/ic'), target, { recursive: true });
  cpSync(join(here, 'docs/IC.md'), join(lasm, 'docs/IC.md'));
  for (const [path, text] of written) { rmSync(path); writeFileSync(path, text); }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) applyIcTarget(resolve(process.argv[2]));
