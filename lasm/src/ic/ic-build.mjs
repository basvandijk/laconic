// `lasm build --target ic` (docs/IC.md): the Node build's compiled program relinked as a
// canister module (ic-link.mjs, cached per Node build), written as ic/main.wasm, with its
// compressed copy and its Candid interface when the program declares one.
import { copyFileSync, existsSync, mkdirSync, readFileSync, readdirSync, renameSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { dirname, join, relative, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';
import { gzipSync } from 'node:zlib';
import { linkIcProgram, icSources } from './ic-link.mjs';
import { noticesSectionName, targetNotices, withCustomSection } from '../notices.mjs';
import { foreignOutputError, replaceOutputDirectory } from '../output-directory.mjs';

const here = fileURLToPath(new URL('./', import.meta.url));
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');

export const icTargets = {
  ic: { label: 'the Internet Computer', summary: 'Internet Computer canister: ic/main.wasm, its main.wasm.gz and its Candid interface main.did', output: 'ic' },
};

/** The program's cache identity: the Node build, the edge runtime, the link toolchain, the host's sources and the link settings. */
export function icProgramKey({ result, edge, toolchain, settings }) {
  return sha256(JSON.stringify({ schema: 1, target: 'ic', node: result.signature, runtime: edge.identity, settings,
    toolchain: toolchain?.toolchain ?? null, sources: Object.fromEntries(icSources.map(file => [file, sha256(readFileSync(join(here, file)))])) }));
}
// A program can be built both ways, with 32-bit and with 64-bit addresses: the last of each is kept.
const cacheRoot = (result, settings) => join(dirname(dirname(result.cached)), settings.addressBits === 64 ? 'ic-wasm64' : 'ic');
export function cachedIcProgram(result, key, settings) {
  const directory = join(cacheRoot(result, settings), key);
  try {
    const meta = JSON.parse(readFileSync(join(directory, 'program.json'), 'utf8'));
    if (meta.key !== key || sha256(readFileSync(join(directory, 'main.wasm'))) !== meta.sha256) return null;
    return { directory, meta };
  } catch { return null; }
}

/** The Node build of every version of the program stays in the project, and has nine megabytes. This leaves the last few. */
function removeOldBuilds(result, kept = 4) {
  const root = dirname(dirname(result.cached)), made = name => statSync(join(root, name)).mtimeMs;
  const others = readdirSync(root).filter(name => /^[0-9a-f]{64}$/.test(name) && name !== result.signature);
  for (const name of others.sort((a, b) => made(b) - made(a)).slice(kept - 1)) rmSync(join(root, name), { recursive: true, force: true });
}

/** Links (on a cache miss) and caches the program. */
export function linkCachedIcProgram({ result, nodeRuntime, edge, toolchain, key, settings, verbose = false }) {
  if (!result.linkWork) throw new Error('The Internet Computer build needs the Node build\'s link inputs (internal error)');
  const root = cacheRoot(result, settings), directory = join(root, key), staging = join(root, `.${key}.${process.pid}.partial`);
  rmSync(staging, { recursive: true, force: true });
  let link;
  try { link = linkIcProgram({ toolchain, nodeRuntime, edge, linkWork: result.linkWork, out: join(staging, '.link'), settings, verbose }); }
  catch (error) { rmSync(staging, { recursive: true, force: true }); throw error; }
  copyFileSync(link.program, join(staging, 'main.wasm'));
  // LASM_KEEP_LINK_WORK=1 keeps the unoptimized modules, which have function names, for a look at a program's size.
  if (!process.env.LASM_KEEP_LINK_WORK) rmSync(join(staging, '.link'), { recursive: true, force: true });
  const meta = { key, sha256: sha256(readFileSync(join(staging, 'main.wasm'))), entries: link.entries,
    metadata: link.metadata.map(({ name, content }) => ({ name, content: content.toString('base64') })) };
  writeFileSync(join(staging, 'program.json'), JSON.stringify(meta, null, 2) + '\n');
  for (const entry of readdirSync(root)) if (entry !== key && !entry.startsWith('.')) rmSync(join(root, entry), { recursive: true, force: true });
  rmSync(directory, { recursive: true, force: true });
  renameSync(staging, directory);
  removeOldBuilds(result);
  return { directory, meta };
}

/** Writes the target's output; returns { output, wasm, info }. */
export function writeIcOutput({ source, projectDirectory, result, edge, program, settings, output, log = console.error, cacheHit = false }) {
  const spec = icTargets.ic, destination = resolve(output ?? join(projectDirectory, spec.output));
  if (destination === resolve(projectDirectory) || !relative(destination, source).startsWith('..'))
    throw new Error('The output directory must not contain the Lean sources');
  if (existsSync(destination)) {
    let owned = false;
    try { owned = JSON.parse(readFileSync(join(destination, 'build-info.json'), 'utf8')).profile === 'ic'; } catch { /* not ours */ }
    if (!owned) throw foreignOutputError(destination, 'Internet Computer');
  }
  const staging = destination + '.lasm-staging';
  rmSync(staging, { recursive: true, force: true });
  mkdirSync(staging, { recursive: true });
  const notices = targetNotices(readFileSync(join(result.output, 'THIRD_PARTY_NOTICES.txt'), 'utf8'), 'ic', { label: 'Internet Computer' });
  let wasm = readFileSync(join(program.directory, 'main.wasm')), candid;
  for (const { name, content } of program.meta.metadata) {
    const bytes = Buffer.from(content, 'base64');
    wasm = withCustomSection(wasm, name, bytes);
    if (/^icp:\w+ candid:service$/.test(name)) candid = bytes;
  }
  wasm = withCustomSection(wasm, noticesSectionName, notices);
  // The same bytes for the same program: gzip's header without a time, and without the system it was made on.
  const compressed = gzipSync(wasm, { level: 9 });
  compressed[9] = 255;
  writeFileSync(join(staging, 'main.wasm'), wasm);
  writeFileSync(join(staging, 'main.wasm.gz'), compressed);
  if (candid) writeFileSync(join(staging, 'main.did'), candid);
  writeFileSync(join(staging, 'THIRD_PARTY_NOTICES.txt'), notices);
  const info = { schema: 1, target: 'ic', profile: 'ic', nodeBuildSignature: result.signature, lean: result.lean, edgeRuntime: edge.manifest.files,
    link: settings, programKey: program.meta.key, entries: program.meta.entries, metadata: program.meta.metadata.map(section => section.name),
    wasm: 'main.wasm', sha256: sha256(wasm), compressedSha256: sha256(compressed) };
  writeFileSync(join(staging, 'build-info.json'), JSON.stringify(info, null, 2) + '\n');
  replaceOutputDirectory(staging, destination);
  const file = join(destination, 'main.wasm'), shown = path => relative(process.cwd(), path) || path;
  log(`${cacheHit ? 'Reused' : 'Built'} ${shown(source)} for ${spec.label}: ${shown(file)} (${(wasm.length / 1048576).toFixed(2)} MiB, `
    + `${(compressed.length / 1048576).toFixed(2)} MiB compressed${settings.addressBits === 64 ? '; 64-bit addresses' : ''})`);
  return { output: destination, wasm: file, info };
}
