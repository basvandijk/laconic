// `lake exe ic build`, for which IC/Tool.lean runs this file with Node.js. `lake exe ic help` has the
// options. The lakefile runs it too, to compile canisters with `lake build Main.lean:canister`.
//
// Canisters are compiled by Lasm (https://github.com/Millillion/lasm), a Lean to WebAssembly
// compiler. Its releases do not have the Internet Computer as a target yet. apply.mjs adds it,
// so this installs a copy of the pinned release in a cache of its own, adds the target, and
// runs that. No other installation of Lasm is touched.
import { closeSync, cpSync, existsSync, mkdirSync, openSync, readFileSync, readdirSync, renameSync, rmSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { freemem, homedir, totalmem } from 'node:os';
import { basename, dirname, join, relative, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

const here = dirname(fileURLToPath(import.meta.url));
class Failure extends Error {}

function cacheDirectory(env = process.env) {
  if (env.LACONIC_CACHE) return resolve(env.LACONIC_CACHE);
  if (process.platform === 'win32') return join(env.LOCALAPPDATA ?? join(homedir(), 'AppData', 'Local'), 'laconic');
  if (process.platform === 'darwin') return join(homedir(), 'Library', 'Caches', 'laconic');
  return join(env.XDG_CACHE_HOME || join(homedir(), '.cache'), 'laconic');
}

function filesIn(directory) {
  return readdirSync(directory, { recursive: true, withFileTypes: true }).filter(entry => entry.isFile())
    .map(entry => join(entry.parentPath, entry.name)).sort();
}

/** The directory of @lasm/cli with the target, which is installed if it is not there. */
async function installedLasm() {
  if (process.env.LACONIC_LASM) return resolve(process.env.LACONIC_LASM);
  // Everything that the installation is made of names it.
  const hash = createHash('sha256');
  for (const file of [join(here, 'package-lock.json'), join(here, 'apply.mjs'), ...filesIn(join(here, 'src'))])
    hash.update(relative(here, file).replaceAll('\\', '/') + '\0').update(readFileSync(file)).update('\0');
  const directory = join(cacheDirectory(), `lasm-${hash.digest('hex').slice(0, 16)}`), lasm = join(directory, 'node_modules', '@lasm', 'cli');
  if (existsSync(directory)) return lasm;
  const { applyIcTarget, lasmVersion } = await import('./apply.mjs');
  console.error(`[ic] Installing Lasm ${lasmVersion}, the compiler from Lean to WebAssembly, in ${directory} (once; with its tools it takes 3.5 GB)`);
  const staging = `${directory}.${process.pid}.partial`;
  try {
    mkdirSync(staging, { recursive: true });
    for (const file of ['package.json', 'package-lock.json']) cpSync(join(here, file), join(staging, file));
    // The lock file pins every package by its hash. None of them needs its install scripts.
    const npm = spawnSync('npm', ['ci', '--ignore-scripts', '--no-audit', '--no-fund', '--loglevel=error'],
      { cwd: staging, stdio: ['ignore', 2, 2], shell: process.platform === 'win32' });
    if (npm.error) throw new Failure(`npm could not be run (${npm.error.code ?? npm.error.message}). It comes with Node.js`);
    if (npm.status !== 0) throw new Failure('npm could not install Lasm (see above)');
    applyIcTarget(join(staging, 'node_modules', '@lasm', 'cli'));
    try { renameSync(staging, directory); }
    catch (error) { if (!existsSync(directory)) throw error; /* Another build was faster. */ }
  } finally { rmSync(staging, { recursive: true, force: true }); }
  return lasm;
}

/** Where a canister goes by default: `build/<name of the file>`, next to the lakefile. */
function defaultOutput(file) {
  const source = resolve(file);
  let project = dirname(source);
  while (!['lakefile.toml', 'lakefile.lean'].some(name => existsSync(join(project, name)))) {
    if (dirname(project) === project) { project = dirname(source); break; }
    project = dirname(project);
  }
  return join(project, 'build', basename(source, '.lean'));
}

async function build(args) {
  const { values, positionals } = parseArgs({ args, allowPositionals: true,
    options: { output: { type: 'string', short: 'o' }, wasm64: { type: 'boolean' }, verbose: { type: 'boolean' } } });
  if (positionals.length > 1) throw new Failure(`One main file at a time, not ${positionals.length}`);
  const file = positionals[0] ?? 'Main.lean';
  if (!existsSync(file)) throw new Failure(`${file} does not exist. Name the main file of the canister: lake exe ic build <file>`);
  const lasm = await installedLasm();
  const options = ['--output', values.output ?? defaultOutput(file), ...['wasm64', 'verbose'].filter(name => values[name]).map(name => `--${name}`)];
  const run = spawnSync(process.execPath, [join(lasm, 'bin', 'lasm.mjs'), 'build', file, '--target', 'ic', ...options], { stdio: 'inherit' });
  if (run.error) throw run.error;
  return run.status ?? 1;
}

/** The lakefile's `canisterLocks`: prints a file for the installation, and one for each canister that can be compiled at the same time. */
function locks([ownFolder]) {
  // Each takes up to 2 GB of memory. Only `availableMemory` knows the limit of a container, and macOS says that hardly any is free.
  const memory = process.platform === 'darwin' ? totalmem() / 2 : Math.min(freemem(), process.availableMemory());
  const canisters = Array.from({ length: Math.max(1, Math.floor(memory / 2 ** 31)) }, (_, i) => i);
  let files;
  // A cache that has Lasm already can be read-only, or belong to another user. Then the project has locks of its own. If it is read-only
  // too, the files are missing, which only matters if something has to be compiled.
  for (const folder of [join(cacheDirectory(), 'locks'), ownFolder]) {
    files = ['install', ...canisters].map(name => join(folder, `${name}.lock`));
    try {
      mkdirSync(folder, { recursive: true });
      for (const file of files) closeSync(openSync(file, 'a'));
      break;
    } catch {}
  }
  console.log(files.join('\n'));
  return 0;
}

async function main([command, ...args]) {
  if (Number(process.versions.node.split('.')[0]) < 24) throw new Failure(`Node.js 24 or newer is needed, and this is ${process.version}`);
  if (command === 'build') return build(args);
  if (command === 'install') { await installedLasm(); return 0; }
  if (command === 'locks') return locks(args);
  throw new Failure('This is a part of `lake exe ic`. Its command is: node ic.mjs build [<file>] [--output <directory>] [--wasm64] [--verbose]');
}

try { process.exitCode = await main(process.argv.slice(2)); }
catch (error) {
  // What the user can do something about has a message for them. Of the rest the origin is of interest.
  if (error.code === 'ERR_PARSE_ARGS_UNKNOWN_OPTION') error.message = `${error.message.split('. ')[0]}. \`lake exe ic help\` shows the options`;
  console.error(`[ic] ${error instanceof Failure || error.code?.startsWith?.('ERR_PARSE_ARGS') ? error.message : error.stack}`);
  process.exitCode = 1;
}
