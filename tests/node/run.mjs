// All tests.
//   node tests/node/run.mjs              all
//   node tests/node/run.mjs calls types  only calls.test.mjs and types.test.mjs
//   WASM64=1 node tests/node/run.mjs     with canisters that have 64-bit addresses
// They need Lean (elan), Node.js 24, the packages of `npm ci --prefix tests/node`, and PocketIC: the
// program `pocket-ic` in the PATH, or the one that POCKET_IC_BIN names. `nix develop` has all but the packages.
import { spawn } from 'node:child_process';
import { existsSync, readdirSync, readFileSync } from 'node:fs';
import { join } from 'node:path';
import { project, target, wasm64 } from './compile.mjs';

const run = (program, args, directory = '.') => new Promise((resolve, reject) => {
  const child = spawn(program, args, { cwd: join(project, directory), stdio: 'inherit' });
  child.on('error', error => reject(new Error(`${program} could not be run (${error.code}). It comes with Lean: https://lean-lang.org/install`)));
  child.on('exit', status => status === 0 ? resolve() : reject(new Error(`${[program, ...args].slice(0, 2).join(' ')} failed${directory === '.' ? '' : ` in ${directory}`}`)));
});
const lean = directory => readdirSync(join(project, directory)).filter(file => file.endsWith('.lean')).map(file => file.slice(0, -5));
const phase = async (name, work) => {
  const start = Date.now();
  await work();
  console.log(`— ${name}: ${((Date.now() - start) / 1000).toFixed(0)} s`);
};

/** The versions of Lean and of the packages from other repositories that a package uses. */
const versions = directory => {
  const read = file => readFileSync(join(project, directory, file), 'utf8');
  const packages = JSON.parse(read('lake-manifest.json')).packages.filter(({ type }) => type === 'git');
  return [read('lean-toolchain').trim(), ...packages.map(({ name, rev }) => `${name} ${rev}`)].join(', ');
};

const chosen = process.argv.slice(2);
const files = chosen.length ? chosen.map(name => `${name}.test.mjs`) : readdirSync(import.meta.dirname).filter(name => name.endsWith('.test.mjs'));
try {
  for (const file of files) if (!existsSync(join(import.meta.dirname, file))) throw new Error(`tests/node/${file} does not exist`);
  if (!existsSync(join(import.meta.dirname, 'node_modules'))) throw new Error('First install the packages that the tests use: npm ci --prefix tests/node');
  for (const directory of ['tests', 'examples'])
    if (versions(directory) !== versions('.')) throw new Error(`${directory} uses ${versions(directory)}, and the library ${versions('.')}. Run \`lake update\` in ${directory}`);
  await phase('Lean', async () => {
    // The tests that Lean makes when it compiles them, such as the errors that must be reported, and the canisters' types.
    await run('lake', ['build', 'IC', 'ic']);
    for (const directory of ['tests', 'examples']) await run('lake', ['build'], directory);
    await run('lake', ['test']);
  });
  const sources = files.map(file => readFileSync(join(import.meta.dirname, file), 'utf8')).join('\n');
  for (const [directory, names] of [['tests', lean('tests/canisters')], ['examples', lean('examples')]]) {
    const canisters = names.filter(name => sources.includes(`'${name}'`))
      .flatMap(name => (sources.includes(`both('${name}')`) ? [false, true] : [wasm64]).map(wasm64 => target(name, wasm64)));
    if (canisters.length) await phase(`${canisters.length} canisters in ${directory}`, () => run('lake', ['build', ...canisters], directory));
  }
  await phase('PocketIC', () => run(process.execPath, ['--test', ...files.map(file => join('tests/node', file))]));
} catch (error) {
  console.error(`${error.message}`);
  process.exitCode = 1;
}
