// Lets Lake compile the canisters of the tests.
import { execFile } from 'node:child_process';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';

export const project = dirname(dirname(dirname(fileURLToPath(import.meta.url))));
export const output = join(project, 'tests', 'node', 'build');

/** Do the canisters of the tests have 64-bit addresses? */
export const wasm64 = process.env.WASM64 === '1';

/** What Lake calls a canister: `+Calls:canister`, or `+Calls:canister64` with 64-bit addresses. */
export const target = (name, wasm64) => `+${name}:canister${wasm64 ? '64' : ''}`;

/** Compiles a canister of the package `tests` or `examples`, unless nothing in it has changed. Gives the directory of its files. */
export async function compile(name, directory = 'tests', options = { wasm64 }) {
  try {
    const { stdout } = await promisify(execFile)('lake', ['query', '--quiet', target(name, options.wasm64)], { cwd: join(project, directory), maxBuffer: 1 << 26 });
    return dirname(stdout);
  } catch (error) { throw new Error(`${name} in ${directory} does not compile:\n${error.stdout}${error.stderr || error.message}`); }
}
