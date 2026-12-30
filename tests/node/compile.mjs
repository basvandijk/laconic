// Lets Lake compile the canisters of the tests.
import { execFile } from 'node:child_process';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';

export const project = dirname(dirname(dirname(fileURLToPath(import.meta.url))));
export const output = join(project, 'tests', 'node', 'build');

/** What Lake calls a canister: `+System:canister`, or `+System:canister64` with 64-bit addresses. */
export const target = name => `+${name}:canister${process.env.WASM64 === '1' ? '64' : ''}`;

/** Compiles a canister of the tests, unless nothing in it has changed. Gives the directory of its files. */
export async function compile(name) {
  try {
    const { stdout } = await promisify(execFile)('lake', ['query', '--quiet', target(name)], { cwd: join(project, 'tests'), maxBuffer: 1 << 26 });
    return dirname(stdout);
  } catch (error) { throw new Error(`${name} does not compile:\n${error.stdout}${error.stderr || error.message}`); }
}
