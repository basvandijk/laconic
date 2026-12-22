// Compiles the canisters of the tests, as a user would: `lake exe ic build` runs the same program.
import { execFile } from 'node:child_process';
import { availableParallelism, freemem } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';

export const project = dirname(dirname(fileURLToPath(import.meta.url)));
export const output = join(project, 'tests', 'build');
const execute = promisify(execFile);

/** Compiles `<directory>/<name>.lean`, unless nothing has changed. Gives the directory of its files. */
export async function compile(name, directory = 'tests/canisters') {
  const files = join(output, name);
  try { await execute(process.execPath, ['lasm/ic.mjs', 'build', `${directory}/${name}.lean`, '--output', files], { cwd: project, maxBuffer: 1 << 26 }); }
  catch (error) { throw new Error(`${directory}/${name}.lean does not compile:\n${error.stdout}${error.stderr}`); }
  return files;
}

/** Runs tasks at the same time, as many as the processors and the memory allow: a build takes up to 2 GB. */
export async function together(tasks) {
  const queue = [...tasks], lanes = Math.max(1, Math.min(6, Math.floor(availableParallelism() / 2), Math.floor(freemem() / 2 ** 31)));
  await Promise.all(Array.from({ length: lanes }, async () => { while (queue.length) await queue.shift()(); }));
}
