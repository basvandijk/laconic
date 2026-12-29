// Installs PocketIC, the Internet Computer for tests, in Laconic's cache. IC/PocketIC.lean contains this
// file and release.json, and runs it with Node.js, since Lean has no TLS.
import { createHash, randomUUID } from 'node:crypto';
import { chmodSync, existsSync, mkdirSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { join, resolve } from 'node:path';
import { gunzipSync } from 'node:zlib';

/** Downloads a file. What fails can succeed a moment later, so there are five attempts in 15 seconds. */
async function download(url) {
  for (let pause = 1000; ; pause *= 2) {
    try {
      const response = await fetch(url);
      if (!response.ok) throw new Error(`${response.status} ${response.statusText}`);
      return Buffer.from(await response.arrayBuffer());
    } catch (error) {
      if (pause > 8000) throw new Error(`${url} could not be downloaded: ${error.cause?.message || error.message}`);
      await new Promise(resolve => setTimeout(resolve, pause));
    }
  }
}

/** Gives the program of this release, after its installation if it is not there. */
export async function install({ version, url, sha256 }) {
  const cache = process.env.LACONIC_CACHE ? resolve(process.env.LACONIC_CACHE)
    : process.platform === 'darwin' ? join(homedir(), 'Library', 'Caches', 'laconic')
    : join(process.env.XDG_CACHE_HOME || join(homedir(), '.cache'), 'laconic');
  const directory = join(cache, `pocket-ic-${version}`), program = join(directory, 'pocket-ic');
  if (existsSync(program)) return program;
  const system = `${{ x64: 'x86_64' }[process.arch] ?? process.arch}-${process.platform}`, expected = sha256[system];
  if (!expected) throw new Error(`PocketIC ${version} has no program for ${system}`);
  console.error(`Installing PocketIC ${version}, the Internet Computer for tests, in ${directory} (once; about 50 MB to download)`);
  const compressed = await download(`${url}/${version}/pocket-ic-${system}.gz`), found = createHash('sha256').update(compressed).digest('hex');
  if (found !== expected) throw new Error(`The download of PocketIC has the SHA-256 ${found}, and not ${expected}`);
  const unpacked = gunzipSync(compressed), staging = `${directory}.${randomUUID()}.partial`;
  try {
    mkdirSync(staging, { recursive: true });
    writeFileSync(join(staging, 'pocket-ic'), unpacked);
    chmodSync(join(staging, 'pocket-ic'), 0o755);
    try { renameSync(staging, directory); }
    catch (error) { if (!existsSync(program)) throw error; /* Another installation was faster. */ }
  } finally { rmSync(staging, { recursive: true, force: true }); }
  return program;
}
