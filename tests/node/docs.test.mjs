// The documentation: its code and its links.
import { describe, test } from 'node:test';
import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { copyFileSync, existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join, relative } from 'node:path';
import { output, project, together, wasm64 } from './compile.mjs';
import { failure, load, replica } from './replica.mjs';

/** Runs a program, and gives all that it prints. */
const run = (directory, program, ...args) => new Promise((resolve, reject) => execFile(program, args, { cwd: directory, maxBuffer: 1 << 26 },
  (error, stdout, stderr) => error ? reject(new Error(`${[program, ...args].join(' ')} failed:\n${stdout}${stderr}`)) : resolve(stdout + stderr)));
const read = file => readFileSync(join(project, file), 'utf8');
/** The contents of the code blocks of a language. */
const blocks = (text, language) => [...text.matchAll(new RegExp(`^\`\`\`${language}\\n([^]*?)^\`\`\`$`, 'gm'))].map(match => match[1]);
/** The chapters that have code in Lean: [title, blocks]. */
const chapters = text => text.split(/^## /m).map(chapter => [chapter.split('\n')[0], blocks(chapter, 'lean')]).filter(([, code]) => code.length);
/** An empty directory, but for what Lake has built in it. */
const directory = (name, files) => {
  const path = join(output, name);
  mkdirSync(path, { recursive: true });
  for (const [file, text] of Object.entries(files)) writeFileSync(join(path, file), text);
  return path;
};

const ic = await replica(), options = wasm64 ? ['--wasm64'] : [];

test('links to files in this repository lead somewhere', () => {
  // `[…](file)`, and the pictures `src="file"`
  const links = /(?:\[[^\]]*\]\(|\bsrc(?:set)?=")(?![a-z]+:|#)([^)#\s"]+)/g;
  const missing = ['README.md', 'docs/design.md', 'docs/guide.md', 'lasm/docs/IC.md', 'logo/README.md'].flatMap(file => [...read(file).matchAll(links)]
    .filter(([, link]) => !existsSync(join(project, dirname(file), link))).map(([, link]) => `${file}: ${link}`));
  assert.deepEqual(missing, []);
});

test('every chapter compiles, as a canister of its own', async () => {
  const problems = [], path = directory('chapters', {});
  copyFileSync(join(project, 'examples/icrc1.did'), join(path, 'icrc1.did'));
  const all = ['README.md', 'docs/guide.md'].flatMap(file => chapters(read(file)).map(([title, code]) => [`${file}, ${title}`, code]));
  assert.ok(all.length > 9);
  await together(all.map(([title, code], i) => async () => {
    // In a section of its own a piece of code has only the names in its own `open IC (…)`, and not those in the lists before it.
    const whole = code[0].startsWith('import IC') ? code.join('\n')
      : ['import IC\n', ...code.map(piece => `section\n${piece}end\n`), 'export_canister\n'].join('\n');
    writeFileSync(join(path, `Chapter${i}.lean`), whole);
    // Nothing is to be reported, not even a warning. The option is that of the guide's lakefile.
    const report = await run(project, 'lake', 'env', 'lean', '-DrelaxedAutoImplicit=false', relative(project, join(path, `Chapter${i}.lean`))).catch(error => error.message);
    if (report) problems.push(`${title}:\n${report}`);
  }));
  assert.equal(problems.join('\n'), '');
});

const guide = read('docs/guide.md');
/** A project made as the guide says, with this main file. */
const make = (name, main) => {
  const [toolchain] = blocks(guide, ''), [lakefile] = blocks(guide, 'toml');
  assert.equal(toolchain, read('lean-toolchain'));
  // Not the library that is on GitHub, but this one.
  const published = 'git = "https://github.com/basvandijk/laconic"\nrev = "main"\n';
  assert.ok(lakefile.includes(published));
  return directory(name, { 'lean-toolchain': toolchain, 'lakefile.toml': lakefile.replace(published, 'path = "../../../.."\n'), 'Main.lean': main });
};
/** The same, as a canister. */
const install = async (name, main) => {
  const path = make(name, main);
  rmSync(join(path, 'build'), { recursive: true, force: true });
  await run(path, 'lake', 'exe', 'ic', 'build', ...options);
  return ic.deploy(await load(name, join(path, 'build/Main')));
};

test('without Node.js there is advice', async () => {
  const program = join(project, '.lake/build/bin', process.platform === 'win32' ? 'ic.exe' : 'ic');
  const report = await new Promise(resolve => execFile(program, ['build'], { env: { ...process.env, PATH: '' } }, (error, stdout, stderr) => resolve(stderr)));
  assert.match(report, /Node\.js could not be run/);
});

// Their canisters are built at the same time.
describe('canisters', { concurrency: true }, () => {
  test('the first canister, step by step', async () => {
    const [[, [main]]] = chapters(guide);
    const greeter = await install('greeter', main);
    // With the module goes the license of this library, and the names of those whose work it contains.
    const notices = readFileSync(join(output, 'greeter/build/Main/THIRD_PARTY_NOTICES.txt'), 'utf8');
    for (const file of ['LICENSE', 'NOTICE']) assert.ok(notices.includes(read(file)), `${file} is not in the notices`);
    assert.equal(await greeter.greet('Lean'), 'Hello, Lean!');
    await greeter.setGreeting('Good day');
    await greeter.upgrade();
    assert.equal(await greeter.greet('Lean'), 'Good day, Lean!');
    // The option in the lakefile lets Lean name a type that it does not know.
    const path = join(output, 'greeter');
    writeFileSync(join(path, 'Main.lean'), main.replace('export_canister', 'structure User where\n  id : Principal\n\nexport_canister'));
    await assert.rejects(run(path, 'lake', 'build'), /Unknown identifier `Principal`/);
  });

  test('a project with modules that have the names of those in `tests` and `examples`', async () => {
    const [[, [main]]] = chapters(guide), path = make('names', `import Types\nimport Counter\n${main}`), lakefile = join(path, 'lakefile.toml');
    writeFileSync(lakefile, `${readFileSync(lakefile, 'utf8')}roots = ["Main", "Types", "Counter"]\n`);
    for (const file of ['Types.lean', 'Counter.lean']) writeFileSync(join(path, file), '');
    await run(path, 'lake', 'build');
  });

  test('a price from a web server, and dice', async () => {
    const [, [main]] = chapters(guide).find(([title]) => title === 'What the system can do for you');
    const c = await install('web', main);
    for (const [body, result] of [['{"name": "x", "price": 12.5}', 12.5], ['{}', /that is not a price: property not found: price/], ['<html>', /that is not a price: /]]) {
      const call = await c.submit.price(), request = await ic.outcall();
      await ic.answerHttpRequest(request, { headers: [['date', 'today']], body });
      if (typeof result === 'number') assert.equal(await call.result(), result); else await assert.rejects(call.result(), failure(result));
    }
    const thrown = new Set();
    for (let i = 0; i < 30; i++) thrown.add(await c.dice());
    assert.ok([...thrown].every(n => n >= 1n && n <= 6n) && thrown.size > 1, [...thrown].join(' '));
  });

  test('a canister without a library', async () => {
    const [[, code]] = chapters(read('lasm/docs/IC.md')), all = blocks(read('lasm/docs/IC.md'), 'lean');
    // The declarations and the metadata from further below come before `main`.
    const main = code[0].replace(/^def main/m, () => `${all.slice(1).join('\n')}\ndef main`);
    const path = directory('bare', { 'lean-toolchain': read('lean-toolchain'), 'lakefile.toml': 'name = "bare"\n\n[[lean_lib]]\nname = "Main"\n', 'Main.lean': main });
    await run(path, process.execPath, join(project, 'lasm/ic.mjs'), 'build', '--output', join(path, 'ic'), ...options);
    const bare = await ic.deploy(await load('bare', join(path, 'ic')));
    assert.equal(await bare.greet(), 'Hello');
  });
});
