// The documentation: its code and its links.
import { describe, test } from 'node:test';
import assert from 'node:assert/strict';
import { execFile, spawn } from 'node:child_process';
import { copyFileSync, existsSync, globSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { availableParallelism } from 'node:os';
import { dirname, join, relative } from 'node:path';
import { output, project, wasm64 } from './compile.mjs';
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
/** Runs tasks at the same time, as many as there are processors, but at most six. */
const together = tasks => {
  const queue = [...tasks];
  return Promise.all(Array.from({ length: Math.min(6, availableParallelism()) }, async () => { while (queue.length) await queue.shift()(); }));
};

const ic = await replica(), options = wasm64 ? ['--wasm64'] : [];

test('links to files in this repository lead somewhere', () => {
  // `[…](file)`, and the pictures `src="file"`
  const links = /(?:\]\(|\bsrc(?:set)?=")(?![a-z]+:|#)([^)#\s"]+)/g;
  const missing = ['README.md', 'docs/design.md', 'docs/guide.md', 'lasm/docs/IC.md', 'logo/README.md'].flatMap(file => [...read(file).matchAll(links)]
    .filter(([, link]) => !existsSync(join(project, dirname(file), link))).map(([, link]) => `${file}: ${link}`));
  assert.deepEqual(missing, []);
});

test('they name the version of PocketIC that the tests take', () => {
  const [number] = JSON.parse(read('pocket-ic/release.json')).version.split('.');
  for (const file of ['README.md', 'docs/guide.md', 'tests/node/run.mjs']) {
    // Lines, also those of a comment, can end anywhere.
    const text = read(file).replaceAll(/\n(\/\/ )?/g, ' ');
    assert.ok(text.includes(`a \`pocket-ic\` of version ${number} is in the`), file);
  }
});

test('every chapter compiles, as a canister of its own', async () => {
  const problems = [], path = directory('chapters', {});
  copyFileSync(join(project, 'examples/icrc1.did'), join(path, 'icrc1.did'));
  // The chapter on tests has no canister, but tests, which tests/Tests/PocketIC/Docs.lean runs, and a program. That runs below, with the first canister.
  const all = ['README.md', 'docs/guide.md'].flatMap(file => chapters(read(file)).filter(([title]) => title !== 'Tests').map(([title, code]) => [`${file}, ${title}`, code]));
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
  // Not the library that is on GitHub, but this one, and its copy of Candid.
  const published = 'git = "https://github.com/basvandijk/laconic"\nrev = "main"\n';
  assert.ok(lakefile.includes(published));
  const ours = `packagesDir = "../../../../.lake/packages"\n${lakefile.replace(published, 'path = "../../../.."\n')}`;
  return directory(name, { 'lean-toolchain': toolchain, 'lakefile.toml': ours, 'Main.lean': main });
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
    // The program that calls it.
    const path = join(output, 'greeter'), facet = `canister${wasm64 ? '64' : ''}`, lakefile = join(path, 'lakefile.toml');
    const [program] = chapters(guide).filter(([title]) => title === 'Tests').flatMap(([, code]) => code).filter(code => code.includes('def main'));
    writeFileSync(join(path, 'Try.lean'), program.replaceAll('/canister/', `/${facet}/`));
    writeFileSync(lakefile, `${readFileSync(lakefile, 'utf8')}\n${blocks(guide, 'toml').find(text => text.includes('name = "try"')).replace(':canister', `:${facet}`)}`);
    assert.ok((await run(path, 'lake', 'exe', 'try')).split('\n').includes('Good morning, Lean!'));
    // Lake compiles the canister again if it has changed. If the program does not fit its interface any more, that is an error.
    writeFileSync(join(path, 'Main.lean'), main.replace('def setGreeting', 'def setWord'));
    await assert.rejects(run(path, 'lake', 'exe', 'try'), /Try\.lean.*\n?.*setGreeting/);
    // The option in the lakefile lets Lean name a type that it does not know.
    writeFileSync(join(path, 'Main.lean'), main.replace('export_canister', 'structure User where\n  id : Principal\n\nexport_canister'));
    await assert.rejects(run(path, 'lake', 'build'), /Unknown identifier `Principal`/);
  });

  test('a project with modules that have the names of those in `tests` and `examples`', async () => {
    const [[, [main]]] = chapters(guide), path = make('names', `import Types\nimport Counter\n${main.replace('"Hello"', 'word')}`), lakefile = join(path, 'lakefile.toml');
    writeFileSync(lakefile, `${readFileSync(lakefile, 'utf8')}roots = ["Main", "Types", "Counter"]\n`);
    writeFileSync(join(path, 'Counter.lean'), '');
    // With `noinline`, Lean does not copy the text into the code of `Main`.
    const types = word => writeFileSync(join(path, 'Types.lean'), `@[noinline] def word : String := "${word}"\n`);
    // Lake compiles the canister, and knows that it has to do so again if one of them has changed.
    const facet = `canister${wasm64 ? '64' : ''}`, canister = `Main.lean:${facet}`;
    // The canister of the last run has one of these words, and does not have to be compiled again for it.
    const words = ['Good morning', 'Good evening'], last = join(path, `.lake/build/${facet}/Main/main.wasm`);
    if (existsSync(last) && readFileSync(last).includes(words[1])) words.reverse();
    types(words[0]);
    // What else Lake says comes after the path.
    const [file] = (await run(path, 'lake', 'query', '--quiet', canister)).split('\n');
    assert.ok(readFileSync(file).includes(words[0]));
    await run(path, 'lake', 'build', '--no-build', canister);
    types(words[1]);
    await run(path, 'lake', 'build');
    await assert.rejects(run(path, 'lake', 'build', '--no-build', canister), /out-of-date/, 'Lake does not see that a module has changed');
    // Lake compiles that, and in the meantime the change is undone. A second Lake must not say that the canister of before is up to date.
    const work = join(path, '.lake/build/canister-code');
    rmSync(work, { recursive: true, force: true }); // It is still there if the last run was stopped.
    let done = false;
    const first = run(path, 'lake', 'build', canister).finally(() => done = true);
    // The list comes when Lake has copied the C files, which must not change before that.
    while (!done && !globSync('Main/*/code/modules.json', { cwd: work }).length) await new Promise(resolve => setTimeout(resolve, 20));
    types(words[0]);
    await run(path, 'lake', 'build');
    await assert.rejects(run(path, 'lake', 'build', '--no-build', canister), /out-of-date/, 'a canister counts as up to date while Lake compiles it from other code');
    await first;
    assert.ok(readFileSync(file).includes(words[1]));
  });

  test('a canister that contains another one', { timeout: 300_000 }, async ({ signal }) => {
    const facet = `canister${wasm64 ? '64' : ''}`, [[, [greeter]]] = chapters(guide);
    // The guide's code for it: a text with a character for each byte, and the bytes of this text.
    const [text] = blocks(guide, 'lean').filter(code => code.includes('elab "child_module"')), [, bytes] = guide.match(/`(\(child_module[^`]*)`/);
    const path = make('parent', `import IC
open IC (Query)

${text.replace('/canister/', `/${facet}/`)}
@[query] def child : Query ByteArray := return ${bytes}

export_canister
`);
    const lakefile = join(path, 'lakefile.toml');
    writeFileSync(lakefile, `${readFileSync(lakefile, 'utf8')}needs = ["+Child:${facet}"]\n\n[[lean_lib]]\nname = "Child"\n`);
    writeFileSync(join(path, 'Child.lean'), greeter);
    await run(path, 'lake', 'build', 'Child');
    // For the parent, Lake compiles the child as well, at the same time as the second command. They must not wait for each other.
    // If they do, the time limit stops them, with all that they have started. The next run would wait for them too.
    // For that they have process groups of their own, which Ctrl-C does not reach.
    for (const name of ['SIGINT', 'SIGTERM']) process.once(name, () => process.exit(1));
    const build = file => new Promise((resolve, reject) => {
      const child = spawn('lake', ['exe', 'ic', 'build', file, ...options], { cwd: path, detached: true }), stop = () => process.kill(-child.pid);
      let printed = '';
      for (const stream of [child.stdout, child.stderr]) stream.on('data', text => printed += text);
      signal.addEventListener('abort', stop);
      process.on('exit', stop);
      child.on('close', status => {
        signal.removeEventListener('abort', stop);
        process.off('exit', stop);
        if (status === 0) resolve(); else reject(new Error(`${file} does not compile:\n${printed}`));
      });
    });
    await Promise.all([build('Main.lean'), new Promise(resolve => setTimeout(resolve, 1000)).then(() => build('Child.lean'))]);
    const child = readFileSync(join(path, `.lake/build/${facet}/Child/main.wasm.gz`));
    assert.ok(child.equals(readFileSync(join(path, 'build/Child/main.wasm.gz'))), 'Lake and `lake exe ic build` compile different canisters');
    const parent = await ic.deploy(await load('parent', join(path, 'build/Main')));
    assert.ok(child.equals(await parent.child()), 'the canister contains something else');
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
