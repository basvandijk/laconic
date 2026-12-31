// Builds the website in `build/site`: `node site/build.mjs`, or `node site/build.mjs --no-api` without the API reference, which takes minutes at first.
import { execFileSync } from 'node:child_process';
import { appendFileSync, copyFileSync, cpSync, existsSync, globSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { dirname, join, posix } from 'node:path';

const site = import.meta.dirname, project = dirname(site), api = join(site, 'api');
const source = join(project, 'build/book'), theme = join(project, 'build/theme'), result = join(project, 'build/site');
const repository = 'https://github.com/basvandijk/laconic';
/** The files of the repository that are pages. They stay where they are, for those who read them on GitHub. */
const pages = { 'README.md': 'index.md', 'docs/guide.md': 'guide.md', 'docs/design.md': 'design.md' };
/** What the logo's README wants at the root of a site. */
const pictures = ['laconic.svg', 'laconic-dark.svg', 'favicon.svg', 'favicon.ico', 'apple-touch-icon.png', 'social-preview.png'];

/** Where a link to a file of the repository leads: to a page of this site, to a copy of a picture, to the reference of a module, or to GitHub. */
const target = (from, link) => {
  const file = posix.join(posix.dirname(from), link), name = posix.basename(file);
  if (pages[file]) return pages[file];
  if (/\.(png|svg)$/.test(name)) {
    copyFileSync(join(project, file), join(source, name));
    return name;
  }
  if (/^IC(\/.+)?\.lean$/.test(file)) return `api/${file.replace(/\.lean$/, '.html')}`;
  return `${repository}/${statSync(join(project, file)).isDirectory() ? 'tree' : 'blob'}/main/${file}`;
};
// `[…](file)`, and the pictures `src="file"`
const links = /(\]\(|\bsrc(?:set)?=")(?![a-z]+:|#)([^)#\s"]+)/g;

for (const folder of [source, theme, result]) rmSync(folder, { recursive: true, force: true });
for (const folder of [source, theme]) mkdirSync(folder, { recursive: true });
for (const [file, page] of Object.entries(pages)) {
  const text = readFileSync(join(project, file), 'utf8').replace(links, (_, before, link) => before + target(file, link));
  // The start page has the logo as its heading. mdBook needs a title too, and in the heading an anchor and a text, for its search and for the page to print.
  writeFileSync(join(source, page), page !== 'index.md' ? text : '{{#title Laconic}}\n' + text.replace('<h1>', '<h1 id="laconic"><span hidden>Laconic</span>'));
}
// The start page of the API reference is a page of the book too. In doc-gen4 `##name` leads to a declaration, and other links begin in the folder of the reference.
const [, start] = readFileSync(join(api, 'Laconic.lean'), 'utf8').match(/^\/-!\n(.*?)^-\//ms);
writeFileSync(join(source, 'reference.md'), start.replace(/\]\((?!##|\w+:)/g, '](api/')
  .replace(/\]\(##(.+?)\)(?!»)/g, (_, name) => `](<api/find/?pattern=${encodeURIComponent(name)}#doc>)`));
writeFileSync(join(source, 'SUMMARY.md'), '[Home](index.md)\n[Guide](guide.md)\n[API reference](reference.md)\n[Design](design.md)\n');
for (const picture of pictures) copyFileSync(join(project, 'logo', picture), join(source, picture));
copyFileSync(join(site, 'head.hbs'), join(theme, 'head.hbs'));
// Without an icon in the theme, mdBook takes its own.
copyFileSync(join(project, 'logo/favicon.svg'), join(theme, 'favicon.svg'));
execFileSync('mdbook', ['build', site, '--dest-dir', result], { stdio: 'inherit' });

if (!process.argv.includes('--no-api')) {
  const [, lean] = readFileSync(join(project, 'lean-toolchain'), 'utf8').trim().split(':');
  if (!readFileSync(join(api, 'lake-manifest.json'), 'utf8').includes(`"inputRev": "${lean}"`))
    throw new Error(`site/api does not use the doc-gen4 for Lean ${lean}. Set \`rev\` in site/api/lakefile.toml to this version, and run \`lake update\` in site/api.`);
  // With the library's manifest it is the same version of Candid, also if nobody has updated this package.
  // doc-gen4 always describes Lean's own library too, which takes several times as long with the equations of all definitions.
  execFileSync('lake', ['--packages=../../lake-manifest.json', 'build', 'Laconic:docs'], { cwd: api, stdio: 'inherit', env: { ...process.env, DISABLE_EQUATIONS: '1' } });
  const made = join(result, 'api');
  cpSync(join(api, '.lake/build/doc'), made, { recursive: true });
  // `IC/Test/Main.lean` is only the `main` of a program. Lean cannot import it together with `IC.Tool`, which has one too.
  for (const file of readdirSync(join(project, 'IC'), { recursive: true }).filter(file => file.endsWith('.lean') && file !== join('Test', 'Main.lean')))
    if (!existsSync(join(made, 'IC', file.replace(/lean$/, 'html')))) throw new Error(`IC/${file} is not in the API reference. Import it in site/api/Laconic.lean.`);
  // doc-gen4 makes a link of each path to a `.lean` file in backticks, and for a name after `##` that does not exist one to its search.
  for (const page of globSync(['*.html', 'api/{IC,Laconic}.html', 'api/IC/**/*.html'], { cwd: result }))
    for (const [, link] of readFileSync(join(result, page), 'utf8').matchAll(/<a [^>]*?href="(?!\w+:)([^"#]+)/g))
      if (link.startsWith('./find/') || !existsSync(join(result, dirname(page), link.replace(/\?.*/, '')))) throw new Error(`${page} has a link that leads nowhere: ${link}`);

  // The rest is what doc-gen4 has no settings for.
  const change = (file, old, changed) => {
    const path = join(made, file), text = readFileSync(path, 'utf8');
    if (!text.includes(old)) throw new Error(`doc-gen4 has changed: its ${file} does not have \`${old}\`, which site/build.mjs replaces.`);
    writeFileSync(path, text.replace(old, changed));
  };
  copyFileSync(join(made, 'Laconic.html'), join(made, 'index.html'));
  copyFileSync(join(project, 'logo/favicon.svg'), join(made, 'favicon.svg'));
  // A way back, which stays in view when the navigation scrolls to a module.
  const back = [['Home', 'index'], ['Guide', 'guide'], ['Design', 'design']].map(([name, page]) => `<div class="nav_link"><a href="../${page}.html">${name}</a></div>`);
  change('navbar.html', '<nav class="nav">',
    `<nav class="nav" style="overflow: visible"><div style="position: sticky; top: 0; background: var(--body-bg)"><h3>Laconic</h3>${back.join('')}</div>`);
  // The search shows names of this library before similar ones of Lean's.
  change('declaration-data.js', 'if (err !== undefined) {', "if (err !== undefined) { if (name.startsWith('IC.')) err -= 1.5;");
  // On the pages of `IC` doc-gen4 shortens `IC.Candid.…` to `Candid.…`. The names of DFINITY's package begin like that too, so `IC.Candid` is written in full.
  let shortened = 0;
  for (const page of globSync(['IC.html', 'IC/**/*.html'], { cwd: made })) {
    const path = join(made, page), text = readFileSync(path, 'utf8');
    writeFileSync(path, text.replace(/(<a [^>]*href="[^"]*#IC\.Candid\.[^"]*">)Candid\./g, (_, link) => (shortened++, `${link}IC.Candid.`)));
  }
  if (!shortened) throw new Error('doc-gen4 has changed: it does not shorten the names of `IC.Candid`, which site/build.mjs writes in full.');
  // doc-gen4 takes empty lists away when a page has loaded. Then the declaration that a link leads to would move behind the header.
  // And on a phone a wide table scrolls, not the page.
  appendFileSync(join(made, 'style.css'), `
.instances-for-list:has(.instances-for-enum:empty) { display: none; }
main table { display: block; overflow-x: auto; }
`);
}
