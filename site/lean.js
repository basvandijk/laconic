// Colors for Lean's code, which highlight.js does not have, with the words that Laconic adds.
hljs.registerLanguage('lean', hljs => ({
  keywords: {
    $pattern: /[#\w'!?₀-₉]+/,
    keyword: 'import open namespace section end variable universe def theorem example abbrev instance structure class inductive deriving where with extends mutual private '
      + 'protected partial unsafe noncomputable opaque axiom do let mut have show from fun by match if then else for in unless return try catch finally throw while repeat '
      + 'break continue nomatch set_option attribute syntax macro macro_rules elab notation initialize suffices calc '
      + 'state transient former export_canister implements import_candid #candid #eval #check #print',
    literal: 'true false none some',
  },
  contains: [
    hljs.COMMENT('/-', '-/', { contains: ['self'] }),
    hljs.COMMENT('--', '$'),
    // Attributes. mdBook's colors for Coal and Navy have none for `meta`.
    { className: 'built_in', begin: /@\[/, end: /\]/, contains: [hljs.QUOTE_STRING_MODE] },
    hljs.QUOTE_STRING_MODE,
    { className: 'number', begin: /\b\d[\d_]*(\.\d+)?\b/ },
    // Elsewhere it is a function.
    { className: 'keyword', begin: /^certified\b/ },
  ],
}));
for (const code of document.querySelectorAll('code.language-lean')) hljs.highlightBlock(code);
