# The logo

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="laconic-dark.svg">
  <img alt="The word Laconic with a turned A, and with C and O as one infinity sign" src="laconic.svg" height="60">
</picture>

The name holds two signs. The A is turned, which means "for all" in logic: programs written with Laconic can come
with proofs. C and O are one line, the infinity sign: a nod to the Internet Computer, in the colors of DFINITY's
logo.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="sign-dark.svg">
  <img alt="The turned A in the infinity sign" src="sign.svg" height="96">
</picture>

This is the small sign, for all places where the word is too wide.

## Which file

| File | Use |
| --- | --- |
| `laconic.svg`, `laconic-dark.svg` | the word, on a light and on a dark background |
| `sign.svg`, `sign-dark.svg` | the small sign, on a light and on a dark background |
| `laconic.png`, `laconic-dark.png`, `sign.png`, `sign-dark.png` | the same where SVG does not work, for example in slides |
| `laconic-black.svg`, `laconic-white.svg`, `sign-black.svg`, `sign-white.svg` | both in one color, for print, stickers, photos and colored backgrounds |
| `avatar.png`, `avatar.svg` | the profile picture, for square and for round frames |
| `favicon.svg`, `favicon.ico`, `apple-touch-icon.png` | the icon in the browser tab, and on the home screen of a phone |
| `favicon-tile.svg` | the sign on a dark tile with round corners; `favicon.ico` is made from it |
| `social-preview.png`, `social-preview-light.png` | the picture for links in chats and social media, dark and light; both also as SVG |

The background of the words and signs is transparent.

## On a website

Put `favicon.ico`, `favicon.svg`, `apple-touch-icon.png`, `social-preview.png`, `laconic.svg` and
`laconic-dark.svg` at the root of the site. This goes into the `<head>`:

```html
<link rel="icon" href="/favicon.ico" sizes="32x32">
<link rel="icon" href="/favicon.svg" type="image/svg+xml">
<link rel="apple-touch-icon" href="/apple-touch-icon.png">
<meta property="og:image" content="https://example.org/social-preview.png">
<meta name="twitter:card" content="summary_large_image">
```

The address of the social preview has to be complete. If the site has a directory of its own, as on GitHub Pages,
all addresses contain it: `/laconic/favicon.ico`, `https://example.org/laconic/social-preview.png`.

This shows the word in light and in dark mode:

```html
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="/laconic-dark.svg">
  <img alt="Laconic" src="/laconic.svg" width="290" height="60">
</picture>
```

The page has to turn dark as well, for example with `<meta name="color-scheme" content="light dark">`. If it is
always light, use only the `<img>`: otherwise readers in dark mode see white letters on white.

## Colors

| | on light | on dark |
| --- | --- | --- |
| letters | `#0E031F` | `#FFFFFF` |
| infinity sign, top of the C and bottom of the O | `#29ABE2` | the same |
| infinity sign, the rest | `#522785`, `#ED1E79`, `#F15A24`, `#FBB03B` | `#7440B8` instead of the first, the others are the same |

The avatar, the icons and the dark social preview have the background `#0E031F`. `favicon.svg` has none: it takes
the colors for light or for dark, as the browser asks.

## Rules

- **Size:** the letters are sharpest if the height of the word is a multiple of 12 pixels. Below 20 pixels use
  the small sign. It needs 16 pixels in color, and 24 in black or white.
- **Space:** leave at least a quarter of its height free on every side.
- **Background:** a plain one, light or dark. On photos and other colors use the logo in black or white.
- **The word or the small sign,** not one beside the other: they say the same name.
- **Never the infinity sign or the turned A alone:** only the two together stand for Laconic.
- **Round frames:** use the avatar. The small sign reaches the edges of its square, so a circle would cut it.

## Changing it

Do not change the files by hand: the scripts in [`source`](source) make them.

```bash
python3 logo/source/draw.py
```

draws all SVG files. The colors are at the top of [`draw.py`](source/draw.py), and so are the sizes of the word.
The sizes of the small sign are in the function `sign`. Then

```bash
python3 logo/source/export.py
```

makes the PNG and ICO files. It needs `rsvg-convert`, which is a part of librsvg.

The two small lines of the social preview are outlines of letters from Adwaita Sans.
[`tagline.py`](source/tagline.py) makes them, and says how to change them.
