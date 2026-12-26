"""Makes tagline.json, the two small lines of the social preview as outlines:

    python3 tagline.py AdwaitaSans-Regular.ttf

To change them, change LINES, run this, and then draw.py and export.py. The font is at
https://gitlab.gnome.org/GNOME/adwaita-fonts (with Nix: `nix build nixpkgs#adwaita-fonts` puts it into
result/share/fonts/Adwaita). The script needs fontTools (`pip install fonttools`, or with Nix:
`nix-shell -p 'python3.withPackages (p: [ p.fonttools ])'`)."""
import json
import sys
from pathlib import Path

if len(sys.argv) != 2:
    sys.exit(__doc__)

from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen
from fontTools.ttLib import TTFont
from fontTools.varLib.instancer import instantiateVariableFont

LINES = ['Smart contracts for the Internet Computer:', 'write and prove them in Lean 4']
SIZE, WEIGHT = 42, 450


def kerning(font):
    """gives a function: how much the distance of two letters differs from what their widths say"""
    table = font['GPOS'].table
    numbers = {i for record in table.FeatureList.FeatureRecord if record.FeatureTag == 'kern'
               for i in record.Feature.LookupListIndex}
    lookups = [[getattr(part, 'ExtSubTable', part) for part in table.LookupList.Lookup[i].SubTable] for i in numbers]

    def value(parts, left, right):
        """from one lookup: its first part that knows the pair counts"""
        for part in parts:
            if part.LookupType != 2 or left not in part.Coverage.glyphs:
                continue
            if part.Format == 1:
                for record in part.PairSet[part.Coverage.glyphs.index(left)].PairValueRecord:
                    if record.SecondGlyph == right:
                        return getattr(record.Value1, 'XAdvance', 0)
            else:
                first, second = part.ClassDef1.classDefs.get(left, 0), part.ClassDef2.classDefs.get(right, 0)
                distance = getattr(part.Class1Record[first].Class2Record[second].Value1, 'XAdvance', 0)
                if distance or second:
                    return distance
        return 0
    return lambda left, right: sum(value(parts, left, right) for parts in lookups)


def num(value):
    return f'{value:.2f}'.rstrip('0').rstrip('.')


font = instantiateVariableFont(TTFont(sys.argv[1]), {'wght': WEIGHT, 'opsz': 32})
scale = SIZE / font['head'].unitsPerEm
glyphs, names, kern = font.getGlyphSet(), font.getBestCmap(), kerning(font)
lines = []
for text in LINES:
    x, outline, before = 0, '', None
    for name in (names[ord(letter)] for letter in text):
        if before:
            x += kern(before, name) * scale
        pen = SVGPathPen(glyphs, ntos=num)
        glyphs[name].draw(TransformPen(pen, (scale, 0, 0, -scale, x, 0)))
        outline += pen.getCommands()
        x += glyphs[name].width * scale
        before = name
    lines.append({'text': text, 'width': round(x, 2), 'outline': outline})
about = (f'The two lines of the social preview as outlines, {SIZE} pixels high. '
         f'Font: Adwaita Sans (weight {WEIGHT}), SIL Open Font License 1.1.')
(Path(__file__).resolve().parent / 'tagline.json').write_text(json.dumps(
    {'about': about, 'cap_height': round(font['OS/2'].sCapHeight * scale, 2), 'line_distance': round(1.42 * SIZE, 2),
     'lines': lines}, indent=1) + '\n')
