"""Makes the PNG and ICO files from the drawings: run draw.py first, then `python3 export.py`.

It needs rsvg-convert, which is a part of librsvg (with Nix: `nix shell nixpkgs#librsvg`)."""
import shutil
import struct
import subprocess
import sys
from pathlib import Path

LOGO = Path(__file__).resolve().parent.parent


def png(name, height):
    """a drawing as a PNG of this height"""
    return subprocess.run(['rsvg-convert', '-h', str(height), LOGO / f'{name}.svg'], check=True,
                          stdout=subprocess.PIPE).stdout


def ico(name, sizes):
    """An icon file is a table of contents, followed by a PNG for each size."""
    pictures = [png(name, size) for size in sizes]
    contents, place = struct.pack('<HHH', 0, 1, len(sizes)), 6 + 16 * len(sizes)
    for size, picture in zip(sizes, pictures):
        contents += struct.pack('<BBBBHHII', size, size, 0, 0, 1, 32, len(picture), place)
        place += len(picture)
    return contents + b''.join(pictures)


if not shutil.which('rsvg-convert'):
    sys.exit('rsvg-convert is missing. It is a part of librsvg (with Nix: `nix shell nixpkgs#librsvg`).')
for name, height in (('laconic', 360), ('laconic-dark', 360), ('sign', 1024), ('sign-dark', 1024), ('avatar', 512),
                     ('social-preview', 640), ('social-preview-light', 640)):
    (LOGO / f'{name}.png').write_bytes(png(name, height))
(LOGO / 'apple-touch-icon.png').write_bytes(png('avatar', 180))
(LOGO / 'favicon.ico').write_bytes(ico('favicon-tile', (16, 32, 48)))
