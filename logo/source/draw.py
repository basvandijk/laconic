"""Draws the logo: `python3 draw.py` writes all SVG files, into the directory above this one. It needs only Python.

The name holds two signs. The A is turned and means "for all". C and O are one line, the infinity sign, open at the
C. laconic*.svg is the word, and sign*.svg the small sign, in which the A slots into the infinity sign. The avatar,
the icons and the social preview are made of them. export.py makes the PNG and ICO files.

Every shape is a filled outline, and all gaps are real. Nothing overlaps, except the parts of the infinity sign in
color: they do so a little, so that no light shines through where they meet.

y points down, as in SVG. Angles are in degrees."""
import json
import zlib
from math import atan2, ceil, cos, degrees, hypot, pi, radians, sin, sqrt, tan
from pathlib import Path
from typing import NamedTuple

SOURCE = Path(__file__).resolve().parent

# ---- Colors ------------------------------------------------------------------------------------
# A palette has a color for the letters, and one or five for the infinity sign. With five it is drawn as two bands:
# one is blue, the other goes from purple over pink and orange to yellow. These are the colors of DFINITY's logo. On
# dark only the purple is lighter: theirs would sink into the background, and here it is the back of the letter C.
# LIGHT and DARK need the same number of colors, because favicon.svg holds both.
LIGHT = '#0E031F', ('#29ABE2', '#522785', '#ED1E79', '#F15A24', '#FBB03B')
DARK = '#FFFFFF', ('#29ABE2', '#7440B8', '#ED1E79', '#F15A24', '#FBB03B')
BLACK = '#000000', '#000000'
WHITE = '#FFFFFF', '#FFFFFF'
GROUND = '#0E031F'                                      # behind the avatar, the icons and the dark social preview
SMALL_ON_LIGHT, SMALL_ON_DARK = '#4D4659', '#BDB6CB'    # the small lines of the social preview

# ---- Sizes of the word -------------------------------------------------------------------------
# The cap line and the base line fall on whole pixels at every height that is a multiple of 12 pixels. So the letters
# are sharp there.
HEIGHT, TOP, BASE = 240, 20, 220
CAP, MIDDLE = BASE - TOP, (TOP + BASE) / 2
STEM, LEVEL = 34, 30                # upright strokes; level strokes (the foot of the L, the bar of the A)
ROUND, SIDE, FLAT = 103, 34, 31     # round letters: radius (3 more than half the cap height); sides; top and bottom
CUT = 50                            # both C's end at this angle, above and below the horizontal

# The A: how far its arms lean to the side for one up (in the small sign too), how wide its foot is, where it begins,
# and the gaps beside it.
LEAN, FOOT, A_LEFT, L_A, A_C = 3 / 8, 41, 68, 34, 34

# The infinity sign: from the center of the C to that of the O; the strand between them, its thickness and its angle;
# how far the point inside the O lies below the middle.
APART, STRAND, SLOPE, LOW = 195, 33, 67, 3

# The N: its width, its stems, the level width of its diagonal; its white corners go a little deeper.
N_WIDE, N_STEM, N_DIAGONAL, N_DEEP = 165, 33, 38, 3

# Gaps. Two upright stems side by side need more white than a stem and a round letter.
O_N, N_I, I_C = 38, 49, 38


# ---- Points and outlines -----------------------------------------------------------------------
def num(value):
    """with two decimals at most"""
    text = f'{value:.2f}'.rstrip('0').rstrip('.')
    return '0' if text == '-0' else text


def coordinates(*points):
    return ' '.join(num(value) for point in points for value in point)


def polygon(first, *others):
    """a closed outline"""
    outline, before = 'M' + coordinates(first), first
    for point in others:
        if num(before[1]) == num(point[1]):
            outline += 'H' + num(point[0])
        elif num(before[0]) == num(point[0]):
            outline += 'V' + num(point[1])
        else:
            outline += 'L' + coordinates(point)
        before = point
    return outline + 'Z'


def box(x, y, width, height):
    return polygon((x, y), (x + width, y), (x + width, y + height), (x, y + height))


def step(point, direction, length):
    return point[0] + length * direction[0], point[1] + length * direction[1]


def between(p, q, t):
    return p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])


def distance(p, q):
    return hypot(q[0] - p[0], q[1] - p[1])


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def direction(angle):
    return cos(radians(angle)), sin(radians(angle))


# ---- Edges: lists of cubic curves, with four points each ---------------------------------------
def first_part(curve, t):
    """the curve from its beginning to t (0 to 1)"""
    p, q, r = (between(curve[i], curve[i + 1], t) for i in range(3))
    s, u = between(p, q, t), between(q, r, t)
    return curve[0], p, s, between(s, u, t)


def until(edge, test):
    """the edge up to the place where the test becomes true"""
    low, high = 0, len(edge)
    for _ in range(50):
        middle = (low + high) / 2
        i = min(int(middle), len(edge) - 1)
        if test(first_part(edge[i], middle - i)[3]):
            high = middle
        else:
            low = middle
    i = int(low)
    return edge[:i] + [first_part(edge[i], low - i)]


def back(edge):
    return [curve[::-1] for curve in edge[::-1]]


def curves(edge):
    return ''.join('C' + coordinates(*curve[1:]) for curve in edge)


class Oval:
    """a circle or an upright ellipse, 2a wide and 2b high"""

    def __init__(self, center, a, b):
        self.center, self.a, self.b = center, a, b

    def at(self, angle):
        """the point that the center sees at this angle"""
        u = direction(angle)
        return step(self.center, u, 1 / hypot(u[0] / self.a, u[1] / self.b))

    def along(self, angle):
        """the direction of the oval there, with the clock, as long as its radius in that direction"""
        t = atan2(sin(radians(angle)) / self.b, cos(radians(angle)) / self.a)
        return -self.a * sin(t), self.b * cos(t)

    def arc(self, turn, p, q):
        """from p to q along the oval; turn 1 is with the clock"""
        def angle(point):
            return atan2((point[1] - self.center[1]) / self.b, (point[0] - self.center[0]) / self.a)
        way = (angle(q) - angle(p)) % (2 * pi)
        large = int((way if turn else 2 * pi - way) > pi)
        return f'A{coordinates((self.a, self.b))} 0 {large} {turn} {coordinates(q)}'

    def cut_by(self, p, u):
        """the upper one of the two points where the line through p with the direction u meets the oval"""
        x, y = p[0] - self.center[0], p[1] - self.center[1]
        f = (u[0] / self.a)**2 + (u[1] / self.b)**2
        g = x * u[0] / self.a**2 + y * u[1] / self.b**2
        h = (x / self.a)**2 + (y / self.b)**2 - 1
        root = sqrt(g * g - f * h)
        return min((step(p, u, (k - g) / f) for k in (root, -root)), key=lambda point: point[1])

    def leave(self, p, u):
        """The oval runs into the straight line through p with the direction u, along one cubic. These are its first
        three points: there it has the direction and the bend of the oval. Its last point may be any later one of the
        line: there it has no bend."""
        x, y = p[0] - self.center[0], p[1] - self.center[1]
        turn = 1 if cross((x, y), u) > 0 else -1        # round the center with the clock or against it
        # The oval is parallel to the line where its normal has the angle w (in radians), and `room` away from it.
        w = atan2(-turn * u[0], turn * u[1])
        room = x * cos(w) + y * sin(w) - hypot(self.a * cos(w), self.b * sin(w))
        if room < 0:
            raise ValueError('the strand would cut into a round letter: make APART larger or SLOPE steeper')
        # A spiral between a circle and a line begins this much earlier, and so does the cubic.
        w -= turn * sqrt(6 * room / ((self.a + self.b) / 2))
        # The point there, and the direction and the bend of the oval in it.
        h = hypot(self.a * cos(w), self.b * sin(w))
        q = self.center[0] + self.a**2 * cos(w) / h, self.center[1] + self.b**2 * sin(w) / h
        t, bend = (-turn * sin(w), turn * cos(w)), h**3 / (self.a * self.b)**2
        k = cross((p[0] - q[0], p[1] - q[1]), u) / cross(t, u)
        corner = step(q, t, k)
        return q, corner, step(corner, u, 1.5 * bend * k * k / abs(cross(t, u)))


def strand(one, other, p, u):
    """the edge from one oval to the other, along the line through p with the direction u: two cubics that meet where
    neither of them is bent"""
    q1, a1, b1 = one.leave(p, u)
    q2, a2, b2 = other.leave(p, (-u[0], -u[1]))
    if (b2[0] - b1[0]) * u[0] + (b2[1] - b1[1]) * u[1] < 0:
        raise ValueError('the strand is too short for its two bends: make APART smaller or SLOPE less steep')
    middle = between(b1, b2, distance(a1, b1) / (distance(a1, b1) + distance(a2, b2)))
    return [(q1, a1, b1, middle), (middle, b2, a2, q2)]


def fold(outside, inside, a, b):
    """from the outer oval, at the angle a, to the inner one, at the angle b: a cubic that leaves and arrives along
    them, like the edge of a ribbon that turns over"""
    p, q, k = outside.at(a), inside.at(b), 4 / 3 * tan(radians(b - a) / 4)
    return [(p, step(p, outside.along(a), k), step(q, inside.along(b), -k), q)]


# ---- Letters -----------------------------------------------------------------------------------
def letter_l(end):
    """end: where its foot ends on the base line. There it is cut like the side of the A beside it."""
    return polygon((0, TOP), (STEM, TOP), (STEM, BASE - LEVEL), (end - LEAN * LEVEL, BASE - LEVEL), (end, BASE),
                   (0, BASE))


def turned_a(axis, top, base, arm, bar, level, foot, tip):
    """arm: level width of its arms at the top; bar: from the top down to the bar; level: thickness of the bar; foot:
    width of the foot; tip: how high above the foot the white between the arms ends"""
    half, tip = LEAN * (base - top) + foot / 2, base - tip
    upper, lower = top + bar, top + bar + level

    def white(y):
        """half the white between the arms, at the height y"""
        return (half - arm) * (tip - y) / (tip - top)
    return (polygon((axis - half, top), (axis - half + arm, top), (axis - white(upper), upper),
                    (axis + white(upper), upper), (axis + half - arm, top), (axis + half, top),
                    (axis + foot / 2, base), (axis - foot / 2, base))
            + polygon((axis - white(lower), lower), (axis, tip), (axis + white(lower), lower)))


def letter_n(x):
    right = x + N_WIDE
    deep = CAP * (N_WIDE - N_STEM - N_DIAGONAL) / (N_WIDE - N_DIAGONAL) + N_DEEP
    return polygon((x, TOP), (x + N_DIAGONAL, TOP), (right - N_STEM, TOP + deep), (right - N_STEM, TOP),
                   (right, TOP), (right, BASE), (right - N_DIAGONAL, BASE), (x + N_STEM, BASE - deep),
                   (x + N_STEM, BASE), (x, BASE))


def ring(center, radius, side, flat):
    return Oval(center, radius, radius), Oval(center, radius - side, radius - flat)


def letter_c(x):
    """x: its center"""
    outside, inside = ring((x, MIDDLE), ROUND, SIDE, FLAT)
    a, b, c, d = outside.at(-CUT), outside.at(CUT), inside.at(CUT), inside.at(-CUT)
    return 'M' + coordinates(a) + outside.arc(0, a, b) + 'L' + coordinates(c) + inside.arc(1, c, d) + 'Z'


# ---- The infinity sign -------------------------------------------------------------------------
class Loop(NamedTuple):
    """`whole` is the outline in one piece, for one color. The rest is the same as two bands: `blue` has the two
    visible pieces of the blue one, and `parts` the three parts of the other one, each with the two points between
    which its color changes."""
    whole: str
    blue: tuple
    parts: tuple


def loop(center, apart, radius, side, flat, thick, slope, low, end, blue_end, change):
    """C and O as one line. It runs from the end of the C over its back and its foot up to the head of the O, round
    the O, and ends in its own side.

    center: of the C; apart: from there to the center of the O; thick, slope: of the strand between them; end: gives
    the two corners where the C ends, on its outer and its inner oval; low: the white of the O has its corner this
    much below the middle, so that the line gets thinner where it ends, and the joint does not get dark.

    If the strand were straight, the bend of the circles would stop at once, and the eye sees that as a kink. So each
    edge of it leaves its circle a little earlier, with exactly the bend of the circle, and loses it evenly until the
    middle of the strand.

    In color the line is two bands, like a ribbon that turns over. The blue one is the top of the C and the bottom of
    the O, as if it went on behind the strand. The other one is all the rest. Where they meet, blue gets thinner along
    the outer edge until it is gone. blue_end: at this angle on the C it is gone. At the end of the C, or at the
    second angle if there is one, it fills the line.

    The colors of the other band run along the line, and no single gradient can do that. So it has three parts, which
    meet where the pink and the orange do not change: C, strand and O. change: where the color changes in each of
    them, in radii from the center of the letter, or from the middle of the strand."""
    other = center[0] + apart, center[1]
    c_out, c_in = ring(center, radius, side, flat)
    o_out, o_in = ring(other, radius, side, flat)

    # The two edges of the strand: the upper one, on its left side, goes from inside the C to the outside of the O,
    # the lower one from outside the C to the inside of the O.
    middle, up = between(center, other, .5), direction(-slope)
    left = up[1], -up[0]
    upper = strand(c_in, o_out, step(middle, left, thick / 2), up)
    lower = strand(c_out, o_in, step(middle, left, -thick / 2), up)
    if distance(lower[0][0], other) < radius:
        raise ValueError('the strand would leave the C inside the O: make APART larger')

    # The lower edge is seen below the O, and again within it, from above down to the corner.
    foot = until(lower, lambda point: distance(point, other) < radius)
    head = until(back(lower), lambda point: point[1] > center[1] + low)
    corner = head[-1][3]
    last = o_in.leave(corner, (-up[0], up[1])) + (corner,)
    end_out, end_in = end(c_out, c_in)
    whole = ('M' + coordinates(end_out) + c_out.arc(0, end_out, foot[0][0]) + curves(foot)
             + o_out.arc(0, foot[-1][3], upper[-1][3]) + curves(back(upper)) + c_in.arc(1, upper[0][0], end_in) + 'Z'
             + 'M' + coordinates(corner) + curves(back(head)) + o_in.arc(1, head[0][0], last[0]) + curves([last])
             + 'Z')

    def seen(letter, point):
        """the angle at which the center of a letter sees a point"""
        return degrees(atan2(point[1] - letter[1], point[0] - letter[0])) % 360

    # Where the bands meet: a fold on the C, and one on the O, which ends at the latest where the inner edge of the O
    # turns off into the corner.
    angles_c = blue_end if len(blue_end) == 2 else (*blue_end, seen(center, end_in))
    angles_o = 10, min(92, seen(other, last[0]))
    fold_c, fold_o = fold(c_out, c_in, *angles_c), fold(o_out, o_in, *angles_o)

    # Blue goes on a little below the other band, so that no light shines through. There it stays 2 inside the outer
    # edge, so that it does not show beside it.
    def below(letter, inside, angles):
        return fold(Oval(letter, radius - 2, radius - 2), inside, *(angle - 8 for angle in angles))
    low_c, low_o = below(center, c_in, angles_c), below(other, o_in, angles_o)
    blue = ('M' + coordinates(end_out) + c_out.arc(0, end_out, fold_c[0][0]) + 'L' + coordinates(low_c[0][0])
            + curves(low_c) + c_in.arc(1, low_c[0][3], end_in) + 'Z',
            'M' + coordinates(fold_o[0][0]) + o_out.arc(1, fold_o[0][0], foot[-1][3])
            + 'L' + coordinates(middle, corner) + curves(back([last])) + o_in.arc(0, last[0], low_o[0][3])
            + curves(back(low_o)) + 'Z')

    # The strand ends at the angle v on the C and at w on the O, at least 6 degrees before its edges leave them. In
    # its middle it goes on below both.
    v = max(64, ceil(max(seen(center, upper[0][0]), seen(center, lower[0][0]))) + 6)
    w = v + 180
    under_c = between(c_out.at(v + 14), c_in.at(v + 14), .5)
    under_o = between(o_out.at(w + 14), o_in.at(w + 14), .5)
    # The inner edge of the C has two arcs: rounded ends do not say well where the center of half an oval is.
    part_c = ('M' + coordinates(fold_c[0][0]) + c_out.arc(0, fold_c[0][0], c_out.at(v - 1))
              + 'L' + coordinates(c_in.at(v - 1)) + c_in.arc(1, c_in.at(v - 1), c_in.at(150))
              + c_in.arc(1, c_in.at(150), fold_c[0][3]) + curves(back(fold_c)) + 'Z')
    part_s = ('M' + coordinates(c_out.at(v)) + c_out.arc(0, c_out.at(v), lower[0][0]) + curves(lower)
              + o_in.arc(1, lower[-1][3], o_in.at(w)) + 'L' + coordinates(under_o, o_out.at(w))
              + o_out.arc(0, o_out.at(w), upper[-1][3]) + curves(back(upper)) + c_in.arc(1, upper[0][0], c_in.at(v))
              + 'L' + coordinates(under_c) + 'Z')
    part_o = ('M' + coordinates(o_in.at(w - 1)) + o_in.arc(1, o_in.at(w - 1), fold_o[0][3]) + curves(back(fold_o))
              + o_out.arc(0, fold_o[0][0], o_out.at(w - 1)) + 'Z')

    def with_color(outline, start, way, places):
        return outline, *(step(start, direction(way), place * radius) for place in places)
    # On the C and on the O the color changes at 46 degrees, and on the strand along it.
    parts = (with_color(part_c, center, 46, change[0]), with_color(part_s, middle, -slope, change[1]),
             with_color(part_o, other, 46, change[2]))
    return Loop(whole, blue, parts)


# ---- The word and the small sign ---------------------------------------------------------------
def word():
    """its shapes in reading order, and the place of its right edge; the left edge is at 0"""
    half, slant = LEAN * CAP + FOOT / 2, hypot(1, LEAN)     # slant: how long the side of the A is for one up
    l_end = A_LEFT + LEAN * CAP - L_A * slant
    a_side = A_LEFT + 2 * half - LEAN * CAP / 2             # the right side of the A, at half height
    c = round(a_side + (A_C + ROUND) * slant)
    n = c + APART + ROUND + O_N
    i = n + N_WIDE + N_I
    last = i + STEM + I_C + ROUND
    infinity = loop((c, MIDDLE), APART, ROUND, SIDE, FLAT, STRAND, SLOPE, LOW,
                    end=lambda outside, inside: (outside.at(-CUT), inside.at(-CUT)),
                    blue_end=(190, 272), change=((-.78, .56), (-.68, .68), (-.6, .48)))
    shapes = [letter_l(l_end), turned_a(A_LEFT + half, TOP, BASE, 36, 50, LEVEL, FOOT, LEVEL), infinity,
              letter_n(n), box(i, TOP, STEM, CAP), letter_c(last)]
    return shapes, last + ROUND * cos(radians(CUT))


SQUARE = 512


def sign():
    """The turned A slots into the opening of the infinity sign. The end of the C is cut parallel to its left arm, and
    the strand is parallel to its right arm. The white beside its foot is 30 wide on both sides.

    It fills the height of a square of 512. One pixel of an icon with 16 pixels is 32 units, so all strokes are almost
    two pixels wide there."""
    radius, side, flat, center = 128, 60, 57, (165.3, 384)
    axis, height, foot, gap = 192, 336, 70, 30
    slant, slope = hypot(1, LEAN), degrees(atan2(1, LEAN))
    # So near can the straight edge of the strand come to the center of the O: there it touches the white inside. The
    # bends of the strand need 4.5 more.
    nearest = hypot((radius - side) * sin(radians(slope)), (radius - flat) * cos(radians(slope)))
    apart = (radius + nearest) * slant + 4.5
    corner = axis - foot / 2 - gap * slant, height
    return [turned_a(axis, 0, height, 62, 74, 54, foot, 52),
            loop(center, apart, radius, side, flat, side, slope, 2,
                 end=lambda *ovals: [oval.cut_by(corner, (-LEAN, -1)) for oval in ovals],
                 blue_end=(164,), change=((-.45, .51), (-.62, .62), (-.52, .5)))]


# ---- SVG ---------------------------------------------------------------------------------------
def path(paint, outline):
    return f'<path {paint} d="{outline}"/>\n'


def gradient(first, last, p, q):
    """from the first color, in p, to the last one, in q: its definition, and the paint that uses it

    The change begins and ends slowly, otherwise a line would show where the flat color begins. The name is made from
    the content, so what is the same in a drawing has the same name."""
    def mixed(k):
        channels = ((int(first[i:i + 2], 16) * (9 - k) + int(last[i:i + 2], 16) * k) / 9 for i in (1, 3, 5))
        return '#' + ''.join(f'{round(channel):02X}' for channel in channels)
    stops = ''.join(f'<stop offset="{num(i / 5)}" stop-color="{mixed(k)}"/>'
                    for i, k in enumerate((0, 1, 3, 6, 8, 9)))
    line = f'x1="{num(p[0])}" y1="{num(p[1])}" x2="{num(q[0])}" y2="{num(q[1])}"'
    body = f'gradientUnits="userSpaceOnUse" {line}>{stops}'
    name = f'g{zlib.crc32(body.encode()):08x}'
    return f'<linearGradient id="{name}" {body}</linearGradient>\n', f'fill="url(#{name})"'


def two_bands(infinity, colors):
    blue, purple, pink, orange, yellow = colors
    (part_c, *line_c), (part_s, *line_s), (part_o, *line_o) = infinity.parts
    # The C and the O lie on the ends of the strand.
    layers = [(part_s, gradient(pink, orange, *line_s)), (part_c, gradient(purple, pink, *line_c)),
              (part_o, gradient(orange, yellow, *line_o))]
    return ('<defs>\n' + ''.join(definition for _, (definition, _) in layers) + '</defs>\n'
            + ''.join(path(f'fill="{blue}"', outline) for outline in infinity.blue)
            + ''.join(path(paint, outline) for outline, (_, paint) in layers))


def painted(shapes, palette):
    letters, infinity = palette
    drawing = ''
    for shape in shapes:
        if not isinstance(shape, Loop):
            drawing += path(f'fill="{letters}"', shape)
        elif isinstance(infinity, tuple):
            drawing += two_bands(shape, infinity)
        else:
            drawing += path(f'fill="{infinity}"', shape.whole)
    return drawing


def moved(body, scale, x, y):
    return f'<g transform="translate({num(x)} {num(y)}) scale({scale:g})">\n{body}</g>\n'


def ground(width, height, color):
    return path(f'fill="{color}"', box(0, 0, width, height))


def write(name, width, height, body):
    """Its gradients get names that no other file has. If a web page held two drawings with the same names and hid the
    first one, the second one would lose its colors."""
    own = f'g{zlib.crc32(name.encode()):08x}-'
    body = body.replace(' id="', f' id="{own}').replace('url(#', f'url(#{own}')
    (SOURCE.parent / name).write_text(
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {num(width)} {num(height)}">\n{body}</svg>\n')


# ---- The files ---------------------------------------------------------------------------------
def favicon():
    """the sign, with the colors for dark if the browser asks for them: what is not the same in both is there twice"""
    def only(name, line):
        return line.replace('<path', f'<path class="{name}"')
    lines = zip(*(painted(sign(), palette).splitlines(True) for palette in (LIGHT, DARK)))
    return ('<style>.dark{display:none}@media(prefers-color-scheme:dark){.light{display:none}.dark{display:inline}}'
            '</style>\n' + ''.join(a if a == b else only('light', a) + only('dark', b) for a, b in lines))


def tile():
    """the sign on a dark tile with round corners, for icons that cannot know what is behind them; at 16 pixels the
    upper and the lower edge of the sign fall on whole pixels"""
    r, e = 96, SQUARE
    outline = (f'M{r} 0H{e - r}A{r} {r} 0 0 1 {e} {r}V{e - r}A{r} {r} 0 0 1 {e - r} {e}H{r}'
               f'A{r} {r} 0 0 1 0 {e - r}V{r}A{r} {r} 0 0 1 {r} 0Z')
    return path(f'fill="{GROUND}"', outline) + moved(painted(sign(), DARK), .875, 32, 32)


def avatar():
    """the sign in the middle, a little further to the right, so that it looks centered in a round frame too"""
    return ground(SQUARE, SQUARE, GROUND) + moved(painted(sign(), DARK), .7, 83.2, 76.8)


PREVIEW = 1280, 640     # export.py has the height too


def social_preview(palette, color, small):
    """the picture for links in chats and social media: the word and the small lines, together in the middle"""
    (width, height), scale, gap = PREVIEW, 960 / 1160, 70       # the word is 960 wide
    shapes, right = word()
    text = json.loads((SOURCE / 'tagline.json').read_text())
    cap, line_distance, lines = text['cap_height'], text['line_distance'], text['lines']
    # 4 above the middle, because the letter p reaches below the last base line.
    y = (height - CAP * scale - gap - cap - (len(lines) - 1) * line_distance) / 2 - 4
    base = y + CAP * scale + gap + cap
    drawing = (ground(width, height, color)
               + moved(painted(shapes, palette), scale, (width - right * scale) / 2, y - TOP * scale))
    for i, line in enumerate(lines):
        place = f'translate({num((width - line["width"]) / 2)} {num(base + i * line_distance)})'
        drawing += path(f'fill="{small}" transform="{place}"', line['outline'])
    return drawing


if __name__ == '__main__':
    shapes, right = word()
    for name, palette in (('', LIGHT), ('-dark', DARK), ('-black', BLACK), ('-white', WHITE)):
        write(f'laconic{name}.svg', ceil(right), HEIGHT, painted(shapes, palette))
        write(f'sign{name}.svg', SQUARE, SQUARE, painted(sign(), palette))
    write('favicon.svg', SQUARE, SQUARE, favicon())
    write('favicon-tile.svg', SQUARE, SQUARE, tile())
    write('avatar.svg', SQUARE, SQUARE, avatar())
    write('social-preview.svg', *PREVIEW, social_preview(DARK, GROUND, SMALL_ON_DARK))
    write('social-preview-light.svg', *PREVIEW, social_preview(LIGHT, '#FFFFFF', SMALL_ON_LIGHT))
