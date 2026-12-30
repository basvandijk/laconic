# Makes Rfc9380.lean from the text of RFC 9380:
#   curl -sS https://www.rfc-editor.org/rfc/rfc9380.txt | python3 -I rfc9380.py > Rfc9380.lean
import re, sys

rfc = sys.stdin.read()

def section(title, end):
    """The text from a title, not the one in the table of contents, to the next title."""
    start = rfc.rindex("\n" + title)
    return rfc[start:rfc.index("\n" + end, start)]

def fields(text):
    """The lines `name = value`, where a value can go on in the next lines."""
    result = []
    for line in text.splitlines():
        if m := re.fullmatch(r"   ([A-Za-z_]\S*(?: \S+)?) *= ?(.*)", line):
            result.append([m[1].strip(), m[2].strip()])
        elif m := re.fullmatch(r"    +(\S+)", line):
            result[-1][1] += m[1]
    return result

def vectors(text):
    """Each vector begins with its message."""
    result = []
    for name, value in fields(text):
        if name == "msg":
            result.append({})
        if result:
            result[-1][name] = value
    return result

def message(v):
    m = v["msg"]
    assert m in ["", "abc", "abcdef0123456789", "q128_" + 128 * "q", "a512_" + 512 * "a"]
    return f'"{m[:5]}" ++ "".pushn \'{m[5]}\' {len(m) - 5}' if len(m) > 100 else f'"{m}"'

def number(s):
    assert re.fullmatch("[0-9a-f]{96}", s)
    return "0x" + s

def suite(name, comment, title, end):
    vs = vectors(section(title, end))
    assert len(vs) == 5
    print(f"\n/-- {comment} -/\ndef {name} : List Hashed := [")
    for i, v in enumerate(vs):
        points = ["Q"] if "Q.x" in v else ["Q0", "Q1"]
        print(f"  {{ message := {message(v)}")
        print("    u := [" + ",\n      ".join(number(v[f"u[{k}]"]) for k in range(len(points))) + "]")
        print("    Q := [" + ",\n      ".join(f"({number(v[q + '.x'])},\n        {number(v[q + '.y'])})" for q in points) + "]")
        print(f"    P := ({number(v['P.x'])},\n      {number(v['P.y'])}) }}" + ("," if i < 4 else "]"))

print('''/-
The test vectors of RFC 9380, "Hashing to Elliptic Curves". `rfc9380.py` has made this file from the text of the RFC.
-/
import IC.Principal

namespace Tests.Bls12381.Rfc9380
open IC

/-- A message, the numbers `u` that it becomes, the points `Q` of the curve that these become, and the point `P` of the group. -/
structure Hashed where
  message : String
  u : List Nat
  Q : List (Nat × Nat)
  P : Nat × Nat''')
suite("randomOracle", "Appendix J.9.1: the suite `BLS12381G1_XMD:SHA-256_SSWU_RO_`.", "J.9.1.  BLS12381G1_XMD:SHA-256_SSWU_RO_", "J.9.2.")
suite("nonUniform", "Appendix J.9.2: the suite `BLS12381G1_XMD:SHA-256_SSWU_NU_`, which takes only one number.",
      "J.9.2.  BLS12381G1_XMD:SHA-256_SSWU_NU_", "J.10.")

print("\n/-- Appendix K.1: messages, sizes, and the bytes that `expand_message_xmd` with SHA-256 makes of them. -/")
print("def expanded : List (String × Nat × ByteArray) := [")
vs = vectors(section("K.1.  expand_message_xmd(SHA-256)", "K.2."))
assert len(vs) == 10
print(",\n".join(f'  ({message(v)}, {int(v["len_in_bytes"], 16)}, hex! "{v["uniform_bytes"]}")' for v in vs) + "]")

table = {}
for m in re.finditer(r"k_\((\d),(\d+)\) = (0x[0-9a-f]+(?:\n +[0-9a-f]+(?=\n))*)", section("E.2.  11-Isogeny Map for BLS12-381 G1", "E.3.")):
    table[int(m[1]), int(m[2])] = re.sub(r"\s", "", m[3])
assert len(table) == 53
print('''
/-- Appendix E.2: the coefficients of the map from the other curve, for `1`, `x`, `x²` and so on: the numerator and denominator of the
x-coordinate, and those of the y-coordinate divided by the old one. The RFC leaves out the last coefficient of the denominators, which is 1. -/
def isogeny : List (List Nat) := [''')
rows = [[table[i, k] for k in range(sum(a == i for a, _ in table))] + (["1"] if i in (2, 4) else []) for i in (1, 2, 3, 4)]
print(",\n".join("  [" + ",\n    ".join(row) + "]" for row in rows) + "]")
print("\nend Tests.Bls12381.Rfc9380")
