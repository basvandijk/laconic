# Makes secp256k1.csv, secp256r1.csv and ed25519.csv from three files of Wycheproof, which are in
# https://github.com/C2SP/wycheproof/tree/cb2308fa39/testvectors_v1:
#   python3 -I wycheproof.py FOLDER_WITH_THESE_FILES
# The columns are those of bip340.csv, which is as its authors have made it. Only the signatures of these files can have a wrong size.
import json, pathlib, sys

def compressed(key):
    """A point in 33 bytes instead of 65."""
    n = key["uncompressed"]
    assert n[:2] == "04" and len(n) == 130
    return f"{2 + int(n[-1], 16) % 2:02x}{n[2:66]}"

folder = pathlib.Path(sys.argv[1])
for target, source, key in [("secp256k1.csv", "ecdsa_secp256k1_sha256_p1363_test.json", compressed), ("secp256r1.csv", "ecdsa_secp256r1_sha256_p1363_test.json", compressed),
                            ("ed25519.csv", "ed25519_test.json", lambda key: key["pk"])]:
    tests = json.loads((folder / source).read_text())
    lines = [f"{t['tcId']},{key(group['publicKey'])},{t['msg']},{t['sig']},{t['result']},{t['comment']}" for group in tests["testGroups"] for t in group["tests"]]
    assert len(lines) == tests["numberOfTests"] and not any("\n" in line for line in lines)
    pathlib.Path(__file__).with_name(target).write_text("\n".join(["index,public key,message,signature,verification result,comment"] + lines) + "\n")
