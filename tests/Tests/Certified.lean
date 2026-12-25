/-
SHA-256 and hash trees: known answers.
-/
import IC
import Tests.Same

namespace Tests.Certified

open IC HashTree

/-! ## SHA-256 -/

#guard sha256 .empty == hex! "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
-- The examples of FIPS 180: a message of one block, and one whose padding needs a second one.
#guard sha256 "abc".toUTF8 == hex! "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 == hex! "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

/-- Hashes a message of each size below `n`: the hash of the one before it, cut off or with more bytes after it. -/
def chain (n : Nat) : ByteArray := (List.range n).foldl (init := .empty) fun hash i =>
  sha256 ((hash ++ ⟨Array.ofFn fun k : Fin i => (7 * k.val + i).toUInt8⟩).extract 0 i)
-- Python's `hashlib` says this.
#guard chain 333 == hex! "30a6d38965001da4f3a081fb3818164ccf9b7cc01e5fb68b40eff38b8492f5ea"

/-! ## The example in the specification -/

private def label (s : String) (t : HashTree) : HashTree := .labeled s.toUTF8 t
private def text (s : String) : HashTree := .leaf s.toUTF8
private def pruned (t : HashTree) : HashTree := .pruned t.digest

def example₁ : HashTree :=
  .fork (.fork (label "a" (.fork (.fork (label "x" (text "hello")) .empty) (label "y" (text "world")))) (label "b" (text "good")))
    (.fork (label "c" .empty) (label "d" (text "morning")))
/-- The same tree, showing only `/a/y`, `/ax` and `/d`. -/
def example₂ : HashTree :=
  .fork (.fork (label "a" (.fork (pruned (.fork (label "x" (text "hello")) .empty)) (label "y" (text "world")))) (label "b" (pruned (text "good"))))
    (.fork (pruned (label "c" .empty)) (label "d" (text "morning")))

#guard example₁.rootHash == hex! "eb5c5b2195e62d996b84c9bcc8259d19a83786a2f59e0878cec84c811f669aa0"
#guard example₂.digest == example₁.digest
#guard example₁.pushCbor .empty == hex! "8301830183024161830183018302417882034568656c6c6f810083024179820345776f726c6483024162820344676f6f648301830241638100830241648203476d6f726e696e67"
#guard example₂.pushCbor .empty == hex! "83018301830241618301820458201b4feff9bef8131788b0c9dc6dbad6e81e524249c879e9f10f71ce3749f5a63883024179820345776f726c6483024162820458207b32ac0c6ba8ce35ac82c255fc7906f7fc130dab2a090f80fe12f9c2cae83ba6830182045820ec8324b8a1f1ac16bd2e806edba78006479c9877fed4eb464a25485465af601d830241648203476d6f726e696e67"

private def at_ (t : HashTree) (path : List String) : Lookup := t.lookup (path.map String.toUTF8)
#guard at_ example₂ ["a", "a"] == .unknown
#guard at_ example₂ ["a", "y"] == .found "world".toUTF8
#guard at_ example₂ ["aa"] == .absent
#guard at_ example₂ ["ax"] == .absent
#guard at_ example₂ ["b"] == .unknown
#guard at_ example₂ ["bb"] == .unknown
#guard at_ example₂ ["d"] == .found "morning".toUTF8
#guard at_ example₂ ["e"] == .absent
#guard at_ example₁ ["a"] == .error

/-! ## Encoding -/

-- Numbers in CBOR have up to 23 in the first byte, and then one, two or four more bytes.
#guard sha256 ([0, 23, 24, 255, 256, 65_535, 65_536].foldl (init := .empty) fun bytes n =>
    let some_ : ByteArray := ⟨.replicate n 5⟩
    (HashTree.labeled some_ (.leaf some_)).pushCbor bytes) == hex! "033c805b1efa4b8e32c4beb1ab7835e42cd2cd19b938a87e9fb58eff810758fd"
#guard (HashTree.fork .empty (.leaf .empty)).toCbor == hex! "d9d9f7830181008203" ++ hex! "40"

/-! ## Labels and values -/

#guard toLabel (0x0102030405060708 : UInt64) == hex! "0102030405060708"
#guard toLabel (0x01020304 : UInt32) == hex! "01020304"
#guard toHashTree () == .leaf .empty
#guard toHashTree (some 1) == .leaf (hex! "01")
#guard toHashTree (none : Option Nat) == .empty

end Tests.Certified
