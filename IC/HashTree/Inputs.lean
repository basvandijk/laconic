import IC.HashTree
import IC.Sha256.Blocks

/-!
What is hashed for each node of a tree, and that the nodes can be read from it.
-/

namespace IC.HashTree

def emptyInput : ByteArray := "\x11ic-hashtree-empty".toUTF8
def forkInput (l r : Digest) : ByteArray := r.pushTo (l.pushTo "\x10ic-hashtree-fork".toUTF8)
def labeledInput (label : ByteArray) (d : Digest) : ByteArray := d.pushTo ("\x13ic-hashtree-labeled".toUTF8 ++ label)
def leafInput (contents : ByteArray) : ByteArray := "\x10ic-hashtree-leaf".toUTF8 ++ contents

theorem labeledDigest_eq (label : ByteArray) (d : Digest) : labeledDigest label d = .of (labeledInput label d) := by unfold labeledDigest; rfl
theorem leafDigest_eq (contents : ByteArray) : leafDigest contents = .of (leafInput contents) := by unfold leafDigest; rfl

/-! ## The hash of a fork -/

section
open Sha256

theorem data_forkInput (l r : Digest) : (forkInput l r).data.toList =
    ([0x10, 0x69, 0x63, 0x2d, 0x68, 0x61, 0x73, 0x68, 0x74, 0x72, 0x65, 0x65, 0x2d, 0x66, 0x6f, 0x72, 0x6b] : List UInt8) ++
    [(l.a >>> 24).toUInt8, (l.a >>> 16).toUInt8, (l.a >>> 8).toUInt8, l.a.toUInt8, (l.b >>> 24).toUInt8, (l.b >>> 16).toUInt8, (l.b >>> 8).toUInt8, l.b.toUInt8,
    (l.c >>> 24).toUInt8, (l.c >>> 16).toUInt8, (l.c >>> 8).toUInt8, l.c.toUInt8, (l.d >>> 24).toUInt8, (l.d >>> 16).toUInt8, (l.d >>> 8).toUInt8, l.d.toUInt8,
    (l.e >>> 24).toUInt8, (l.e >>> 16).toUInt8, (l.e >>> 8).toUInt8, l.e.toUInt8, (l.f >>> 24).toUInt8, (l.f >>> 16).toUInt8, (l.f >>> 8).toUInt8, l.f.toUInt8,
    (l.g >>> 24).toUInt8, (l.g >>> 16).toUInt8, (l.g >>> 8).toUInt8, l.g.toUInt8, (l.h >>> 24).toUInt8, (l.h >>> 16).toUInt8, (l.h >>> 8).toUInt8, l.h.toUInt8] ++
    [(r.a >>> 24).toUInt8, (r.a >>> 16).toUInt8, (r.a >>> 8).toUInt8, r.a.toUInt8, (r.b >>> 24).toUInt8, (r.b >>> 16).toUInt8, (r.b >>> 8).toUInt8, r.b.toUInt8,
    (r.c >>> 24).toUInt8, (r.c >>> 16).toUInt8, (r.c >>> 8).toUInt8, r.c.toUInt8, (r.d >>> 24).toUInt8, (r.d >>> 16).toUInt8, (r.d >>> 8).toUInt8, r.d.toUInt8,
    (r.e >>> 24).toUInt8, (r.e >>> 16).toUInt8, (r.e >>> 8).toUInt8, r.e.toUInt8, (r.f >>> 24).toUInt8, (r.f >>> 16).toUInt8, (r.f >>> 8).toUInt8, r.f.toUInt8,
    (r.g >>> 24).toUInt8, (r.g >>> 16).toUInt8, (r.g >>> 8).toUInt8, r.g.toUInt8, (r.h >>> 24).toUInt8, (r.h >>> 16).toUInt8, (r.h >>> 8).toUInt8, r.h.toUInt8] := by
  rw [forkInput, data_pushTo, data_pushTo]; rfl

theorem size_forkInput (l r : Digest) : (forkInput l r).size = 81 := by
  rw [← ByteArray.size_data, ← Array.length_toList, data_forkInput]; rfl

theorem padding_81 : padding 81 = [0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0x88] := by decide

/-- `forkDigest` is the hash of the 81 bytes. -/
theorem forkDigest_eq (l r : Digest) : forkDigest l r = .of (forkInput l r) := by
  have first : blocks (forkInput l r) 0 initial = compress initial (blockAt (forkInput l r).data.toList 0) := by
    rw [blocks_next (by rw [size_forkInput]; decide) (by decide), blocks_end (by rw [size_forkInput]; decide) (by decide)]
  have rest : (pad 81 ((forkInput l r).extract 64 81)).data.toList = (forkInput l r).data.toList.drop 64 ++ padding 81 := by
    rw [data_pad, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, data_forkInput]; rfl
  have size : (pad 81 ((forkInput l r).extract 64 81)).size = 64 := by
    rw [← ByteArray.size_data, ← Array.length_toList, rest, data_forkInput, padding_81]; rfl
  have second (s : Digest) : blocks (pad 81 ((forkInput l r).extract 64 81)) 0 s =
      compress s (blockAt ((forkInput l r).data.toList.drop 64 ++ padding 81) 0) := by
    rw [blocks_next (by rw [size]; decide) (by decide), blocks_end (by rw [size]; decide) (by decide), rest]
  rw [Digest.of, size_forkInput, ite_eq_right (by decide), first]
  show _ = blocks (pad 81 ((forkInput l r).extract 64 81)) 0 _
  rw [second, data_forkInput, padding_81]
  have words (x y : UInt32) := (word_of_bytes x y).symm
  have zero := words 0 0
  unfold forkDigest
  refine congr (congrArg compress (congrArg (compress initial) (Block.mk.injEq .. ▸ ?_))) (Block.mk.injEq .. ▸ ?_)
  · exact ⟨words 0x10 0x69632d00, words 0x68 0x61736800, words 0x74 0x72656500, words 0x2d 0x666f7200, (UInt32.or_comm ..).trans (words 0x6b l.a), words l.a l.b, words l.b l.c, words l.c l.d,
      words l.d l.e, words l.e l.f, words l.f l.g, words l.g l.h, words l.h r.a, words r.a r.b, words r.b r.c, words r.c r.d⟩
  · exact ⟨words r.d r.e, words r.e r.f, words r.f r.g, words r.g r.h, words r.h 0x80000000, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, words 0 0x28800⟩

/-- `emptyDigest` is the hash of its string. Lean's kernel computes the block. -/
theorem emptyDigest_eq : emptyDigest = .of emptyInput := by
  have size : (pad 18 emptyInput).size = 64 := by rw [← ByteArray.size_data, ← Array.length_toList, data_pad]; decide
  have block : compress initial (blockAt (emptyInput.data.toList ++ padding 18) 0) = emptyDigest := by decide +kernel
  rw [Digest.of, show emptyInput.size = 18 by decide, ite_eq_left (by decide), blocks_next (by rw [size]; decide) (by decide),
    blocks_end (by rw [size]; decide) (by decide), data_pad]
  exact block.symm

end

/-! ## Reading the nodes -/

theorem forkInput_inj {l r l' r' : Digest} : forkInput l r = forkInput l' r' ↔ l = l' ∧ r = r' := by
  simp [forkInput, Digest.pushTo_inj]

theorem labeledInput_inj {x x' : ByteArray} {d d' : Digest} : labeledInput x d = labeledInput x' d' ↔ x = x' ∧ d = d' := by
  rw [labeledInput, labeledInput, Digest.pushTo_inj, ByteArray.append_right_inj]

theorem leafInput_inj {v v' : ByteArray} : leafInput v = leafInput v' ↔ v = v' := by
  rw [leafInput, leafInput, ByteArray.append_right_inj]

/-- Bytes 0 and 13 say what kind of node a string is for. -/
def kind (input : ByteArray) : Option UInt8 × Option UInt8 := (input.data.toList[0]?, input.data.toList[13]?)

theorem kind_empty : kind emptyInput = (some 0x11, some 0x65) := by decide
theorem kind_fork {l r : Digest} : kind (forkInput l r) = (some 0x10, some 0x66) := by rw [kind, data_forkInput]; rfl
theorem kind_labeled {x : ByteArray} {d : Digest} : kind (labeledInput x d) = (some 0x13, some 0x6c) := by
  rw [kind, labeledInput, Sha256.data_pushTo, ByteArray.data_append, Array.toList_append]; rfl
theorem kind_leaf {v : ByteArray} : kind (leafInput v) = (some 0x10, some 0x6c) := by
  rw [kind, leafInput, ByteArray.data_append, Array.toList_append]; rfl

-- From here on only these theorems count, not the bytes.
attribute [irreducible] emptyInput forkInput labeledInput leafInput

end IC.HashTree
