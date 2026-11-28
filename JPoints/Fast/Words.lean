/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

/-!
# Words of 64 bits

The bit arrays of the fast search are words of 64 bits: the tables of the sieve are `ByteArray`s
of little-endian words, read eight bytes at a time with indices of type `USize`, and the set bits
of a word are found by counting its trailing zeros.

## Main definitions

* `JPoints.Fast.rd8`: a byte of a `ByteArray` at an index of type `USize`.
* `JPoints.Fast.rd64`: the little-endian word of eight bytes of a `ByteArray`.
* `JPoints.Fast.wr64`: a `ByteArray` with eight of its bytes replaced by the bytes of a word, the
  reference of `JPoints.Fast.wr64u`.
* `JPoints.Fast.wr64u`: the same by `ByteArray.uset`, with the index in `USize`, with which the
  set-up of the tables writes its words.
* `JPoints.Fast.zeroBytes`: a `ByteArray` of zeros.
* `JPoints.Fast.ctz`: the number of trailing zeros of a word, by a population count.
* `JPoints.Fast.natGcd`: the gcd of two natural numbers by Euclid's algorithm.

## Implementation notes

`ByteArray` is the only array of unboxed integers in core. `JPoints.Fast.rd64` reads its eight
bytes by `ByteArray.uget`, whose bounds are proved, so that no check is left at run time, and
the compiler combines the eight reads into one load of 64 bits. `JPoints.Fast.rd8` reads a byte by
`ByteArray.uget` after one comparison of indices of type `USize`, and by `ByteArray.get!` beyond
`ByteArray.usize`, so that it is `ByteArray.get!` at every index. The proofs need that an index
plus a small offset does not wrap around in `USize`; they take it from `ByteArray.usize`, which is
the size modulo `USize.size` (`JPoints.Fast.toNat_add_lt_size`, `JPoints.Fast.toNat_add_add_le`).
`JPoints.Fast.ctz` counts the ones of `(x &&& -x) - 1`, which the C compiler turns into one
instruction. The runtime's `Nat.gcd` goes through GMP even for small numbers, so the search uses
Euclid's algorithm in Lean (`JPoints.Fast.natGcd`, as `ratpoints-lean` does).
-/

@[expose] public section

universe u

/-! ### Indices of type `USize` -/

namespace USize

theorem toNat_ofNat_of_lt_two_pow_32 {n : Nat} (h : n < 2 ^ 32) :
    (OfNat.ofNat n : USize).toNat = n :=
  toNat_ofNat_of_lt (Nat.lt_of_lt_of_le h le_size)

theorem toNat_add_one_of_lt {k K : USize} (h : k < K) : (k + 1).toNat = k.toNat + 1 := by
  have h1 := lt_iff_toNat_lt.1 h
  have h2 := toNat_lt_two_pow_numBits K
  rw [USize.toNat_add, toNat_ofNat_of_lt_two_pow_32 (by lia), Nat.mod_eq_of_lt (by lia)]

theorem toNat_sub_toNat_add_one_lt {k K : USize} (h : k < K) :
    K.toNat - (k + 1).toNat < K.toNat - k.toNat := by
  rw [toNat_add_one_of_lt h]
  lia [lt_iff_toNat_lt.1 h]

theorem toNat_sub_one_lt {n : USize} (h : ¬n ≤ 1) : (n - 1).toNat < n.toNat := by
  have h0 := toNat_one
  have h1 : ¬n.toNat ≤ 1 := fun h' ↦ h (le_iff_toNat_le.2 (by lia))
  rw [USize.toNat_sub_of_le _ _ (le_iff_toNat_le.2 (by lia)), h0]
  lia

end USize

namespace ByteArray

theorem toNat_usize_le_size (a : ByteArray) : a.usize.toNat ≤ a.size := by
  rw [usize, Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_le _ _

theorem toNat_lt_size_of_lt_usize {a : ByteArray} {i : USize} (h : i < a.usize) :
    i.toNat < a.size :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.1 h) a.toNat_usize_le_size

theorem size_uset {a : ByteArray} {i : USize} {v : UInt8} (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size := by
  simp only [uset, size, Array.size_uset]

end ByteArray

namespace Array

theorem toNat_lt_size_of_lt_usize {α : Type u} {xs : Array α} {k : USize} (h : k < xs.usize) :
    k.toNat < xs.size := by
  have h1 := USize.lt_iff_toNat_lt.1 h
  rw [usize, Nat.toUSize_eq, USize.toNat_ofNat'] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.mod_le _ _)

theorem usize_uset {α : Type u} {xs : Array α} {i : USize} {v : α} (h : i.toNat < xs.size) :
    (xs.uset i v h).usize = xs.usize := by
  simp only [usize, size_uset]

end Array

namespace JPoints.Fast

/-- An offset `n < 8` from an index `o` with `o + 8` within the size is an index of `a`: the sum
does not wrap around in `USize`. -/
theorem toNat_add_lt_size {a : ByteArray} {o : USize} {n : Nat} (hn : n < 8)
    (h : o.toNat + 8 ≤ a.usize.toNat) : (o + OfNat.ofNat n).toNat < a.size := by
  have h1 := a.toNat_usize_le_size
  have h2 := USize.toNat_lt_two_pow_numBits a.usize
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt_two_pow_32 (by lia), Nat.mod_eq_of_lt (by lia)]
  lia

/-- The test `64 ≤ a.usize ∧ o < a.usize - 64` of the search lets it read the words at the
offsets `n ≤ 56` from `o`. -/
theorem toNat_add_add_le {a : ByteArray} {o : USize} {n : Nat} (hn : n ≤ 56)
    (h : 64 ≤ a.usize ∧ o < a.usize - 64) : (o + OfNat.ofNat n).toNat + 8 ≤ a.usize.toNat := by
  obtain ⟨h1, h2⟩ := h
  have h3 := USize.le_iff_toNat_le.1 h1
  rw [USize.lt_iff_toNat_lt, USize.toNat_sub_of_le _ _ h1] at h2
  have h4 := USize.toNat_lt_two_pow_numBits a.usize
  rw [USize.toNat_ofNat_of_lt_two_pow_32 (by lia)] at h2 h3
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt_two_pow_32 (by lia), Nat.mod_eq_of_lt (by lia)]
  lia

theorem toNat_add_le_of_lt {a : ByteArray} {o : USize} (h : 64 ≤ a.usize ∧ o < a.usize - 64) :
    o.toNat + 8 ≤ a.usize.toNat := by
  simpa using toNat_add_add_le (n := 0) (Nat.zero_le _) h

/-- The test `8 ≤ a.usize ∧ o ≤ a.usize - 8` lets a word be written or read at the index `o`. -/
theorem toNat_add_le_of_le_sub {a : ByteArray} {o : USize} (h : 8 ≤ a.usize ∧ o ≤ a.usize - 8) :
    o.toNat + 8 ≤ a.usize.toNat := by
  obtain ⟨h1, h2⟩ := h
  have h3 := USize.le_iff_toNat_le.1 h1
  rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ h1] at h2
  rw [USize.toNat_ofNat_of_lt_two_pow_32 (by lia)] at h2 h3
  lia

/-! ### Reading and writing words -/

/-- The little-endian word of the eight bytes of `a` from the index `o`, read by `ByteArray.uget`;
the C compiler makes one load of the eight reads. -/
@[inline] def rd64 (a : ByteArray) (o : USize) (h : o.toNat + 8 ≤ a.usize.toNat) : UInt64 :=
  (a.uget o (Nat.lt_of_lt_of_le (by lia) (Nat.le_trans h a.toNat_usize_le_size))).toUInt64 |||
    ((a.uget (o + 1) (toNat_add_lt_size (by decide) h)).toUInt64 <<< 8) |||
    ((a.uget (o + 2) (toNat_add_lt_size (by decide) h)).toUInt64 <<< 16) |||
    ((a.uget (o + 3) (toNat_add_lt_size (by decide) h)).toUInt64 <<< 24) |||
    ((a.uget (o + 4) (toNat_add_lt_size (by decide) h)).toUInt64 <<< 32) |||
    ((a.uget (o + 5) (toNat_add_lt_size (by decide) h)).toUInt64 <<< 40) |||
    ((a.uget (o + 6) (toNat_add_lt_size (by decide) h)).toUInt64 <<< 48) |||
    ((a.uget (o + 7) (toNat_add_lt_size (by decide) h)).toUInt64 <<< 56)

/-- The byte `i` of `a`, `0` beyond its end (`ByteArray.get!` at `i.toNat`), read by
`ByteArray.uget` when `i` is below `a.usize`, so that no index of type `Nat` is formed. -/
@[inline] def rd8 (a : ByteArray) (i : USize) : UInt8 :=
  if h : i < a.usize then a.uget i (ByteArray.toNat_lt_size_of_lt_usize h) else a.get! i.toNat

/-- `a` with the eight bytes from the index `i` replaced by the little-endian bytes of `v`, by
`ByteArray.set!` (no change beyond the end): `JPoints.Fast.wr64u`, with which the set-up of the
tables writes its words, with the index in `Nat` (`JPoints.Fast.wr64u_eq_wr64`). -/
def wr64 (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  let a := a.set! i v.toUInt8
  let a := a.set! (i + 1) (v >>> 8).toUInt8
  let a := a.set! (i + 2) (v >>> 16).toUInt8
  let a := a.set! (i + 3) (v >>> 24).toUInt8
  let a := a.set! (i + 4) (v >>> 32).toUInt8
  let a := a.set! (i + 5) (v >>> 40).toUInt8
  let a := a.set! (i + 6) (v >>> 48).toUInt8
  a.set! (i + 7) (v >>> 56).toUInt8

/-- `a` with the eight bytes from the index `i` replaced by the little-endian bytes of `v`, by
`ByteArray.uset` (`JPoints.Fast.wr64` with the index in `USize`, for `i + 8` within the size). -/
@[inline] def wr64u (a : ByteArray) (i : USize) (v : UInt64) (h : i.toNat + 8 ≤ a.usize.toNat) :
    ByteArray :=
  let a₁ := a.uset i v.toUInt8
    (Nat.lt_of_lt_of_le (by lia) (Nat.le_trans h a.toNat_usize_le_size))
  let a₂ := a₁.uset (i + 1) (v >>> 8).toUInt8
    (by simp only [a₁, ByteArray.size_uset]; exact toNat_add_lt_size (by decide) h)
  let a₃ := a₂.uset (i + 2) (v >>> 16).toUInt8
    (by simp only [a₂, a₁, ByteArray.size_uset]; exact toNat_add_lt_size (by decide) h)
  let a₄ := a₃.uset (i + 3) (v >>> 24).toUInt8
    (by simp only [a₃, a₂, a₁, ByteArray.size_uset]; exact toNat_add_lt_size (by decide) h)
  let a₅ := a₄.uset (i + 4) (v >>> 32).toUInt8
    (by simp only [a₄, a₃, a₂, a₁, ByteArray.size_uset]; exact toNat_add_lt_size (by decide) h)
  let a₆ := a₅.uset (i + 5) (v >>> 40).toUInt8
    (by simp only [a₅, a₄, a₃, a₂, a₁, ByteArray.size_uset]; exact toNat_add_lt_size (by decide) h)
  let a₇ := a₆.uset (i + 6) (v >>> 48).toUInt8
    (by
      simp only [a₆, a₅, a₄, a₃, a₂, a₁, ByteArray.size_uset]
      exact toNat_add_lt_size (by decide) h)
  a₇.uset (i + 7) (v >>> 56).toUInt8
    (by
      simp only [a₇, a₆, a₅, a₄, a₃, a₂, a₁, ByteArray.size_uset]
      exact toNat_add_lt_size (by decide) h)

/-- `z` doubled (by `ByteArray.append`, which copies) until it has at least `n` bytes, at most
`fuel` times, then cut to its first `n` bytes. -/
def zeroBytesLoop (n : Nat) (z : ByteArray) : Nat → ByteArray
  | 0 => z.extract 0 n
  | fuel + 1 => if n ≤ z.size then z.extract 0 n else zeroBytesLoop n (z ++ z) fuel

/-- A `ByteArray` of `n ≤ 2 ^ 64` zeros (`JPoints.Fast.zeroBytes_eq`), built by doubling, without
the array of boxed bytes that `ByteArray.mk (Array.replicate n 0)` allocates. -/
def zeroBytes (n : Nat) : ByteArray := zeroBytesLoop n (ByteArray.mk #[0]) 64

/-! ### Bits -/

/-- The word of 64 ones. -/
def ones : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The word whose bit `k` is set for the odd `k < 64`. -/
def oddMask : UInt64 := 0xAAAAAAAAAAAAAAAA

/-- The number of the set bits of `x`, by parallel sums of pairs, nibbles and bytes. -/
@[inline] def popcount (x : UInt64) : UInt64 :=
  let x : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x : UInt64 :=
    (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x : UInt64 := (x + (x >>> 4)) &&& (0x0F0F0F0F0F0F0F0F : UInt64)
  (x * (0x0101010101010101 : UInt64)) >>> 56

/-- The number of the trailing zeros of `x` (`64` for `x = 0`): the ones of `(x &&& -x) - 1`, the
bits below the lowest set bit of `x`. -/
@[inline] def ctz (x : UInt64) : UInt64 := popcount ((x &&& (0 - x)) - 1)

/-- `Nat.gcd a b` by Euclid's algorithm in Lean, which on small numbers is much faster than the
runtime's `Nat.gcd`, which goes through GMP. -/
def natGcd (a b : Nat) : Nat := if b = 0 then a else natGcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›)

/-! ### Examples -/

#guard (List.range 64).all fun k ↦ ctz ((1 : UInt64) <<< k.toUInt64) == k.toUInt64
#guard ctz 0 == 64 && ctz 0xA0 == 5 && popcount ones == 64
#guard natGcd 12 18 == 6 && natGcd 0 5 == 5 && natGcd 7 0 == 7
#guard (zeroBytes 1000).size == 1000 && (zeroBytes 1000).toList.all (· == 0)
#guard
  let a := wr64 (zeroBytes 16) 3 0x0123456789ABCDEF
  if h : (3 : USize).toNat + 8 ≤ a.usize.toNat then rd64 a 3 h == 0x0123456789ABCDEF else false

end JPoints.Fast

end
