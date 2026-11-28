/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Tables

import JPoints.Proof.Bits
import JPoints.Proof.Containers
import Mathlib.Tactic.IntervalCases

/-!
# The words of the fast search

The lemmas on the words of 64 bits and the byte arrays of `JPoints.Fast` that the proof of the sieve
of a row needs: the bytes that `JPoints.Fast.wr64` and `JPoints.Fast.wr64u` write, the bits that
`JPoints.Fast.rd64` reads and the bytes that `JPoints.Fast.rd8` reads; the zeros of
`JPoints.Fast.zeroBytes`; the lowest set bit of a word, which `JPoints.Fast.ctz` counts, and the
word with that bit cleared, for each bit and in the list of the set bits; the words of a pattern
repeated by `JPoints.Fast.patternWord`; the words of a class block that `JPoints.Fast.classWords`
writes; the bytes of a period that `JPoints.Fast.copyRepeated` copies; and the test of the reads of
`JPoints.Fast.blockLoop` from a bound on the index. The lemmas on words, byte arrays, arrays and
ranges that Lean core lacks are in `JPoints.Proof.Bits` and `JPoints.Proof.Containers`. The bytes of
a `ByteArray` are read by `getElem!`, as in the lemmas of core.

## Main statements

* `JPoints.Fast.getElem!_wr64`, `JPoints.Fast.getLsbD_rd64`: the bytes written and the bits read.
* `JPoints.Fast.zeroBytes_eq`: the byte array of zeros.
* `JPoints.Fast.toNat_ctz`, `JPoints.Fast.getLsbD_and_sub_one`: the lowest set bit of a word, and
  the word without it.
* `JPoints.Fast.getLsbD_patternWord`: the bits of a pattern rotated and repeated.
* `JPoints.Fast.getElem!_classWords`: the bytes of the words of a class block, the pattern word of
  the phase of each.
* `JPoints.Fast.getElem!_copyRepeated`: the bytes of a period repeated.

## Implementation notes

`JPoints.Fast.ctz` counts the ones of `(x &&& -x) - 1` by `JPoints.Fast.popcount`, whose values on
the words `2 ^ k - 1` are decided for the 64 values of `k`; the word `x &&& -x` is the lowest set
bit of `x` by the carries of the negation (`BitVec.getLsbD_neg`). The product of a pattern of `p`
bits with `JPoints.Fast.combWord p` is computed in natural numbers, where the shifted copies of the
pattern do not overlap (`JPoints.Fast.testBit_mul_toNat_fold_or`).
-/

@[expose] public section

namespace JPoints.Fast

/-- An offset `n ≤ 64` from an index `o` that passes the test of the reads of the search does not
wrap around. -/
theorem toNat_add_of_lt_sub {a : ByteArray} {o : USize} {n : Nat} (hn : n ≤ 64)
    (h : 64 ≤ a.usize ∧ o < a.usize - 64) : (o + OfNat.ofNat n).toNat = o.toNat + n := by
  obtain ⟨h1, h2⟩ := h
  have h3 := USize.le_iff_toNat_le.1 h1
  rw [USize.lt_iff_toNat_lt, USize.toNat_sub_of_le _ _ h1] at h2
  rw [USize.toNat_ofNat_of_lt_two_pow_32 (by decide)] at h2 h3
  have h4 := USize.toNat_lt_two_pow_numBits a.usize
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt_two_pow_32 (by lia), Nat.mod_eq_of_lt (by lia)]

/-- An index `o` with `o + 64` below the size of a table of fewer than `2 ^ 32` bytes passes the
test of the reads of `JPoints.Fast.blockLoop`. -/
theorem test_blockLoop {tab : ByteArray} (hsize : tab.size < 2 ^ 32) {o : USize}
    (h : o.toNat + 64 < tab.size) : 64 ≤ tab.usize ∧ o < tab.usize - 64 := by
  have hus := ByteArray.toNat_usize_of_lt hsize
  have h64 : (64 : USize) ≤ tab.usize :=
    USize.le_iff_toNat_le.2 (by rw [USize.toNat_ofNat_of_lt_two_pow_32 (by decide), hus]; lia)
  refine ⟨h64, USize.lt_iff_toNat_lt.2 ?_⟩
  rw [USize.toNat_sub_of_le _ _ h64, hus, USize.toNat_ofNat_of_lt_two_pow_32 (by decide)]
  lia

/-! ### Reading and writing words -/

private theorem size_wr64 (a : ByteArray) (i : Nat) (v : UInt64) : (wr64 a i v).size = a.size := by
  simp only [wr64, ByteArray.size_set!]

theorem getElem!_wr64 {a : ByteArray} {i : Nat} (v : UInt64) (h : i + 8 ≤ a.size) (k : Nat) :
    (wr64 a i v)[k]! =
      if i ≤ k ∧ k < i + 8 then (v >>> (8 * (k - i)).toUInt64).toUInt8 else a[k]! := by
  simp (disch := (try simp only [ByteArray.size_set!]); lia) only [wr64, ByteArray.getElem!_set!]
  split_ifs <;> first | rfl | lia | (subst_vars; simp)

/-- The bits of eight bytes shifted to their places in a word. -/
private theorem getLsbD_or_shiftLeft_bytes (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : UInt8) {i : Nat}
    (hi : i < 64) :
    (b₀.toUInt64 ||| b₁.toUInt64 <<< 8 ||| b₂.toUInt64 <<< 16 ||| b₃.toUInt64 <<< 24 |||
      b₄.toUInt64 <<< 32 ||| b₅.toUInt64 <<< 40 ||| b₆.toUInt64 <<< 48 |||
      b₇.toUInt64 <<< 56).toBitVec.getLsbD i =
      ([b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇][i / 8]!).toBitVec.getLsbD (i % 8) := by
  interval_cases i <;> simp

private theorem toNat_add_ofNat_of_add_le {a : ByteArray} {o : USize} {n : Nat} (hn : n < 8)
    (h : o.toNat + 8 ≤ a.usize.toNat) : (o + OfNat.ofNat n).toNat = o.toNat + n := by
  have h2 := USize.toNat_lt_two_pow_numBits a.usize
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt_two_pow_32 (by lia), Nat.mod_eq_of_lt (by lia)]

theorem getLsbD_rd64 (a : ByteArray) (o : USize) (h : o.toNat + 8 ≤ a.usize.toNat) {i : Nat}
    (hi : i < 64) :
    (rd64 a o h).toBitVec.getLsbD i = (a[o.toNat + i / 8]!).toBitVec.getLsbD (i % 8) := by
  simp only [rd64, ByteArray.uget_eq_getElem!, toNat_add_ofNat_of_add_le (by decide : 1 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 2 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 3 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 4 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 5 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 6 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 7 < 8) h, getLsbD_or_shiftLeft_bytes _ _ _ _ _ _ _ _ hi]
  have : i / 8 < 8 := by lia
  interval_cases (i / 8) <;> rfl

theorem rd8_eq_getElem! (a : ByteArray) (i : USize) : rd8 a i = a[i.toNat]! := by
  rw [rd8]
  split
  · exact ByteArray.uget_eq_getElem! a i _
  · exact ByteArray.get!_eq_getElem! a i.toNat

/-! ### Byte arrays of zeros -/

private theorem zeroBytesLoop_eq {n m : Nat} (fuel : Nat) (hn : n ≤ m * 2 ^ fuel) :
    zeroBytesLoop n ⟨Array.replicate m 0⟩ fuel = ⟨Array.replicate n 0⟩ := by
  induction fuel generalizing m with
  | zero =>
    rw [zeroBytesLoop]
    exact ByteArray.ext (by simp; lia)
  | succ fuel ih =>
    rw [zeroBytesLoop]
    split_ifs with h
    · exact ByteArray.ext (by simp only [ByteArray.size_mk, Array.size_replicate] at h; simp; lia)
    · rw [show (⟨Array.replicate m 0⟩ ++ ⟨Array.replicate m 0⟩ : ByteArray) =
        ⟨Array.replicate (m + m) 0⟩ from ByteArray.ext (by simp)]
      exact ih (by rw [Nat.pow_succ] at hn; lia)

theorem zeroBytes_eq {n : Nat} (hn : n ≤ 2 ^ 64) : zeroBytes n = ⟨Array.replicate n 0⟩ :=
  zeroBytesLoop_eq (m := 1) 64 (by lia)

theorem size_zeroBytes {n : Nat} (hn : n ≤ 2 ^ 64) : (zeroBytes n).size = n := by
  rw [zeroBytes_eq hn]
  exact Array.size_replicate

/-! ### The lowest set bit -/

private theorem and_zero_sub_eq {x : UInt64} {t : Nat} (ht : t < 64)
    (hx : x.toBitVec.getLsbD t = true) (hlt : ∀ i < t, x.toBitVec.getLsbD i = false) :
    x &&& ((0 : UInt64) - x) = 1 <<< t.toUInt64 := by
  refine UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_)
  rw [UInt64.toBitVec_and, UInt64.toBitVec_sub, UInt64.toBitVec_zero, BitVec.zero_sub,
    BitVec.getLsbD_and, BitVec.getLsbD_neg, Nat.toUInt64_eq, UInt64.getLsbD_one_shiftLeft ht]
  rcases Nat.lt_trichotomy i t with h | rfl | h
  · simp [hlt i h, Nat.ne_of_lt h]
  · simp only [hx, hi, decide_true, Bool.true_and, Bool.true_xor]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
    exact fun j hj ↦ by simp [hlt j hj]
  · simp only [Nat.ne_of_gt h, decide_false, Bool.and_eq_false_imp]
    intro h1
    simp only [h1, hi, decide_true, Bool.true_and, Bool.true_xor, Bool.not_eq_false',
      decide_eq_true_eq]
    exact ⟨t, h, hx⟩

private theorem popcount_one_shiftLeft_sub_one :
    ∀ k < 64, popcount (((1 : UInt64) <<< k.toUInt64) - 1) = k.toUInt64 := by
  decide

/-- `JPoints.Fast.ctz x` is the index of the lowest set bit of `x`. -/
theorem toNat_ctz {x : UInt64} {t : Nat} (ht : t < 64) (hx : x.toBitVec.getLsbD t = true)
    (hlt : ∀ i < t, x.toBitVec.getLsbD i = false) : (ctz x).toNat = t := by
  rw [ctz, and_zero_sub_eq ht hx hlt, popcount_one_shiftLeft_sub_one t ht, Nat.toUInt64_eq,
    UInt64.toNat_ofNat_of_lt' (by lia)]

/-- `x &&& (x - 1)` is `x` with its lowest set bit `t` cleared. -/
theorem getLsbD_and_sub_one {x : UInt64} {t : Nat} (hx : x.toBitVec.getLsbD t = true)
    (hlt : ∀ i < t, x.toBitVec.getLsbD i = false) (i : Nat) :
    (x &&& (x - 1)).toBitVec.getLsbD i = (x.toBitVec.getLsbD i && decide (i ≠ t)) := by
  have e : (x - 1).toBitVec = ~~~(-x.toBitVec) := by
    rw [UInt64.toBitVec_sub, UInt64.toBitVec_one, BitVec.neg_eq_not_add,
      ← BitVec.not_sub_one_eq_not_add_one, BitVec.not_not]
  rw [UInt64.toBitVec_and, e, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_neg]
  by_cases h : x.toBitVec.getLsbD i = true
  · have hi : i < 64 := by
      by_contra hc
      simp [BitVec.getLsbD_of_ge _ _ (by lia : 64 ≤ i)] at h
    simp only [h, hi, decide_true, Bool.true_and, Bool.true_xor, Bool.not_not]
    rcases Nat.lt_trichotomy i t with h' | rfl | h'
    · simp [hlt i h'] at h
    · simp only [ne_eq, not_true_eq_false, decide_false, decide_eq_false_iff_not, not_exists,
        not_and, Bool.not_eq_true]
      exact fun j hj ↦ hlt j hj
    · simp only [ne_eq, Nat.ne_of_gt h', not_false_eq_true, decide_true, decide_eq_true_eq]
      exact ⟨t, h', hx⟩
  · simp [Bool.eq_false_iff.mpr h]

/-- The first of the set bits of a word, in increasing order, is the count `JPoints.Fast.ctz` of
its trailing zeros, and the others are the set bits of `x &&& (x - 1)`, the word with that bit
cleared. -/
theorem filter_getLsbD_and_sub_one {x : UInt64} {t : ℕ} {rest : List ℕ}
    (h : (List.range 64).filter (x.toBitVec.getLsbD ·) = t :: rest) :
    (ctz x).toNat = t ∧ (List.range 64).filter ((x &&& (x - 1)).toBitVec.getLsbD ·) = rest := by
  have ht : t ∈ (List.range 64).filter (x.toBitVec.getLsbD ·) := h ▸ List.mem_cons_self
  obtain ⟨ht64, htx⟩ := List.mem_filter.1 ht
  have hs := h ▸ (List.pairwise_lt_range (n := 64)).filter (x.toBitVec.getLsbD ·)
  have hlt (i : ℕ) (hi : i < t) : x.toBitVec.getLsbD i = false := by
    by_contra hc
    have hm : i ∈ t :: rest :=
      h ▸ List.mem_filter.2 ⟨List.mem_range.2 (by lia [List.mem_range.1 ht64]), by simpa using hc⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · lia
    · exact absurd ((List.pairwise_cons.1 hs).1 i hm) (by lia)
  refine ⟨toNat_ctz (List.mem_range.1 ht64) htx hlt, ?_⟩
  rw [List.filter_congr fun i _ ↦ (getLsbD_and_sub_one htx hlt i).trans (Bool.and_comm ..),
    ← List.filter_filter, h, List.filter_cons_of_neg (by simp), List.filter_eq_self]
  exact fun i hi ↦ by simpa using Nat.ne_of_gt ((List.pairwise_cons.1 hs).1 i hi)

/-! ### Patterns -/

private theorem toNat_fold_or_succ {p : Nat} (n : Nat) (hn : n * p < 64) :
    (Nat.fold (n + 1) (fun i _ w ↦ w ||| (1 : UInt64) <<< (i * p).toUInt64) 0).toNat =
      (Nat.fold n (fun i _ w ↦ w ||| (1 : UInt64) <<< (i * p).toUInt64) 0).toNat |||
        2 ^ (n * p) := by
  rw [Nat.fold_succ, UInt64.toNat_or, UInt64.toNat_one_shiftLeft_toUInt64 hn]

/-- The bits of `2 ^ (n p) R + s` for `R < 2 ^ p` and `s < 2 ^ (n p)` whose bits repeat those of
`R` with the period `p` below `n p`: they repeat them below `(n + 1) p`. -/
private theorem testBit_two_pow_mul_add_of_testBit {p n R s : Nat} (hR : R < 2 ^ p)
    (hs : s < 2 ^ (n * p)) (hbits : ∀ j, s.testBit j = (decide (j < n * p) && R.testBit (j % p)))
    (j : Nat) :
    (2 ^ (n * p) * R + s).testBit j = (decide (j < (n + 1) * p) && R.testBit (j % p)) := by
  rw [Nat.testBit_two_pow_mul_add R hs j, hbits j]
  by_cases hj : j < n * p
  · simp [hj, show j < (n + 1) * p by lia]
  · simp only [hj, ↓reduceIte]
    by_cases hj' : j < (n + 1) * p
    · have : j % p = j - n * p := by
        nth_rw 1 [show j = j - n * p + n * p by lia]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by lia)]
      simp [hj', this]
    · simp only [hj', decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hR (Nat.pow_le_pow_right two_pos (by lia)))

/-- A number `R < 2 ^ p` times the word with the bits `0, p, …, (n - 1) p` set: its bits repeat
those of `R` with the period `p` below `n p`, and it is below `2 ^ (n p)`. -/
theorem testBit_mul_toNat_fold_or {p : Nat} (hp : 0 < p) (n : Nat) (hn : (n - 1) * p < 64) :
    ∀ R < 2 ^ p,
      R * (Nat.fold n (fun i _ w ↦ w ||| (1 : UInt64) <<< (i * p).toUInt64) 0).toNat <
          2 ^ (n * p) ∧
        ∀ j, (R * (Nat.fold n (fun i _ w ↦ w ||| (1 : UInt64) <<< (i * p).toUInt64)
          0).toNat).testBit j = (decide (j < n * p) && R.testBit (j % p)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro R hR
    have hnp : n * p < 64 := by lia
    have ih' := ih (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right p (Nat.sub_le n 1)) hnp)
    have h0 := (ih' 1 (Nat.one_lt_two_pow hp.ne')).1
    rw [Nat.one_mul] at h0
    rw [toNat_fold_or_succ n hnp, Nat.or_two_pow_eq_add_of_lt h0, Nat.mul_add, Nat.add_comm,
      Nat.mul_comm R (2 ^ _)]
    obtain ⟨h1, h2⟩ := ih' R hR
    refine ⟨?_, fun j ↦ ?_⟩
    · have : 2 ^ (n * p) * (R + 1) ≤ 2 ^ (n * p) * 2 ^ p := Nat.mul_le_mul_left _ hR
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
      lia
    · exact testBit_two_pow_mul_add_of_testBit hR h1 h2 j

/-- A word of `p` bits times `JPoints.Fast.combWord p` repeats its bits with the period `p`,
without carries. -/
private theorem getLsbD_mul_combWord {p : Nat} (hp : 0 < p) {r : UInt64} (hr : r.toNat < 2 ^ p)
    {kk : Nat} (hkk : kk < 64) :
    (r * combWord p).toBitVec.getLsbD kk = r.toBitVec.getLsbD (kk % p) := by
  have h := (testBit_mul_toNat_fold_or hp (63 / p + 1) (by
    rw [Nat.add_sub_cancel]; exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self 63 p) (by lia))
    r.toNat hr).2 kk
  rw [UInt64.getLsbD_toBitVec, UInt64.toNat_mul, Nat.testBit_mod_two_pow, combWord, h,
    UInt64.getLsbD_toBitVec]
  have : kk < (63 / p + 1) * p := Nat.lt_of_le_of_lt (by lia) (Nat.lt_div_add_one_mul 63 hp)
  simp [hkk, this]

private theorem toNat_rotate_lt (pat : UInt64) {p : Nat} (t : Nat) (hp : p < 64) :
    ((pat >>> t.toUInt64 ||| pat <<< (p - t).toUInt64) &&&
      ((1 : UInt64) <<< p.toUInt64 - 1)).toNat < 2 ^ p := by
  rw [UInt64.toNat_and, Nat.toUInt64_eq, UInt64.toNat_one_shiftLeft_sub_one hp]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos p) Nat.one_pos)

/-- The rotation of a pattern of `p` bits by `t` within its bits. -/
private theorem getLsbD_rotate {pat : UInt64} {p t : Nat} (hpat : pat.toNat < 2 ^ p) (hp : p < 64)
    (ht : t < p) {i : Nat} (hi : i < p) :
    ((pat >>> t.toUInt64 ||| pat <<< (p - t).toUInt64) &&&
      ((1 : UInt64) <<< p.toUInt64 - 1)).toBitVec.getLsbD i =
        pat.toBitVec.getLsbD ((t + i) % p) := by
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.getLsbD_toBitVec ((1 : UInt64) <<< _ - 1),
    Nat.toUInt64_eq, UInt64.toNat_one_shiftLeft_sub_one hp, Nat.testBit_two_pow_sub_one,
    UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.getLsbD_shiftRight_ofNat _ (by lia),
    UInt64.getLsbD_shiftLeft_ofNat _ (by lia)]
  simp only [hi, decide_true, Bool.and_true]
  by_cases h : t + i < p
  · simp [Nat.mod_eq_of_lt h, show ¬p - t ≤ i by lia]
  · rw [UInt64.getLsbD_toBitVec pat (t + i),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hpat (Nat.pow_le_pow_right two_pos (by lia))),
      show (t + i) % p = i - (p - t) by
        nth_rw 1 [show t + i = i - (p - t) + p by lia]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]]
    simp [show i < 64 by lia, show p - t ≤ i by lia]

/-- The bit `kk` of the word `JPoints.Fast.patternWord pat (combWord p) p t` of a pattern of
`p < 64` bits is the bit `(t + kk) mod p` of the pattern. -/
theorem getLsbD_patternWord {pat : UInt64} {p t : Nat} (hpat : pat.toNat < 2 ^ p) (hp0 : 0 < p)
    (hp : p < 64) (ht : t < p) {kk : Nat} (hkk : kk < 64) :
    (patternWord pat (combWord p) p t).toBitVec.getLsbD kk =
      pat.toBitVec.getLsbD ((t + kk) % p) := by
  rw [patternWord]
  by_cases ht0 : t = 0
  · simp only [ht0, ↓reduceIte, getLsbD_mul_combWord hp0 hpat hkk, Nat.zero_add]
  · simp only [ht0, ↓reduceIte, getLsbD_mul_combWord hp0 (toNat_rotate_lt pat t hp) hkk,
      getLsbD_rotate hpat hp ht (Nat.mod_lt kk hp0), Nat.add_mod_mod]

/-! ### The words of the class blocks -/

theorem wr64u_eq_wr64 (a : ByteArray) (i : USize) (v : UInt64) (h : i.toNat + 8 ≤ a.usize.toNat) :
    wr64u a i v h = wr64 a i.toNat v := by
  simp only [wr64u, wr64, ByteArray.uset_eq_set!, toNat_add_ofNat_of_add_le (by decide : 1 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 2 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 3 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 4 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 5 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 6 < 8) h,
    toNat_add_ofNat_of_add_le (by decide : 7 < 8) h]

private theorem size_wr64u (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.usize.toNat) :
    (wr64u a i v h).size = a.size := by
  rw [wr64u_eq_wr64, size_wr64]

private theorem getElem!_wr64u (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.usize.toNat) (x : ℕ) :
    (wr64u a i v h)[x]! =
      if i.toNat ≤ x ∧ x < i.toNat + 8 then (v >>> (8 * (x - i.toNat)).toUInt64).toUInt8
      else a[x]! := by
  rw [wr64u_eq_wr64, getElem!_wr64 _ (h.trans a.toNat_usize_le_size)]

theorem size_classWords (pat comb : UInt64) (p s : ℕ) (o n j : USize) (t : ℕ) (tab : ByteArray) :
    (classWords pat comb p s o n j t tab).size = tab.size := by
  fun_induction classWords pat comb p s o n j t tab with
  | case1 j t tab hj x tab' ih =>
    simp only [dite_eq_ite] at ih
    rw [ih]
    simp only [tab']
    split <;> simp only [size_wr64u]
  | case2 => rfl

-- The word `j` of a class block at the byte `o + 8 j` of a table of fewer than `2 ^ 32` bytes
-- that holds it does not wrap around and passes the test of `JPoints.Fast.classWords`.
private theorem test_classWords {tab : ByteArray} (hsize : tab.size < 2 ^ 32) {o j : USize}
    (h : o.toNat + 8 * j.toNat + 8 ≤ tab.size) :
    (o + 8 * j).toNat = o.toNat + 8 * j.toNat ∧ 8 ≤ tab.usize ∧ o + 8 * j ≤ tab.usize - 8 := by
  have hus := ByteArray.toNat_usize_of_lt hsize
  have h8 : (8 * j).toNat = 8 * j.toNat := USize.toNat_ofNat_mul_of_lt (by lia)
  have hy : (o + 8 * j).toNat = o.toNat + 8 * j.toNat := by
    rw [USize.toNat_add_of_lt (by rw [h8]; lia), h8]
  have h88 : (8 : USize) ≤ tab.usize :=
    USize.le_iff_toNat_le.2 (by rw [USize.toNat_ofNat_of_lt_two_pow_32 (by decide), hus]; lia)
  refine ⟨hy, h88, USize.le_iff_toNat_le.2 ?_⟩
  rw [USize.toNat_sub_of_le _ _ h88, hus, hy, USize.toNat_ofNat_of_lt_two_pow_32 (by decide)]
  lia

/-- The bytes of the table written by `JPoints.Fast.classWords` from the word `j` on: at the bytes
`o + 8 i` to `o + 8 i + 7`, `j ≤ i < n`, those of the word of the phase `64 i mod p`. -/
theorem getElem!_classWords (pat comb : UInt64) {p : ℕ} {o n j : USize} {t : ℕ}
    (ht : t = 64 * j.toNat % p) {tab : ByteArray} (hn : o.toNat + 8 * n.toNat ≤ tab.size)
    (hsize : tab.size < 2 ^ 32) (x : ℕ) :
    (classWords pat comb p (64 % p) o n j t tab)[x]! =
      if o.toNat + 8 * j.toNat ≤ x ∧ x < o.toNat + 8 * n.toNat then
        (patternWord pat comb p (64 * ((x - o.toNat) / 8) % p) >>>
          (8 * ((x - o.toNat) % 8)).toUInt64).toUInt8
      else tab[x]! := by
  fun_induction classWords pat comb p (64 % p) o n j t tab with
  | case1 j t tab hj y tab' ih =>
    have hj' := USize.lt_iff_toNat_lt.1 hj
    obtain ⟨hy, htest⟩ := test_classWords hsize (o := o) (j := j) (by lia)
    have htab' : tab' = wr64u tab y (patternWord pat comb p t) (toNat_add_le_of_le_sub htest) :=
      dite_eq_left htest
    have ht' : (if t + 64 % p < p then t + 64 % p else t + 64 % p - p) =
        64 * (j + 1).toNat % p := by
      rw [ht, USize.toNat_add_one_of_lt hj, Nat.mul_succ, Nat.add_mod_eq_ite]
      split_ifs <;> lia
    simp only [dite_eq_ite, ht', htab', size_wr64u, true_implies] at ih ⊢
    rw [ih hn hsize, getElem!_wr64u, hy, USize.toNat_add_one_of_lt hj, ht]
    split_ifs <;> first | rfl | lia |
      rw [show (x - o.toNat) / 8 = j.toNat by lia,
        show (x - o.toNat) % 8 = x - (o.toNat + 8 * j.toNat) by lia]
  | case2 j t tab hj =>
    have := Nat.not_lt.1 fun h ↦ hj (USize.lt_iff_toNat_lt.2 h)
    exact (ite_eq_right (by lia)).symm

/-! ### Copies of a period -/

theorem size_copyRepeated {src : ByteArray} {ℓ o n : ℕ} {tab : ByteArray}
    (h : o + n ≤ tab.size) : (copyRepeated src ℓ o n tab).size = tab.size := by
  fun_induction copyRepeated src ℓ o n tab with
  | case1 o n tab hℓ ih =>
    rw [ih (by rw [ByteArray.size_copySlice (by lia)]; lia), ByteArray.size_copySlice (by lia)]
  | case2 o n tab _ => exact ByteArray.size_copySlice h

/-- The size after the copies of `JPoints.Fast.copyRepeated` from an offset `o` within `tab` or at
its end, of a period `ℓ` that `src` has: `tab` grows to the end of the copies when they reach
beyond. -/
theorem size_copyRepeated_of_le_size {src : ByteArray} {ℓ : ℕ} (hℓ : 0 < ℓ) (hs : ℓ ≤ src.size)
    {o n : ℕ} {tab : ByteArray} (h : o ≤ tab.size) :
    (copyRepeated src ℓ o n tab).size = max tab.size (o + n) := by
  fun_induction copyRepeated src ℓ o n tab with
  | case1 o n tab hℓn ih =>
    rw [ih (by rw [ByteArray.size_copySlice_of_le_size h (by lia)]; lia),
      ByteArray.size_copySlice_of_le_size h (by lia)]
    lia
  | case2 o n tab hℓn => rw [ByteArray.size_copySlice_of_le_size h (by lia)]

theorem getElem!_copyRepeated {src : ByteArray} {ℓ : ℕ} (hℓ : 0 < ℓ) (hs : ℓ ≤ src.size) {o n : ℕ}
    {tab : ByteArray} (h : o ≤ tab.size) (x : ℕ) :
    (copyRepeated src ℓ o n tab)[x]! =
      if o ≤ x ∧ x < o + n then src[(x - o) % ℓ]! else tab[x]! := by
  fun_induction copyRepeated src ℓ o n tab with
  | case1 o n tab hℓn ih =>
    rw [ih (by rw [ByteArray.size_copySlice_of_le_size h (by lia)]; lia),
      ByteArray.getElem!_copySlice h]
    split_ifs <;> first | rfl | lia | rw [Nat.sub_add_eq, ← Nat.mod_eq_sub_mod (by lia)] |
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by lia)]
  | case2 o n tab hℓn =>
    rw [ByteArray.getElem!_copySlice h]
    split_ifs <;> first | rfl | lia | rw [Nat.zero_add, Nat.mod_eq_of_lt (by lia)]

end JPoints.Fast

end
