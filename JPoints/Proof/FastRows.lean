/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Proof.FastOffsets
public import JPoints.Spec.Basic

import JPoints.Proof.Bits
import JPoints.Proof.Constants
import JPoints.Proof.Containers
import JPoints.Proof.FastBits
import JPoints.Proof.FastRegion
import JPoints.Proof.FastTables
import JPoints.Proof.Order
import Mathlib.Tactic.IntervalCases

/-!
# The rows of the fast search

The sieve of a row `(a, b)` of the fast search (`JPoints.Fast.row`) lists, in increasing `c`, the
points over the triples `(a, b, c)` with `c ∈ [-H, H]` whose bits it keeps and that pass the tests
of `JPoints.Fast.survivor` (`JPoints.Fast.survivorTest`), all of them or, with `first` set, as
long as its array is empty (`JPoints.Fast.pushFlatMap`), and it keeps every bit that the condition
at 2, the parity of a coprime triple, the classes of the word primes and the real region admit
(`JPoints.Fast.RowAdmits`), when the first entries of its array of offsets are the class offsets
of the row (`JPoints.Fast.RowOffsets`), which it keeps.

## Main definitions

* `JPoints.Fast.rowFill`: the fill word of a row.
* `JPoints.Fast.survivorTest`: the tests of `JPoints.Fast.survivor` on a triple.
* `JPoints.Fast.RegionAdmits`, `JPoints.Fast.RowAdmits`: the conditions of the real region and
  of the sieve of a row on a triple.

## Main statements

* `JPoints.Fast.row_toList`: the points of a row of the search.
* `JPoints.Fast.rowOffsets_row`: the row keeps its class offsets.

## Implementation notes

For a row that the condition at 2 does not skip, the bit function of `JPoints.Fast.row_toList` is
the bit of the fill word of the row (`JPoints.Fast.rowFill`), the block of `c` in no range of the
region, and the classes of the word primes (`JPoints.Fast.bits_of_rowAdmits`,
`JPoints.Fast.toList_row_eq_filter_intRange`); for a row that it skips, no bit is set. Every
`c ∈ [-H, H]` of a block in the range that `JPoints.Fast.writeBlocks` writes for a cut `[lo, hi]`
lies in the cut (`JPoints.Fast.mem_cut_of_writeBlocks`), for cuts of at most `2 ^ 62` in absolute
value, which those of the region of the context are
(`JPoints.Fast.abs_toInt_cut_le_of_mem_region`).
-/

@[expose] public section

namespace JPoints.Fast

open BruteForce

/-! ### The bits of a row -/

private theorem ones_eq : ones = ~~~0 := by decide

private theorem getLsbD_ones {kk : ℕ} (hkk : kk < 64) : ones.toBitVec.getLsbD kk = true := by
  rw [ones_eq, UInt64.getLsbD_allOnes]
  exact decide_eq_true hkk

private theorem getLsbD_oddMask {kk : ℕ} (hkk : kk < 64) :
    oddMask.toBitVec.getLsbD kk = (kk % 2 == 1) :=
  (by decide : ∀ kk < 64, oddMask.toBitVec.getLsbD kk = (kk % 2 == 1)) kk hkk

/-- The bits of the edge masks of a row: the positions of `[-H, H]`. -/
private theorem getLsbD_edgeMask (H pos : ℕ) {kk : ℕ} (hkk : kk < 64) :
    (edgeMask (H / 64 + (H + 63) / 64 + 1) (ones <<< (64 * ((H + 63) / 64) - H).toUInt64)
      (ones >>> (63 - H % 64).toUInt64) pos).toBitVec.getLsbD kk =
      decide (64 * ((H + 63) / 64) ≤ 64 * pos + kk + H ∧
        64 * pos + kk ≤ 64 * ((H + 63) / 64) + H) := by
  have h1 : (64 * ((H + 63) / 64) - H).toUInt64.toNat % 64 = 64 * ((H + 63) / 64) - H :=
    Nat.toNat_toUInt64_mod_sixty_four (by lia)
  have h2 : (63 - H % 64).toUInt64.toNat % 64 = 63 - H % 64 :=
    Nat.toNat_toUInt64_mod_sixty_four (by lia)
  rw [edgeMask]
  split_ifs with hp h0 hl hl <;>
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, ones_eq, UInt64.getLsbD_allOnes_shiftLeft,
      UInt64.getLsbD_allOnes_shiftRight, UInt64.getLsbD_allOnes, h1, h2, hkk,
      UInt64.toBitVec_zero, BitVec.getLsbD_zero, decide_true, Bool.true_and, Bool.and_true] <;>
    rw [Bool.eq_iff_iff] <;>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
      true_iff, false_iff] <;>
    lia

private theorem mod_two_beq_zero_and_add_mod_two_beq_zero {H : ℕ} (hH : H ≤ 2 ^ 26) {a : ℕ}
    (ha : a ≤ H) {b : ℤ} (hb : |b| ≤ H) :
    (a.toUSize % 2 == 0 && ((b + H).toNat.toUSize + H.toUSize) % 2 == 0) =
      ((a : ℤ) % 2 == 0 && b % 2 == 0) := by
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt_two_pow_32 (by decide)
  have h0 : (0 : USize).toNat = 0 := USize.toNat_ofNat_of_lt_two_pow_32 (by decide)
  have haU : a.toUSize.toNat = a := USize.toNat_ofNat_of_lt_32 (by lia)
  have hbU : (b + H).toNat.toUSize.toNat = (b + H).toNat := USize.toNat_ofNat_of_lt_32 (by lia)
  have hHU : H.toUSize.toNat = H := USize.toNat_ofNat_of_lt_32 (by lia)
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, ← USize.toNat_inj, USize.toNat_mod, h2, h0, haU,
    USize.toNat_add_of_lt (by rw [hbU, hHU]; lia :
      ((b + H).toNat.toUSize).toNat + H.toUSize.toNat < 2 ^ 32),
    hbU, hHU]
  lia

private theorem toUSize_bne_zero {H : ℕ} (hH : H ≤ 2 ^ 26) {a : ℕ} (ha : a ≤ H) :
    (a.toUSize != 0) = ((a : ℤ) != 0) := by
  have haU : a.toUSize.toNat = a := USize.toNat_ofNat_of_lt_32 (by lia)
  have h0 : (0 : USize).toNat = 0 := USize.toNat_ofNat_of_lt_two_pow_32 (by decide)
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, ← USize.toNat_inj, haU, h0]
  lia

/-- The fill word of the row `(a, b)` (`aU = a`, `bh = b + H`) in `JPoints.Fast.row`: the word of
the condition at 2 when the search uses it and `a ≠ 0`, all ones otherwise, cut to the odd
positions when `a` and `b` are even. -/
def rowFill (ctx : Ctx) (aU bh : USize) : UInt64 :=
  let i₂ := (aU % 64 * 64 + (bh + ctx.h64) % 64).toNat
  let fill := if ctx.use2 && aU != 0 then ctx.mask2[i₂]! else ones
  if aU % 2 == 0 && (bh + ctx.hU) % 2 == 0 then fill &&& oddMask else fill

private theorem getLsbD_rowFill (ctx : Ctx) (aU bh : USize) {kk : ℕ} (hkk : kk < 64) :
    (rowFill ctx aU bh).toBitVec.getLsbD kk =
      ((!(ctx.use2 && aU != 0) ||
          (ctx.mask2[(aU % 64 * 64 + (bh + ctx.h64) % 64).toNat]!).toBitVec.getLsbD kk) &&
        (!(aU % 2 == 0 && (bh + ctx.hU) % 2 == 0) || kk % 2 == 1)) := by
  rw [rowFill]
  cases ctx.use2 && aU != 0 <;> cases aU % 2 == 0 && (bh + ctx.hU) % 2 == 0 <;>
    simp [getLsbD_ones hkk, getLsbD_oddMask hkk]

/-! ### The ranges of the region -/

private theorem getElem!_writeRange_of_lt (co : Array UInt32) {k j : ℕ} (hj : j < k)
    (jl je : Int64) : (writeRange co k jl je)[j]! = co[j]! := by
  rw [writeRange]
  split <;> rw [Array.getElem!_set!_ne _ _ _ _ (by lia), Array.getElem!_set!_ne _ _ _ _ (by lia)]

private theorem getElem!_writeRange_self (co : Array UInt32) (k : ℕ) (jl je : Int64) :
    (writeRange co k jl je)[k]! = if k < co.size ∧ jl < je then jl.toUInt64.toUInt32 else 0 := by
  by_cases hk : k < co.size
  · rw [writeRange]
    split <;> rw [Array.getElem!_set!_ne _ _ _ _ (by lia), Array.getElem!_set!_self _ _ _ hk] <;>
      simp_all
  · rw [ite_eq_right fun h ↦ hk h.1, writeRange]
    split <;> rw [Array.getElem!_set!_ne _ _ _ _ (by lia), getElem!_neg _ _ (by simpa using hk)] <;>
      rfl

private theorem getElem!_writeRange_succ (co : Array UInt32) (k : ℕ) (jl je : Int64) :
    (writeRange co k jl je)[k + 1]! =
      if k + 1 < co.size ∧ jl < je then je.toUInt64.toUInt32 else 0 := by
  by_cases hk : k + 1 < co.size
  · rw [writeRange]
    split <;> rw [Array.getElem!_set!_self _ _ _ (by simpa using hk)] <;> simp_all
  · rw [ite_eq_right fun h ↦ hk h.1, writeRange]
    split <;> rw [getElem!_neg _ _ (by simpa using hk)] <;> rfl

private theorem getElem!_writeBlocks_congr (ctx : Ctx) {co₁ co₂ : Array UInt32}
    (h : co₁.size = co₂.size) (k : ℕ) (lo hi : Int64) {t : ℕ} (ht : t < 2) :
    (writeBlocks ctx co₁ k lo hi)[k + t]! = (writeBlocks ctx co₂ k lo hi)[k + t]! := by
  interval_cases t
  · simp only [writeBlocks, Nat.add_zero]
    rw [getElem!_writeRange_self, getElem!_writeRange_self, h]
  · simp only [writeBlocks]
    rw [getElem!_writeRange_succ, getElem!_writeRange_succ, h]

private theorem getElem!_regionRanges_of_lt (ctx : Ctx) (A B : Int64) (co : Array UInt32)
    (i : USize) {j : ℕ} (hj : j < ctx.wps.size + 2 * i.toNat) :
    (regionRanges ctx A B co i)[j]! = co[j]! := by
  fun_induction regionRanges ctx A B co i with
  | case1 co i h ih =>
    rw [ih (by rw [USize.toNat_add_one_of_lt h]; lia), writeCut_eq_writeBlocks]
    exact getElem!_writeRange_of_lt _ (by lia) _ _
  | case2 => rfl

private theorem getElem!_regionRanges (ctx : Ctx) (A B : Int64) (co : Array UInt32) (i₀ : USize)
    {i : ℕ} (hi₀ : i₀.toNat ≤ i) (hi : i < ctx.region.size) (hR : ctx.region.size < 2 ^ 32)
    {t : ℕ} (ht : t < 2) :
    (regionRanges ctx A B co i₀)[ctx.wps.size + 2 * i + t]! =
      (writeBlocks ctx co (ctx.wps.size + 2 * i) (ctx.region[i].cutLo A B)
        (ctx.region[i].cutHi A B))[ctx.wps.size + 2 * i + t]! := by
  fun_induction regionRanges ctx A B co i₀ with
  | case1 co i₀ h ih =>
    have h1 := USize.toNat_add_one_of_lt h
    rcases Nat.eq_or_lt_of_le hi₀ with rfl | hlt
    · rw [getElem!_regionRanges_of_lt _ _ _ _ _ (by rw [h1]; lia), writeCut_eq_writeBlocks,
        Array.uget_eq_getElem]
    · rw [ih (by lia), getElem!_writeBlocks_congr _ (size_writeCut ..) _ _ _ ht]
  | case2 co i₀ h =>
    exact absurd (USize.lt_iff_toNat_lt.2 (by rw [Array.toNat_usize_of_lt hR]; lia)) h

/- The quotient by `512` of the sum `x + cOff + d` in `Int64`, for `|x| ≤ 2 ^ 62`, where no sum
wraps around. -/
private theorem toInt_add_add_shiftRight {x cI : Int64} {cOff : ℕ} (hc : cI.toInt = cOff)
    (hcO : cOff ≤ 2 ^ 30) (hx : |x.toInt| ≤ 2 ^ 62) {d : ℕ} (hd : d < 2 ^ 10) :
    ((x + cI + (UInt64.ofNat d).toInt64) >>> (9 : UInt64).toInt64).toInt =
      (x.toInt + cOff + d) / 512 := by
  have hx' := abs_le.mp hx
  have hdI : ((UInt64.ofNat d).toInt64).toInt = d := by
    rw [UInt64.toInt64_ofNat', Int64.toInt_ofNat', Int.bmod_eq_of_le (by norm_num)
      (by norm_num; lia)]
  have e1 : (x + cI).toInt = x.toInt + cOff := by
    rw [Int64.toInt_add_of_lt (by lia) (by lia), hc]
  rw [show (9 : UInt64).toInt64 = Int64.ofNat 9 by decide,
    Int64.toInt_shiftRight_ofNat _ (by decide),
    Int64.toInt_add_of_lt (by rw [e1, hdI]; lia) (by rw [e1, hdI]; lia), e1, hdI]
  rfl

/-- The lower end of the range of the blocks in the cut `[lo, hi]` that `JPoints.Fast.writeBlocks`
writes: every `c ∈ [-H, H]` of a block at or above it is at least `lo`. -/
private theorem le_of_toNat_writeBlocks_le {ctx : Ctx} {H cOff nb : ℕ} (hH : ctx.hI.toInt = H)
    (hc : ctx.cI.toInt = cOff) (hnb : ctx.nbI.toInt = nb) (hHc : H ≤ cOff)
    (hrow : cOff + H < 512 * nb) (hcO : cOff ≤ 2 ^ 30) (hnb' : nb < 2 ^ 32) {lo : Int64}
    (hlo : |lo.toInt| ≤ 2 ^ 62) {j : ℕ}
    (hj : (if lo ≤ -ctx.hI then (0 : UInt64).toInt64 else min ctx.nbI ((lo + ctx.cI +
      (511 : UInt64).toInt64) >>> (9 : UInt64).toInt64)).toUInt64.toUInt32.toNat ≤ j) {c : ℤ}
    (hc₁ : |c| ≤ H) (hc₂ : 512 * j ≤ c + cOff) : lo.toInt ≤ c := by
  have hHI : (-ctx.hI).toInt = -H := by
    rw [Int64.toInt_neg, hH, Int.bmod_eq_of_le (by norm_num; lia) (by norm_num; lia)]
  have hc' := abs_le.mp hc₁
  by_cases hl : lo ≤ -ctx.hI
  · rw [Int64.le_iff_toInt_le, hHI] at hl
    lia
  · rw [ite_eq_right hl, show (511 : UInt64) = UInt64.ofNat 511 from rfl] at hj
    have hl' : -(H : ℤ) < lo.toInt := by
      rw [← hHI]; exact Int.lt_of_not_ge fun h ↦ hl (Int64.le_iff_toInt_le.2 h)
    have e := toInt_add_add_shiftRight hc hcO hlo (d := 511) (by decide)
    have h1 := Int.lt_mul_ediv_self_add (x := lo.toInt + cOff + 511) (k := 512) (by decide)
    rw [Int64.toNat_toUInt32_toUInt64 (by rw [Int64.toInt_min, hnb, e]; lia)
      (by rw [Int64.toInt_min, hnb, e]; lia), Int64.toInt_min, hnb, e] at hj
    lia

/-- The upper end of the range of the blocks in the cut `[lo, hi]` that `JPoints.Fast.writeBlocks`
writes: every `c ∈ [-H, H]` of a block below it is at most `hi`. -/
private theorem le_of_lt_toNat_writeBlocks {ctx : Ctx} {H cOff nb : ℕ} (hH : ctx.hI.toInt = H)
    (hc : ctx.cI.toInt = cOff) (hrow : cOff + H < 512 * nb)
    (hcO : cOff ≤ 2 ^ 30) (hnb' : nb < 2 ^ 32) {hi : Int64} (hhi : |hi.toInt| ≤ 2 ^ 62) {j : ℕ}
    (hj : j < (if ctx.hI ≤ hi then ctx.nbI else max (0 : UInt64).toInt64 ((hi + ctx.cI +
      (1 : UInt64).toInt64) >>> (9 : UInt64).toInt64)).toUInt64.toUInt32.toNat) {c : ℤ}
    (hc₁ : |c| ≤ H) (hc₃ : c + cOff < 512 * j + 512) : c ≤ hi.toInt := by
  have hc' := abs_le.mp hc₁
  by_cases hh : ctx.hI ≤ hi
  · rw [Int64.le_iff_toInt_le, hH] at hh
    lia
  · rw [ite_eq_right hh, show (1 : UInt64) = UInt64.ofNat 1 from rfl] at hj
    have hh' : hi.toInt < H := by
      rw [← hH]; exact Int.lt_of_not_ge fun h ↦ hh (Int64.le_iff_toInt_le.2 h)
    have e := toInt_add_add_shiftRight hc hcO hhi (d := 1) (by decide)
    have h2 := Int.mul_ediv_self_le (x := hi.toInt + cOff + 1) (k := 512) (by decide)
    have h0 : ((0 : UInt64).toInt64).toInt = 0 := by decide
    rw [Int64.toNat_toUInt32_toUInt64 (by rw [Int64.toInt_max, h0, e]; lia)
      (by rw [Int64.toInt_max, h0, e]; lia), Int64.toInt_max, h0, e] at hj
    lia

/-- Every `c ∈ [-H, H]` of a block in the range of the blocks in the cut `[lo, hi]` that
`JPoints.Fast.writeBlocks` writes at the indices `k` and `k + 1` lies in the cut, when `lo` and
`hi` are at most `2 ^ 62` in absolute value. -/
theorem mem_cut_of_writeBlocks {ctx : Ctx} {H cOff nb : ℕ} (hH : ctx.hI.toInt = H)
    (hc : ctx.cI.toInt = cOff) (hnb : ctx.nbI.toInt = nb) (hHc : H ≤ cOff)
    (hrow : cOff + H < 512 * nb) (hcO : cOff ≤ 2 ^ 30) (hnb' : nb < 2 ^ 32) (co : Array UInt32)
    (k : ℕ) {lo hi : Int64} (hlo : |lo.toInt| ≤ 2 ^ 62) (hhi : |hi.toInt| ≤ 2 ^ 62) {j : ℕ}
    (hj₁ : ((writeBlocks ctx co k lo hi)[k]!).toNat ≤ j)
    (hj₂ : j < ((writeBlocks ctx co k lo hi)[k + 1]!).toNat) {c : ℤ} (hc₁ : |c| ≤ H)
    (hc₂ : 512 * j ≤ c + cOff) (hc₃ : c + cOff < 512 * j + 512) :
    lo.toInt ≤ c ∧ c ≤ hi.toInt := by
  simp only [writeBlocks] at hj₁ hj₂
  generalize hJL : (if lo ≤ -ctx.hI then (0 : UInt64).toInt64 else min ctx.nbI ((lo + ctx.cI +
    (511 : UInt64).toInt64) >>> (9 : UInt64).toInt64)) = JL at hj₁ hj₂
  generalize hJE : (if ctx.hI ≤ hi then ctx.nbI else max (0 : UInt64).toInt64 ((hi + ctx.cI +
    (1 : UInt64).toInt64) >>> (9 : UInt64).toInt64)) = JE at hj₁ hj₂
  rw [getElem!_writeRange_self] at hj₁
  rw [getElem!_writeRange_succ] at hj₂
  by_cases h2 : k + 1 < co.size ∧ JL < JE
  · rw [ite_eq_left h2] at hj₂
    rw [ite_eq_left ⟨by lia, h2.2⟩] at hj₁
    subst hJL hJE
    exact ⟨le_of_toNat_writeBlocks_le hH hc hnb hHc hrow hcO hnb' hlo hj₁ hc₁ hc₂,
      le_of_lt_toNat_writeBlocks hH hc hrow hcO hnb' hhi hj₂ hc₁ hc₃⟩
  · rw [ite_eq_right h2] at hj₂
    simp at hj₂

/-! ### The bit primes -/

/-- Every table that `JPoints.Fast.pickBits` returns has a property `P` that the tables of `small`,
the tables of the primes of `ps` and the entries of `acc` have. -/
theorem forall_mem_pickBits {cs : List ℤ} {deg : ℕ} {small : List PrimeData}
    {P : PrimeData → Prop} (hs : ∀ d ∈ small, P d) {n : Option ℕ} {ps : List ℕ}
    (hps : ∀ p ∈ ps, P (primeData cs deg p)) {S : Float} {acc : Array PrimeData}
    (hacc : ∀ d ∈ acc, P d) : ∀ d ∈ pickBits cs deg small n ps S acc, P d := by
  induction ps generalizing S acc with
  | nil => exact hacc
  | cons p ps ih =>
    rw [pickBits]
    split_ifs
    · exact hacc
    · refine ih (fun q hq ↦ hps q (.tail _ hq)) fun e he ↦ ?_
      rcases Array.mem_push.1 he with he | rfl
      · exact hacc e he
      · split
        · rename_i e he
          exact hs _ (List.mem_of_find?_eq_some he)
        · exact hps p (.head _)

/-! ### The tests and the sieve of a row -/

/-- The test of `JPoints.Fast.survivor` on the triple `(a, b, c)`: the bit primes, off the conic
`b² = 4ac`, and `gcd(a, b, c) = 1`. -/
def survivorTest (ctx : Ctx) (a b c : ℤ) : Bool :=
  bitPass ctx.bps a b c 0 && b * b != 4 * a * c &&
    natGcd (natGcd a.natAbs b.natAbs) c.natAbs == 1

/-- The condition of the real region on the triple `(a, b, c)`: `c` lies in the cut of the row
`(a, b)` by no interval of the region of `ctx`. -/
def RegionAdmits (ctx : Ctx) (a b c : ℤ) : Prop :=
  ∀ r ∈ ctx.region,
    ¬((r.cutLo (.ofInt a) (.ofInt b)).toInt ≤ c ∧ c ≤ (r.cutHi (.ofInt a) (.ofInt b)).toInt)

/-- The conditions under which the sieve of the row `(a, b)` of the context `ctx`, with the word
primes `wsel`, keeps the bit of `c`. -/
structure RowAdmits (ctx : Ctx) (wsel : List PrimeData) (a b c : ℤ) : Prop where
  /-- The condition at 2, when the search uses it and `a ≠ 0`. -/
  twoadic : ctx.use2 = true → a ≠ 0 →
    ctx.alive2[(a % 64).toNat * 64 + (b % 64).toNat]! = true ∧
      (ctx.mask2[(a % 64).toNat * 64 + (b % 64).toNat]!).toBitVec.getLsbD (c % 64).toNat = true
  /-- `c` is odd when `a` and `b` are even. -/
  odd : a % 2 = 0 → b % 2 = 0 → c % 2 = 1
  /-- The classes of the word primes. -/
  words : ∀ d ∈ wsel, d.admits a b c = true
  /-- The real region. -/
  region : RegionAdmits ctx a b c

private theorem fst_row (ctx : Ctx) (first : Bool) (a : ℤ) (aU : USize) (b : ℤ) (bh : USize)
    (out : Array Point) (co cw : { co : Array UInt32 // ctx.wps.usize ≤ co.usize }) :
    (row ctx first a aU b bh out co cw).1 =
      if (ctx.use2 && aU != 0 && !ctx.alive2[(aU % 64 * 64 + (bh + ctx.h64) % 64).toNat]!) = true
      then out
      else if ctx.region.size = 0 then
        if ctx.nb ≤ ctx.cb then
          runBlocks ctx first co.val co.property a b (rowFill ctx aU bh) 0 0 ctx.nb out
        else (chunkLoop ctx first co.val co.property a b (rowFill ctx aU bh) 0 0 out cw).1
      else if ctx.nb ≤ ctx.cb then
        sieveChunk ctx first (regionRanges ctx (.ofInt a) (.ofInt b) co.val 0)
          (regionRanges ctx (.ofInt a) (.ofInt b) co.val 0)
          (by rw [usize_regionRanges]; exact co.property) a b (rowFill ctx aU bh) 0 ctx.nb out
      else (chunkLoop ctx first (regionRanges ctx (.ofInt a) (.ofInt b) co.val 0)
        (by rw [usize_regionRanges]; exact co.property) a b (rowFill ctx aU bh) 0 0 out cw).1 := by
  rw [row]
  dsimp only
  by_cases h1 : (ctx.use2 && aU != 0 && !ctx.alive2[(aU % 64 * 64 + (bh + ctx.h64) % 64).toNat]!) =
    true <;> by_cases h2 : ctx.region.size = 0 <;> by_cases h3 : ctx.nb ≤ ctx.cb <;>
    simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true] <;> rfl

section Context

variable {cs : List ℤ} {deg H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning}

/-! ### The rows of the context -/

/-- The edge masks of the rows of the context: the bit positions of the `c ∈ [-H, H]`. -/
private theorem rowEdges_mkCtx (hH : H ≤ 2 ^ 26) :
    RowEdges (mkCtx cs deg H rows all W tu) ((H / 64 + (H + 63) / 64 + 1 + 7) / 8)
      (fun n ↦ decide (64 * ((H + 63) / 64) ≤ n + H ∧ n ≤ 64 * ((H + 63) / 64) + H)) where
  nb_eq := toNat_nb_mkCtx hH
  wl_eq := USize.toNat_ofNat_of_lt_32 (by lia)
  blocks_lt := by lia
  first i hi kk hkk := by interval_cases i <;> exact getLsbD_edgeMask H _ hkk
  last i hi kk hkk := by interval_cases i <;> exact getLsbD_edgeMask H _ hkk
  mid n h1 h2 := decide_eq_true (by lia)

/-- The sieve of a row keeps the class offsets of the row. -/
theorem rowOffsets_row (first : Bool) {a : ℕ} {b : ℤ} (out : Array Point)
    (co cw : { co : Array UInt32 // (mkCtx cs deg H rows all W tu).wps.usize ≤ co.usize })
    (hR : RowOffsets (mkCtx cs deg H rows all W tu) a b co.val) :
    RowOffsets (mkCtx cs deg H rows all W tu) a b
      (row (mkCtx cs deg H rows all W tu) first a a.toUSize b (b + H).toNat.toUSize out co
        cw).2.1.val := by
  intro k hk
  have h1 : (regionRanges (mkCtx cs deg H rows all W tu) (.ofInt a) (.ofInt b) co.val 0)[k]! =
      co.val[k]! := getElem!_regionRanges_of_lt _ _ _ _ _ (by simp; lia)
  rw [row]
  dsimp only
  split_ifs <;> first | exact hR k hk | (rw [h1]; exact hR k hk)

theorem p_mem_oddPrimes_of_mem_bps_mkCtx {d : PrimeData}
    (hd : d ∈ (mkCtx cs deg H rows all W tu).bps) : d.p ∈ oddPrimes := by
  have hs (e : PrimeData) (he : e ∈ (wordChoice cs deg H tu).1) : e.p ∈ oddPrimes :=
    (eq_primeData_of_mem_wordChoice_fst he).1
  refine forall_mem_pickBits (P := (·.p ∈ oddPrimes)) hs (fun p hp ↦ ?_) (by simp) d hd
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact hs e (List.mem_mergeSort.1 (List.mem_filter.1 he).1)
  · exact (List.mem_filter.1 hp).1

/-! ### The real region of the context -/

theorem mem_region_mkCtx {r : RegionEnds} (hr : r ∈ (mkCtx cs deg H rows all W tu).region) :
    ∃ e ∈ negIntervals cs H, r = RegionEnds.ofNegInterval e := by
  change r ∈ regionFor cs H _ _ _ tu at hr
  simp only [regionFor] at hr
  split at hr
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hr)
    exact ⟨e, he, rfl⟩
  · simp at hr

private theorem size_region_mkCtx_le : (mkCtx cs deg H rows all W tu).region.size ≤ 8 := by
  change (regionFor cs H _ _ _ tu).size ≤ 8
  simp only [regionFor]
  split
  · simp [negIntervals]
  · simp

theorem abs_toInt_cut_le_of_mem_region (hH : H ≤ 2 ^ 26) {a : ℕ} (ha : a ≤ H) {b : ℤ}
    (hb : |b| ≤ H) {r : RegionEnds} (hr : r ∈ (mkCtx cs deg H rows all W tu).region) :
    |(r.cutLo (.ofInt a) (.ofInt b)).toInt| ≤ 2 ^ 62 ∧
      |(r.cutHi (.ofInt a) (.ofInt b)).toInt| ≤ 2 ^ 62 := by
  obtain ⟨e, he, rfl⟩ := mem_region_mkCtx hr
  have hck := check_of_mem_negIntervals he
  have hb' : |b| ≤ 2 ^ 26 := hb.trans (mod_cast hH)
  have ha' : (a : ℤ) ≤ 2 ^ 26 := mod_cast ha.trans hH
  rw [RegionEnds.toInt_cutLo hck (Int.natCast_nonneg a) ha' hb',
    RegionEnds.toInt_cutHi hck (Int.natCast_nonneg a) ha' hb']
  exact ⟨NegInterval.abs_cutLo_le hck (Int.natCast_nonneg a) ha' hb',
    NegInterval.abs_cutHi_le hck (Int.natCast_nonneg a) ha' hb'⟩

/-- A triple `(a, b, c)` of a block of the row `(a, b)` that lies in a range of the region lies in
the cut of an interval of the region: `JPoints.Fast.RegionAdmits` fails for it. -/
private theorem not_regionAdmits_of_inRanges (hH : H ≤ 2 ^ 26) {a : ℕ} (ha : a ≤ H) {b : ℤ}
    (hb : |b| ≤ H) (co : Array UInt32) {j : ℕ}
    (hj : inRanges (mkCtx cs deg H rows all W tu)
      (regionRanges (mkCtx cs deg H rows all W tu) (.ofInt a) (.ofInt b) co 0) j = true)
    {c : ℤ} (hc : |c| ≤ H) (hc₂ : 512 * j ≤ c + (64 * ((H + 63) / 64) : ℕ))
    (hc₃ : c + (64 * ((H + 63) / 64) : ℕ) < 512 * j + 512) :
    ¬RegionAdmits (mkCtx cs deg H rows all W tu) a b c := by
  obtain ⟨i, hi, h1, h2⟩ := (inRanges_eq_true_iff ..).1 hj
  have hR := size_region_mkCtx_le (cs := cs) (deg := deg) (H := H) (rows := rows) (all := all)
    (W := W) (tu := tu)
  have e0 := getElem!_regionRanges (mkCtx cs deg H rows all W tu) (.ofInt a) (.ofInt b) co 0
    (Nat.zero_le i) hi (by lia) (t := 0) (by decide)
  have e1 := getElem!_regionRanges (mkCtx cs deg H rows all W tu) (.ofInt a) (.ofInt b) co 0
    (Nat.zero_le i) hi (by lia) (t := 1) (by decide)
  rw [Nat.add_zero] at e0
  rw [e0] at h1
  rw [e1] at h2
  obtain ⟨hlo, hhi⟩ := abs_toInt_cut_le_of_mem_region hH ha hb (Array.getElem_mem hi)
  exact fun hA ↦ hA _ (Array.getElem_mem hi) (mem_cut_of_writeBlocks
    (Int64.toInt_ofNat_of_lt (by lia)) (Int64.toInt_ofNat_of_lt (by lia))
    (Int64.toInt_ofNat_of_lt (by lia)) (by lia) (by lia) (by lia) (by lia) co _ hlo hhi h1 h2 hc hc₂
    hc₃)

/-! ### The points of a row of the context -/

/-- The test of `JPoints.Fast.survivor` in words is that of `JPoints.Fast.survivorTest` on the
bit positions of a row. -/
private theorem survivorPoints_mkCtx (hH : H ≤ 2 ^ 26) {a : ℕ} (ha : a ≤ H) {b : ℤ} (hb : |b| ≤ H)
    {n : ℕ} (hn : n ≤ 64 * ((H + 63) / 64) + H) :
    survivorPoints (mkCtx cs deg H rows all W tu) a b n =
      if survivorTest (mkCtx cs deg H rows all W tu) a b ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ))
      then exactPoints cs H all W a b ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ)) else [] := by
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have h := bitPassWords_eq_bitPass (bps := (mkCtx cs deg H rows all W tu).bps)
    (fun d hd ↦ ⟨pos_of_mem_oddPrimes (p_mem_oddPrimes_of_mem_bps_mkCtx hd),
      lt_of_mem_oddPrimes (p_mem_oddPrimes_of_mem_bps_mkCtx hd)⟩) (H := H)
    (cOff := 64 * ((H + 63) / 64)) (a := (a : ℤ)) (b := b)
    (c := (n : ℤ) - (64 * ((H + 63) / 64) : ℕ)) (by lia) (by lia) (by lia) (by lia) (by lia)
    (by lia) 0
  rw [show ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ) + (64 * ((H + 63) / 64) : ℕ)).toNat = n by lia]
    at h
  rw [survivorPoints, survivorTest]
  exact congr(if $h && _ && _ then _ else _)

/- The index of the tables of the condition at 2 that the row `(a, b)` of the context reads. -/
private theorem toNat_mod_mul_add_mod_mkCtx (hH : H ≤ 2 ^ 26) {a : ℕ} (ha : a ≤ H) {b : ℤ}
    (hb : |b| ≤ H) :
    (a.toUSize % 64 * 64 + ((b + H).toNat.toUSize + (mkCtx cs deg H rows all W tu).h64) %
      64).toNat = ((a : ℤ) % 64).toNat * 64 + (b % 64).toNat := by
  change (a.toUSize % 64 * 64 + ((b + H).toNat.toUSize + ((64 - H % 64) % 64).toUSize) %
    64).toNat = _
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have h64 : (64 : USize).toNat = 64 := USize.toNat_ofNat_of_lt_two_pow_32 (by decide)
  have haU : a.toUSize.toNat = a := USize.toNat_ofNat_of_lt_32 (by lia)
  have hbU : (b + H).toNat.toUSize.toNat = (b + H).toNat := USize.toNat_ofNat_of_lt_32 (by lia)
  have hhU : ((64 - H % 64) % 64).toUSize.toNat = (64 - H % 64) % 64 :=
    USize.toNat_ofNat_of_lt_32 (by lia)
  have hs : ((b + H).toNat.toUSize + ((64 - H % 64) % 64).toUSize).toNat =
      (b + H).toNat + (64 - H % 64) % 64 := by
    rw [USize.toNat_add_of_lt (by rw [hbU, hhU]; lia), hbU, hhU]
  have hm : (a.toUSize % 64 * 64).toNat = a % 64 * 64 := by
    rw [USize.toNat_mul_of_lt (by rw [USize.toNat_mod, haU, h64]; lia), USize.toNat_mod, haU, h64]
  rw [USize.toNat_add_of_lt (by rw [hm, USize.toNat_mod, hs, h64]; lia), hm, USize.toNat_mod, hs,
    h64]
  lia

/-- The sieve of a row of one chunk without the region, from the class offsets `X` of the row. -/
private theorem toList_runBlocks_mkCtx (hH : H ≤ 2 ^ 26) {a : ℕ} {b : ℤ} {X : Array UInt32}
    (hXu : (mkCtx cs deg H rows all W tu).wps.usize ≤ X.usize)
    (hX : RowOffsets (mkCtx cs deg H rows all W tu) a b X)
    (h : (mkCtx cs deg H rows all W tu).nb ≤ (mkCtx cs deg H rows all W tu).cb) (first : Bool)
    (fill : UInt64) (out : Array Point) :
    (runBlocks (mkCtx cs deg H rows all W tu) first X hXu a b fill 0 0
      (mkCtx cs deg H rows all W tu).nb out).toList = pushFlatMap first out.toList
      ((List.range' 0 (512 * ((H / 64 + (H + 63) / 64 + 1 + 7) / 8))).filter fun n ↦
        fill.toBitVec.getLsbD (n % 64) &&
        decide (64 * ((H + 63) / 64) ≤ n + H ∧ n ≤ 64 * ((H + 63) / 64) + H) &&
        ((wordChoice cs deg H tu).2.1.take (mkCtx cs deg H rows all W tu).wps.size).all
          fun d ↦ d.admits a b ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ)))
        (survivorPoints (mkCtx cs deg H rows all W tu) a b) := by
  have hE := rowEdges_mkCtx (cs := cs) (deg := deg) (rows := rows) (all := all) (W := W)
    (tu := tu) hH
  have hS := blockSieve_mkCtx (chunkOffsets_zero_mkCtx hX)
  have h' := USize.le_iff_toNat_le.1 h
  rw [hE.nb_eq] at hS h'
  rw [toList_runBlocks first hXu a b _ hS hE (min_le_right _ _) rfl le_rfl
    (by rw [hE.nb_eq]; lia) (by rw [hE.nb_eq]; lia), hE.nb_eq, USize.toNat_zero, Nat.mul_zero]

/-- The sieve of a row of one chunk, from the class offsets `X` of the row, which skips the blocks
in the ranges of the region that `X` holds after them. -/
private theorem toList_sieveChunk_mkCtx (hH : H ≤ 2 ^ 26) {a : ℕ} {b : ℤ} {X : Array UInt32}
    (hXu : (mkCtx cs deg H rows all W tu).wps.usize ≤ X.usize)
    (hX : RowOffsets (mkCtx cs deg H rows all W tu) a b X)
    (h : (mkCtx cs deg H rows all W tu).nb ≤ (mkCtx cs deg H rows all W tu).cb) (first : Bool)
    (fill : UInt64) (out : Array Point) :
    (sieveChunk (mkCtx cs deg H rows all W tu) first X X hXu a b fill 0
      (mkCtx cs deg H rows all W tu).nb out).toList = pushFlatMap first out.toList
      ((List.range' 0 (512 * ((H / 64 + (H + 63) / 64 + 1 + 7) / 8))).filter fun n ↦
        !inRanges (mkCtx cs deg H rows all W tu) X (n / 512) && fill.toBitVec.getLsbD (n % 64) &&
        decide (64 * ((H + 63) / 64) ≤ n + H ∧ n ≤ 64 * ((H + 63) / 64) + H) &&
        ((wordChoice cs deg H tu).2.1.take (mkCtx cs deg H rows all W tu).wps.size).all
          fun d ↦ d.admits a b ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ)))
        (survivorPoints (mkCtx cs deg H rows all W tu) a b) := by
  have hE := rowEdges_mkCtx (cs := cs) (deg := deg) (rows := rows) (all := all) (W := W)
    (tu := tu) hH
  have hS := blockSieve_mkCtx (chunkOffsets_zero_mkCtx hX)
  have h' := USize.le_iff_toNat_le.1 h
  rw [hE.nb_eq] at hS h'
  rw [toList_sieveChunk first _ _ a b _ hS hE (min_le_right _ _)
    (USize.lt_iff_toNat_lt.2 (by rw [hE.nb_eq]; lia)) (by rw [hE.nb_eq]; lia) out,
    hE.nb_eq, USize.toNat_zero, Nat.mul_zero, Nat.sub_zero]

/-- The sieve of a row of several chunks, from the class offsets `X` of the row, which skips the
blocks in the ranges of the region that `X` holds after them (none when the region is empty). -/
private theorem toList_chunkLoop_mkCtx (hH : H ≤ 2 ^ 26) {a : ℕ} {b : ℤ} {X : Array UInt32}
    (hXu : (mkCtx cs deg H rows all W tu).wps.usize ≤ X.usize)
    (hX : RowOffsets (mkCtx cs deg H rows all W tu) a b X) (first : Bool) (fill : UInt64)
    (out : Array Point)
    (cw : { cw : Array UInt32 // (mkCtx cs deg H rows all W tu).wps.usize ≤ cw.usize }) :
    (chunkLoop (mkCtx cs deg H rows all W tu) first X hXu a b fill 0 0 out cw).1.toList =
      pushFlatMap first out.toList
        ((List.range' 0 (512 * ((H / 64 + (H + 63) / 64 + 1 + 7) / 8))).filter fun n ↦
          !inRanges (mkCtx cs deg H rows all W tu) X (n / 512) && fill.toBitVec.getLsbD (n % 64) &&
          decide (64 * ((H + 63) / 64) ≤ n + H ∧ n ≤ 64 * ((H + 63) / 64) + H) &&
          ((wordChoice cs deg H tu).2.1.take (mkCtx cs deg H rows all W tu).wps.size).all
            fun d ↦ d.admits a b ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ)))
        (survivorPoints (mkCtx cs deg H rows all W tu) a b) := by
  have hE := rowEdges_mkCtx (cs := cs) (deg := deg) (rows := rows) (all := all) (W := W)
    (tu := tu) hH
  have hcb : (mkCtx cs deg H rows all W tu).cb.toNat ≤ 128 := toNat_cb_mkCtx_le
  rw [toList_chunkLoop first X hXu a b fill hE toNat_cb_mkCtx_pos (by lia)
      (Q := fun c X ↦ c * (mkCtx cs deg H rows all W tu).cb.toNat <
        (H / 64 + (H + 63) / 64 + 1 + 7) / 8 →
          ChunkOffsets (mkCtx cs deg H rows all W tu) a b
            (c * (mkCtx cs deg H rows all W tu).cb.toNat) X)
      (fun c X hc hX ↦ hE.nb_eq ▸ blockSieve_mkCtx (hX hc))
      (fun _ ↦ by rw [Nat.zero_mul]; exact chunkOffsets_zero_mkCtx hX)
      (fun c _ cw hcw hc ↦ chunkOffsets_mkCtx hH hXu hX (by rwa [hE.nb_eq]) cw hcw) 0 0
      (by simp) (by simp) out cw, USize.toNat_zero, Nat.mul_zero, Nat.sub_zero]

/-- The sieve of a row that the condition at 2 does not skip: the points of the bit positions whose
blocks lie in no range of the region and whose bits the fill word, the edges and the word primes
keep, in increasing order. -/
private theorem toList_row_mkCtx (hH : H ≤ 2 ^ 26) (first : Bool) {a : ℕ} {b : ℤ}
    (out : Array Point)
    (co cw : { co : Array UInt32 // (mkCtx cs deg H rows all W tu).wps.usize ≤ co.usize })
    (hR : RowOffsets (mkCtx cs deg H rows all W tu) a b co.val)
    (hskip : ¬((mkCtx cs deg H rows all W tu).use2 && a.toUSize != 0 &&
      !(mkCtx cs deg H rows all W tu).alive2[(a.toUSize % 64 * 64 + ((b + H).toNat.toUSize +
        (mkCtx cs deg H rows all W tu).h64) % 64).toNat]!) = true) :
    (row (mkCtx cs deg H rows all W tu) first a a.toUSize b (b + H).toNat.toUSize out co
        cw).1.toList = pushFlatMap first out.toList
      ((List.range' 0 (512 * ((H / 64 + (H + 63) / 64 + 1 + 7) / 8))).filter fun n ↦
        !inRanges (mkCtx cs deg H rows all W tu)
          (regionRanges (mkCtx cs deg H rows all W tu) (.ofInt a) (.ofInt b) co.val 0) (n / 512) &&
        (rowFill (mkCtx cs deg H rows all W tu) a.toUSize
          (b + H).toNat.toUSize).toBitVec.getLsbD (n % 64) &&
        decide (64 * ((H + 63) / 64) ≤ n + H ∧ n ≤ 64 * ((H + 63) / 64) + H) &&
        ((wordChoice cs deg H tu).2.1.take (mkCtx cs deg H rows all W tu).wps.size).all
          fun d ↦ d.admits a b ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ)))
        (survivorPoints (mkCtx cs deg H rows all W tu) a b) := by
  rw [fst_row, ite_eq_right hskip]
  have hR' : RowOffsets (mkCtx cs deg H rows all W tu) a b
      (regionRanges (mkCtx cs deg H rows all W tu) (.ofInt a) (.ofInt b) co.val 0) := fun k hk ↦ by
    rw [getElem!_regionRanges_of_lt _ _ _ _ _ (by simp; lia)]; exact hR k hk
  split_ifs with h1 h2 h2
  · rw [toList_runBlocks_mkCtx hH co.property hR h2]
    simp only [inRanges_eq_false_of_size_eq_zero h1, Bool.not_false, Bool.true_and]
  · rw [toList_chunkLoop_mkCtx hH co.property hR]
    simp only [inRanges_eq_false_of_size_eq_zero h1, Bool.not_false, Bool.true_and]
  · exact toList_sieveChunk_mkCtx hH _ hR' h2 first _ out
  · exact toList_chunkLoop_mkCtx hH _ hR' first _ out cw

private theorem getLsbD_rowFill_of_rowAdmits (hH : H ≤ 2 ^ 26) {a : ℕ} (ha : a ≤ H) {b : ℤ}
    (hb : |b| ≤ H) {c : ℤ}
    (hR : RowAdmits (mkCtx cs deg H rows all W tu) (wordChoice cs deg H tu).2.1 a b c) :
    (rowFill (mkCtx cs deg H rows all W tu) a.toUSize
      (b + H).toNat.toUSize).toBitVec.getLsbD (c % 64).toNat = true := by
  have hpar : (a.toUSize % 2 == 0 && ((b + H).toNat.toUSize +
      (mkCtx cs deg H rows all W tu).hU) % 2 == 0) = ((a : ℤ) % 2 == 0 && b % 2 == 0) :=
    mod_two_beq_zero_and_add_mod_two_beq_zero hH ha hb
  rw [getLsbD_rowFill _ _ _ (kk := (c % 64).toNat) (by lia), toNat_mod_mul_add_mod_mkCtx hH ha hb,
    toUSize_bne_zero hH ha, hpar, Bool.and_eq_true]
  constructor
  · cases h : ((mkCtx cs deg H rows all W tu).use2 && ((a : ℤ) != 0))
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne] at h
      simp [(hR.twoadic h.1 h.2).2]
  · cases h : ((a : ℤ) % 2 == 0 && b % 2 == 0)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
      lia [hR.odd h.1 h.2]

/-- The points of the bit positions of a row whose bits are set, in the window of the `c ∈ [-H, H]`,
by the test of `JPoints.Fast.survivorTest`. -/
private theorem pushFlatMap_survivorPoints_mkCtx (hH : H ≤ 2 ^ 26) {a : ℕ} (ha : a ≤ H) {b : ℤ}
    (hb : |b| ≤ H) {N : ℕ} (hN : 64 * ((H + 63) / 64) + H < N) {B : ℕ → Bool}
    (hB : ∀ n, B n = true → 64 * ((H + 63) / 64) ≤ n + H ∧ n ≤ 64 * ((H + 63) / 64) + H)
    (first : Bool) (out : List Point) :
    pushFlatMap first out ((List.range' 0 N).filter B)
        (survivorPoints (mkCtx cs deg H rows all W tu) a b) =
      pushFlatMap first out ((List.range (2 * H + 1)).filter fun i : ℕ ↦
        B (64 * ((H + 63) / 64) - H + i) &&
          survivorTest (mkCtx cs deg H rows all W tu) a b ((i : ℤ) - H))
        fun i : ℕ ↦ exactPoints cs H all W a b ((i : ℤ) - H) := by
  have hc (i : ℕ) : (((64 * ((H + 63) / 64) - H + i : ℕ) : ℤ) - (64 * ((H + 63) / 64) : ℕ)) =
      (i : ℤ) - H := by lia
  rw [pushFlatMap_congr fun n hn ↦ survivorPoints_mkCtx hH ha hb (hB n (List.mem_filter.1 hn).2).2,
    pushFlatMap_ite_nil (p := fun n : ℕ ↦ survivorTest (mkCtx cs deg H rows all W tu) a b
      ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ)))
      (g := fun n : ℕ ↦ exactPoints cs H all W a b ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ))),
    List.filter_filter, List.filter_range'_eq_of_window (by lia) hN fun n hn ↦
      hB n (Bool.and_eq_true_iff.1 hn).2, List.filter_map, pushFlatMap_map]
  simp only [Function.comp_def, hc, Bool.and_comm (survivorTest _ _ _ _)]

/-- The bit of a triple of a row that `JPoints.Fast.RowAdmits` admits is set: its block lies in no
range of the region, the fill word keeps it and so do the word primes. -/
theorem bits_of_rowAdmits (hH : H ≤ 2 ^ 26) {a : ℕ} (ha : a ≤ H) {b : ℤ} (hb : |b| ≤ H)
    (co : Array UInt32) {c : ℤ} (hc : |c| ≤ H)
    (hRA : RowAdmits (mkCtx cs deg H rows all W tu) (wordChoice cs deg H tu).2.1 a b c) :
    (!inRanges (mkCtx cs deg H rows all W tu)
        (regionRanges (mkCtx cs deg H rows all W tu) (.ofInt a) (.ofInt b) co 0)
        ((c + (64 * ((H + 63) / 64) : ℕ)).toNat / 512) &&
      (rowFill (mkCtx cs deg H rows all W tu) a.toUSize
        (b + H).toNat.toUSize).toBitVec.getLsbD (c % 64).toNat &&
      (wordChoice cs deg H tu).2.1.all fun d ↦ d.admits a b c) = true := by
  have hc' := abs_le.1 hc
  have h1 := Bool.eq_false_iff.2 fun h ↦ not_regionAdmits_of_inRanges hH ha hb co
    (j := (c + (64 * ((H + 63) / 64) : ℕ)).toNat / 512) h hc (by lia) (by lia) hRA.region
  rw [h1, getLsbD_rowFill_of_rowAdmits hH ha hb hRA, List.all_eq_true.2 hRA.words]
  rfl

/-- The sieve of a row that the condition at 2 does not skip lists the points over the triples of
the row whose bits are set and that pass the tests of `JPoints.Fast.survivorTest`, all of them or,
with `first` set, as long as `out` is empty (`JPoints.Fast.pushFlatMap`). -/
theorem toList_row_eq_filter_intRange (hH : H ≤ 2 ^ 26) (first : Bool) {a : ℕ} (ha : a ≤ H)
    {b : ℤ} (hb : |b| ≤ H) (out : Array Point)
    (co cw : { co : Array UInt32 // (mkCtx cs deg H rows all W tu).wps.usize ≤ co.usize })
    (hR : RowOffsets (mkCtx cs deg H rows all W tu) a b co.val)
    (hskip : ¬((mkCtx cs deg H rows all W tu).use2 && a.toUSize != 0 &&
      !(mkCtx cs deg H rows all W tu).alive2[(a.toUSize % 64 * 64 + ((b + H).toNat.toUSize +
        (mkCtx cs deg H rows all W tu).h64) % 64).toNat]!) = true) :
    (row (mkCtx cs deg H rows all W tu) first a a.toUSize b (b + H).toNat.toUSize out co
        cw).1.toList = pushFlatMap first out.toList ((intRange H).filter fun c : ℤ ↦
        (!inRanges (mkCtx cs deg H rows all W tu)
          (regionRanges (mkCtx cs deg H rows all W tu) (.ofInt a) (.ofInt b) co.val 0)
          ((c + (64 * ((H + 63) / 64) : ℕ)).toNat / 512) &&
        (rowFill (mkCtx cs deg H rows all W tu) a.toUSize
          (b + H).toNat.toUSize).toBitVec.getLsbD (c % 64).toNat &&
        (wordChoice cs deg H tu).2.1.all fun d ↦ d.admits a b c) &&
          survivorTest (mkCtx cs deg H rows all W tu) a b c)
        (exactPoints cs H all W a b ·) := by
  rw [toList_row_mkCtx hH first out co cw hR hskip, pushFlatMap_survivorPoints_mkCtx hH ha hb
    (by lia) fun n hn ↦ by simpa using (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hn).1).2,
    filter_intRange, pushFlatMap_map]
  congr 1
  refine List.filter_congr fun i hi ↦ ?_
  have hi' := List.mem_range.1 hi
  rw [size_wps_mkCtx, List.take_length]
  simp only [show (((i : ℤ) - H) + (64 * ((H + 63) / 64) : ℕ)).toNat =
      64 * ((H + 63) / 64) - H + i by lia,
    show (((i : ℤ) - H) % 64).toNat = (64 * ((H + 63) / 64) - H + i) % 64 by lia,
    show ((64 * ((H + 63) / 64) - H + i : ℕ) - (64 * ((H + 63) / 64) : ℕ) : ℤ) = (i : ℤ) - H by
      lia,
    decide_eq_true (show 64 * ((H + 63) / 64) ≤ 64 * ((H + 63) / 64) - H + i + H ∧
      64 * ((H + 63) / 64) - H + i ≤ 64 * ((H + 63) / 64) + H by lia), Bool.and_true]

/-- The sieve of a row lists the points over the triples of the row whose bits it keeps and that
pass the tests of `JPoints.Fast.survivor`, in increasing `c`, all of them or, with `first` set, as
long as `out` is empty (`JPoints.Fast.pushFlatMap`); it keeps every bit that the conditions of
`JPoints.Fast.RowAdmits` admit, when the first entries of `co` are the class offsets of the row. -/
theorem row_toList (hH : H ≤ maxSearchHeight) (first : Bool) {a : ℕ} (ha : a ≤ H) {b : ℤ}
    (hb : |b| ≤ H) (out : Array Point)
    (co cw : { co : Array UInt32 // (mkCtx cs deg H rows all W tu).wps.usize ≤ co.usize })
    (hR : RowOffsets (mkCtx cs deg H rows all W tu) a b co.val) :
    ∃ bit : ℤ → Bool,
      (∀ c : ℤ, |c| ≤ H →
        RowAdmits (mkCtx cs deg H rows all W tu) (wordChoice cs deg H tu).2.1 a b c →
          bit c = true) ∧
      (row (mkCtx cs deg H rows all W tu) first a a.toUSize b (b + H).toNat.toUSize out co
          cw).1.toList =
        pushFlatMap first out.toList ((intRange H).filter fun c ↦
          bit c && survivorTest (mkCtx cs deg H rows all W tu) a b c)
            (exactPoints cs H all W a b ·) := by
  have hH' : H ≤ 2 ^ 26 := hH.trans maxSearchHeight_le_two_pow_26
  by_cases hskip : ((mkCtx cs deg H rows all W tu).use2 && a.toUSize != 0 &&
      !(mkCtx cs deg H rows all W tu).alive2[(a.toUSize % 64 * 64 + ((b + H).toNat.toUSize +
        (mkCtx cs deg H rows all W tu).h64) % 64).toNat]!) = true
  · refine ⟨fun _ ↦ false, fun c _ hRA ↦ ?_, by rw [fst_row, ite_eq_left hskip]; simp⟩
    rw [toNat_mod_mul_add_mod_mkCtx hH' ha hb, toUSize_bne_zero hH' ha] at hskip
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hskip
    exact (Bool.false_ne_true (hskip.2.symm.trans (hRA.twoadic hskip.1.1 hskip.1.2).1)).elim
  · exact ⟨_, fun c hc hRA ↦ bits_of_rowAdmits hH' ha hb co.val hc hRA,
      toList_row_eq_filter_intRange hH' first ha hb out co cw hR hskip⟩

end Context

end JPoints.Fast

end
