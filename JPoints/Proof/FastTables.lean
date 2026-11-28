/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Tables
public import JPoints.Proof.Admits
public import Mathlib.Data.Nat.Prime.Defs

import JPoints.Proof.Bits
import JPoints.Proof.Containers
import JPoints.Proof.FastWords

/-!
# The tables of the fast search

The tables of `JPoints.Fast.primeData` modulo an odd prime `p` decide the test of the first two
stages of the sieve, `JPoints.refAdmits12` (`JPoints.Fast.admits_primeData`): the table of the
square roots is `JPoints.refSquareRoot` (the last even root written wins), that of the inverses is
`JPoints.refInverse`, the remainder of `JPoints.Fast.remLoop` is that of `JPoints.refRemainder`
(the same steps, counted down, in natural numbers), so that `JPoints.Fast.pointOnJ` and
`JPoints.Fast.isPointOnJ` are `JPoints.refPointOnJ` and `JPoints.refIsPointOnJ`, the value of
`JPoints.Fast.evalMod` is that of `JPoints.sexticForm` at `(x, 1)` reduced modulo `p` (Horner's rule
modulo `p`), and the bytes of the tables `t1` and `t0` are set exactly at the admitted classes. A
prime whose table `t0` admits no class admits no class `(a, b, c)` with `p ∣ a` and `p ∤ b`
(`JPoints.Fast.refAdmits12_eq_false_of_dead0`). The table of the conic pass modulo `p`
(`JPoints.Fast.conicPrime`) has its byte of the classes `i, j < p` of a pair `(s, t)` set exactly
when, for `i = 0`, the curve has points at infinity modulo `p`, or, for `i ≠ 0`, `f(j i⁻¹)` is a
square modulo `p` (`JPoints.Fast.getElem!_tab_conicPrime_bne_zero`).

The long table of the word primes holds the class blocks of each prime one after the other
(`JPoints.Fast.longTable`), appended to a table that starts empty, so that it has the bytes of the
blocks for every list of primes (`JPoints.Fast.size_longTable`). The bit `kk` of the word
`j < p + L` of the class block of `ci = a p + b` of the word prime `p = ds[k].p` says whether the
class `(a, b, 64 j + kk)` modulo `p` is admitted (`JPoints.Fast.getLsbD_getElem!_longTable`), and
the word primes of `JPoints.Fast.wordPrimes` hold the positions of their blocks
(`JPoints.Fast.getElem_wordPrimes`). The bit `c` of the pattern of a class is the byte of the table
`t1` or `t0` that `JPoints.Fast.PrimeData.classAdmits` reads, at the index that
`JPoints.Fast.patternLoop` steps by the inverse instead of taking a remainder; the bytes of a class
block repeat with the period `p`, as its bits do, so that the copies of its first bytes by
`JPoints.Fast.copyRepeated` write it.

## Main statements

* `JPoints.Fast.admits_primeData`: the tables of a prime decide `JPoints.refAdmits12`.
* `JPoints.Fast.refAdmits12_eq_false_of_dead0`: a prime whose table `t0` is empty admits no class
  `(a, b, c)` with `p ∣ a` and `p ∤ b`.
* `JPoints.Fast.getElem!_tab_conicPrime_bne_zero`: the table of the conic pass modulo a prime.
* `JPoints.Fast.getLsbD_getElem!_longTable`: the bits of the long table.

## Implementation notes

The lemmas on byte arrays and folds that Lean core lacks are in `JPoints.Proof.Containers`
(`ByteArray.getElem!_foldl_set!`, `ByteArray.getElem!_natFold_set!`,
`ByteArray.foldl_eq_foldl_data`, `ByteArray.getElem!_copySlice`,
`ByteArray.size_copySlice_of_le_size`, `List.foldl_ite_add_one_eq_add_countP`); Horner's rule modulo
`p`, which Mathlib lacks, is stated here (`Nat.foldr_range_mod_eq_sum_mod`). A byte of a `ByteArray`
is read by `getElem!` in the lemmas (`ByteArray.get!_eq_getElem!`), whose lemmas core has. The
tables hold values below `p < 256`, so that their bytes are exact. The residues of the fast tables
are natural numbers where those of the references are integers; the references reduce them by `%`,
so that they are nonnegative and the casts agree.
-/

@[expose] public section

/-! ### Horner's rule -/

/-- **Horner's rule** modulo `p`: the steps `s ↦ (g k + x s) mod p` for `k = n - 1, …, 0`, from
`0`, give `∑ g k xᵏ` modulo `p`. -/
theorem Nat.foldr_range_mod_eq_sum_mod (p x : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldr (fun k s ↦ (g k + x * s) % p) 0 =
      (∑ k ∈ Finset.range n, g k * x ^ k) % p := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, ih fun k ↦ g (k + 1),
      Finset.sum_range_succ', pow_zero, mul_one, add_comm (g 0), Finset.sum_congr rfl
        fun k _ ↦ (by ring : g (k + 1) * x ^ (k + 1) = x * (g (k + 1) * x ^ k)), ← Finset.mul_sum,
      Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

namespace JPoints.Fast

/-! ### Arrays of zeros -/

private theorem getElem!_zeroBytes {n : ℕ} (h : n ≤ 2 ^ 64) (j : ℕ) : (zeroBytes n)[j]! = 0 := by
  rw [zeroBytes_eq h, ByteArray.getElem!_mk]
  exact Array.getElem!_replicate_default n j

private theorem getElem!_eq_zero_of_countOnes_eq_zero {t : ByteArray} (h : countOnes t = 0)
    (j : ℕ) :
    t[j]! = 0 := by
  rw [countOnes, ByteArray.foldl_eq_foldl_data, ← Array.foldl_toList,
    List.foldl_ite_add_one_eq_add_countP (· == 0), zero_add, List.countP_eq_zero] at h
  by_cases hj : j < t.size
  · rw [getElem!_pos t j hj, ByteArray.getElem_eq_getElem_data]
    simpa using h _ (Array.getElem_mem_toList (xs := t.data) hj)
  · rw [getElem!_neg t j hj]
    rfl

/-! ### The tables of the residues -/

private theorem toNat_getElem!_sqrtTable {p x : ℕ} (hp : p < 256) (hx : x < p) :
    ((sqrtTable p)[x]!).toNat = refSquareRoot p x := by
  rw [sqrtTable, ByteArray.getElem!_foldl_set! (List.range p) (fun y ↦ y % 2 = 0)
    (fun y ↦ y * y % p) (fun y ↦ y.toUInt8) (by simpa using hx), ByteArray.getElem!_mk,
    getElem!_pos _ x (by simpa using hx), Array.getElem_replicate,
    List.getLastD_map, Nat.toUInt8_eq, List.filter_congr fun y _ ↦
      (by simp [Bool.beq_eq_decide_eq] :
        decide (y % 2 = 0 ∧ y * y % p = x) = (y % 2 == 0 && y * y % p == x))]
  exact UInt8.toNat_ofNat_of_lt' ((refSquareRoot_le p x).trans_lt hp)

private theorem isSq_sqrtTable {p : ℕ} (hp0 : 0 < p) (hp : p < 256) (x : ℕ) :
    isSq (sqrtTable p) p x = refIsSquare p x := by
  rw [isSq, ByteArray.get!_eq_getElem!, toNat_getElem!_sqrtTable hp (Nat.mod_lt _ hp0),
    refIsSquare, Int.toNat_natCast_emod]

private theorem toNat_getElem!_invTable {p a : ℕ} (hp : p < 256) (ha : a < p) :
    ((invTable p)[a]!).toNat = refInverse p a := by
  rw [invTable, ByteArray.getElem!_mk, getElem!_pos _ a (by simpa using ha), Array.getElem_map,
    Array.getElem_range, Nat.toUInt8_eq,
    UInt8.toNat_ofNat_of_lt' ((Nat.mod_lt _ (by lia)).trans hp), refInverse]

private theorem getElem!_coeffsMod (cs : List ℤ) (p : ℕ) {k : ℕ} (hk : k < 7) :
    (coeffsMod cs p)[k]! = (cs.getD k 0 % p).toNat := by
  rw [coeffsMod, List.getElem!_toArray_map_range hk]

/-! ### The values of the curve -/

private theorem natCast_evalMod_coeffsMod (cs : List ℤ) {p : ℕ} (hp0 : 0 < p) (x : ℕ) :
    (evalMod (coeffsMod cs p) p x : ℤ) = sexticForm (cs.getD · 0) x 1 % p := by
  have h (k : ℕ) (hk : k ∈ Finset.range 7) :
      ((coeffsMod cs p)[k]! : ℤ) * x ^ k % p = cs.getD k 0 * x ^ k * 1 ^ (6 - k) % p := by
    rw [getElem!_coeffsMod cs p (Finset.mem_range.1 hk),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by lia)), one_pow, mul_one, Int.mul_emod,
      Int.emod_emod_of_dvd _ dvd_rfl, ← Int.mul_emod]
  rw [evalMod, Nat.foldr_range_mod_eq_sum_mod, sexticForm]
  push_cast
  rw [Finset.sum_int_mod, Finset.sum_congr rfl h, ← Finset.sum_int_mod]

/-- `JPoints.Fast.remLoop` counts down in natural numbers what a fold of the same steps over the
integers counts up. -/
private theorem map_natCast_remLoop (cm : Array ℕ) (b : ℕ) {p c : ℕ} (hc : c ≤ p) (F : ℕ → ℤ)
    (N : ℕ) (hF : ∀ n < N, (cm[n]! : ℤ) = F n) (s₁ s₂ : ℕ) :
    (remLoop cm p b c N s₁ s₂).map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ) =
      (List.range N).foldl (fun (s : ℤ × ℤ) i ↦
        ((s.1 * b + s.2) % p, (F (N - 1 - i) + ((p : ℤ) - c) * s.1) % p)) ((s₁ : ℤ), (s₂ : ℤ)) := by
  induction N generalizing s₁ s₂ with
  | zero => rfl
  | succ N ih =>
    rw [remLoop, ih (fun n hn ↦ hF n (by lia)), List.range_succ_eq_map, List.foldl_cons,
      List.foldl_map]
    congr 1
    · funext s i
      congr 3
      lia
    · push_cast [hF N (by lia), Nat.cast_sub hc]
      rfl

private theorem map_natCast_remLoop_coeffsMod (cs : List ℤ) {deg p : ℕ} (hdeg : deg ≤ 6)
    (hp0 : 0 < p) (b : ℕ) {c : ℕ} (hc : c ≤ p) :
    (remLoop (coeffsMod cs p) p b c (deg - 1) (coeffsMod cs p)[deg]!
        (coeffsMod cs p)[deg - 1]!).map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ) =
      refRemainder cs deg p b c := by
  have h (k : ℕ) (hk : k < 7) : ((coeffsMod cs p)[k]! : ℤ) = cs.getD k 0 % p := by
    rw [getElem!_coeffsMod cs p hk, Int.toNat_of_nonneg (Int.emod_nonneg _ (by lia))]
  rw [map_natCast_remLoop _ b hc (fun n ↦ cs.getD n 0 % p) (deg - 1) (fun n hn ↦ h n (by lia)),
    h deg (by lia), h (deg - 1) (by lia), refRemainder]
  congr 1

private theorem pointOnJ_eq_refPointOnJ (cs : List ℤ) {deg p : ℕ} (hdeg : deg ≤ 6) (hp0 : 0 < p)
    (hp : p < 256) (b : ℕ) {c : ℕ} (hc : c ≤ p) :
    pointOnJ (coeffsMod cs p) (sqrtTable p) deg p b c = refPointOnJ cs deg p b c := by
  rw [pointOnJ, refPointOnJ, ← map_natCast_remLoop_coeffsMod cs hdeg hp0 b hc]
  generalize remLoop _ _ _ _ _ _ _ = s
  obtain ⟨s₁, s₂⟩ := s
  simp only [Prod.map, ByteArray.get!_eq_getElem!, toNat_getElem!_sqrtTable hp (Nat.mod_lt _ hp0),
    isSq_sqrtTable hp0 hp]
  have ht := refSquareRoot_le p ((s₂ * s₂ + b * s₁ % p * s₂ + c * s₁ % p * s₁) % p)
  push_cast [Nat.cast_sub ht]
  rw [show ((s₂ : ℤ) * s₂ + b * s₁ % p * s₂ + c * s₁ % p * s₁) % p =
    ((s₂ * s₂ + b * s₁ % p * s₂ + c * s₁ % p * s₁) % p : ℕ) by norm_cast, Int.toNat_natCast]

private theorem isPointOnJ_eq_refIsPointOnJ (cs : List ℤ) {deg p : ℕ} (hdeg : deg ≤ 6) (hp0 : 0 < p)
    (hp : p < 256) (b : ℕ) {c : ℕ} (hc : c ≤ p) :
    isPointOnJ (coeffsMod cs p) (sqrtTable p) deg p b c = refIsPointOnJ cs deg p b c := by
  rw [isPointOnJ, refIsPointOnJ, pointOnJ_eq_refPointOnJ cs hdeg hp0 hp b hc]

/-! ### The tables of a prime -/

private theorem t1_primeData (cs : List ℤ) (deg p : ℕ) :
    (primeData cs deg p).t1 = Nat.fold (p * p) (fun i _ t ↦
      if isPointOnJ (coeffsMod cs p) (sqrtTable p) deg p (i / p) (i % p) then t.set! i 1 else t)
      (zeroBytes (p * p)) :=
  rfl

private theorem t0_primeData (cs : List ℤ) (deg p : ℕ) :
    (primeData cs deg p).t0 = Nat.fold p (fun c _ t ↦
      if isSq (sqrtTable p) p (coeffsMod cs p)[6]! &&
          isSq (sqrtTable p) p (evalMod (coeffsMod cs p) p c) then t.set! c 1 else t)
      (zeroBytes p) :=
  rfl

private theorem getElem!_t1_primeData_bne_zero (cs : List ℤ) {deg p : ℕ} (hdeg : deg ≤ 6)
    (hp : p < 256) {b c : ℕ} (hb : b < p) (hc : c < p) :
    ((primeData cs deg p).t1[b * p + c]! != 0) = refIsPointOnJ cs deg p b c := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hb
  have hpp : p * p ≤ 2 ^ 64 := (Nat.mul_le_mul hp.le hp.le).trans (by norm_num)
  have hbc : c + b * p < p * p := by lia [Nat.mul_add_lt_mul_of_lt hb le_rfl hc]
  rw [t1_primeData, add_comm (b * p) c,
    ByteArray.getElem!_natFold_set! _ _ _ (by rwa [size_zeroBytes hpp]),
    getElem!_zeroBytes hpp, Nat.add_mul_div_right _ _ hp0, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, zero_add,
    isPointOnJ_eq_refIsPointOnJ cs hdeg hp0 hp b hc.le]
  by_cases h : refIsPointOnJ cs deg p b c <;> simp [h, hbc]

private theorem getElem!_t0_primeData_bne_zero (cs : List ℤ) (deg : ℕ) {p : ℕ} (hp : p < 256)
    {x : ℕ} (hx : x < p) :
    ((primeData cs deg p).t0[x]! != 0) = (refHasInfinity cs p && refIsFSquare cs p x) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hx
  rw [t0_primeData, ByteArray.getElem!_natFold_set! _ _ _ (by rwa [size_zeroBytes (by lia)]),
    getElem!_zeroBytes (by lia), isSq_sqrtTable hp0 hp, isSq_sqrtTable hp0 hp,
    natCast_evalMod_coeffsMod cs hp0, refIsSquare_emod, getElem!_coeffsMod cs p (by lia),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by lia)), refIsSquare_emod, ← refHasInfinity,
    ← refIsFSquare]
  by_cases h : (refHasInfinity cs p && refIsFSquare cs p x) <;> simp [h, hx]

theorem pos_of_mem_oddPrimes {p : ℕ} (hp : p ∈ oddPrimes) : 0 < p :=
  (by decide : ∀ p ∈ oddPrimes, 0 < p) p hp

theorem lt_of_mem_oddPrimes {p : ℕ} (hp : p ∈ oddPrimes) : p < 256 :=
  (by decide : ∀ p ∈ oddPrimes, p < 256) p hp

theorem prime_of_mem_oddPrimes {p : ℕ} (hp : p ∈ oddPrimes) : p.Prime :=
  (by decide +kernel : ∀ p ∈ oddPrimes, p.Prime) p hp

theorem ne_two_of_mem_oddPrimes {p : ℕ} (hp : p ∈ oddPrimes) : p ≠ 2 :=
  (by decide : ∀ p ∈ oddPrimes, p ≠ 2) p hp

theorem nodup_oddPrimes : oddPrimes.Nodup := by decide

private theorem primeData_p (cs : List ℤ) (deg p : ℕ) : (primeData cs deg p).p = p := rfl

private theorem primeData_inv (cs : List ℤ) (deg p : ℕ) :
    (primeData cs deg p).inv = invTable p :=
  rfl

/-- The tables of the fast search modulo an odd prime decide the test of the first two stages of
the sieve, `JPoints.refAdmits12`. -/
theorem admits_primeData (cs : List ℤ) {deg : ℕ} (hdeg : deg ≤ 6) {p : ℕ} (hp : p ∈ oddPrimes)
    (a b c : ℤ) : (primeData cs deg p).admits a b c = refAdmits12 cs deg p a b c := by
  have hp0 := pos_of_mem_oddPrimes hp
  have hp256 := lt_of_mem_oddPrimes hp
  simp only [PrimeData.admits, PrimeData.classAdmits, refAdmits12, primeData_p, primeData_inv,
    ByteArray.get!_eq_getElem!]
  split_ifs
  · rw [toNat_getElem!_invTable hp256 (Int.toNat_emod_lt b hp0),
      getElem!_t0_primeData_bne_zero cs deg hp256 (Nat.mod_lt _ hp0)]
  · rw [toNat_getElem!_invTable hp256 (Int.toNat_emod_lt a hp0),
      getElem!_t1_primeData_bne_zero cs hdeg hp256 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)]

/-- A prime whose table of the classes `(0, 1, c)` is empty admits no class `(a, b, c)` with
`p ∣ a` and `p ∤ b`. -/
theorem refAdmits12_eq_false_of_dead0 (cs : List ℤ) {deg : ℕ} (hdeg : deg ≤ 6) {p : ℕ}
    (hp : p ∈ oddPrimes) (h : (primeData cs deg p).dead0 = true) {a b : ℤ} (ha : (p : ℤ) ∣ a)
    (hb : ¬(p : ℤ) ∣ b) (c : ℤ) : refAdmits12 cs deg p a b c = false := by
  have ht (j : ℕ) : (primeData cs deg p).t0[j]! = 0 :=
    getElem!_eq_zero_of_countOnes_eq_zero (beq_iff_eq.1 h) j
  have hp0 : (p : ℤ) ≠ 0 := mod_cast (pos_of_mem_oddPrimes hp).ne'
  have hb' : (b % p).toNat ≠ 0 := fun h0 ↦
    hb (Int.dvd_of_emod_eq_zero (by lia [Int.emod_nonneg b hp0]))
  rw [← admits_primeData cs hdeg hp]
  simp [PrimeData.admits, PrimeData.classAdmits, primeData_p, Int.emod_eq_zero_of_dvd ha, hb',
    ByteArray.get!_eq_getElem!, ht]

/-! ### The tables of the conic -/

private theorem getElem!_squareValues_bne_zero (cs : List ℤ) {p : ℕ} (hp : p < 256) {u : ℕ}
    (hu : u < p) :
    ((squareValues (coeffsMod cs p) (sqrtTable p) p)[u]! != 0) = refIsFSquare cs p u := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hu
  rw [squareValues, ByteArray.getElem!_natFold_set! _ _ _ (by rwa [size_zeroBytes (by lia)]),
    getElem!_zeroBytes (by lia), isSq_sqrtTable hp0 hp, natCast_evalMod_coeffsMod cs hp0,
    refIsSquare_emod, ← refIsFSquare]
  by_cases h : refIsFSquare cs p u <;> simp [h, hu]

private theorem getElem!_conicTable_bne_zero {p : ℕ} (hp : p < 256) (hasInf : Bool)
    (fsq inv : ByteArray) {i j : ℕ} (hi : i < p) (hj : j < p) :
    ((conicTable p hasInf fsq inv)[i * p + j]! != 0) =
      if i = 0 then hasInf else fsq[j * (inv[i]!).toNat % p]! != 0 := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hi
  have hpp : p * p ≤ 2 ^ 64 := (Nat.mul_le_mul hp.le hp.le).trans (by norm_num)
  have hk : j + i * p < p * p := by lia [Nat.mul_add_lt_mul_of_lt hi le_rfl hj]
  rw [conicTable, add_comm (i * p) j,
    ByteArray.getElem!_natFold_set! _ _ _ (by rwa [size_zeroBytes hpp]),
    getElem!_zeroBytes hpp, Nat.add_mul_div_right _ _ hp0, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, zero_add]
  split_ifs <;> simp_all [ByteArray.get!_eq_getElem!]

private theorem tab_conicPrime (cs : List ℤ) (p : ℕ) :
    (conicPrime cs p).tab = conicTable p (conicPrime cs p).hasInf
      (squareValues (coeffsMod cs p) (sqrtTable p) p) (invTable p) :=
  rfl

theorem p_conicPrime (cs : List ℤ) (p : ℕ) : (conicPrime cs p).p = p := rfl

theorem hasInf_conicPrime (cs : List ℤ) {p : ℕ} (hp0 : 0 < p) (hp : p < 256) :
    (conicPrime cs p).hasInf = refHasInfinity cs p := by
  rw [conicPrime, isSq_sqrtTable hp0 hp, getElem!_coeffsMod cs p (by lia),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by lia)), refIsSquare_emod, refHasInfinity]

/-- The byte of the classes `i` of `s` and `j` of `t` modulo `p` in the table of
`JPoints.Fast.conicPrime`: for `p ∣ s` whether the curve has points at infinity modulo `p`,
otherwise whether `f(t / s)` is a square modulo `p`, with the inverse of `JPoints.refInverse`. -/
theorem getElem!_tab_conicPrime_bne_zero (cs : List ℤ) {p : ℕ} (hp : p < 256) {i j : ℕ}
    (hi : i < p) (hj : j < p) :
    ((conicPrime cs p).tab[i * p + j]! != 0) =
      if i = 0 then refHasInfinity cs p else refIsFSquare cs p (j * refInverse p i % p) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hi
  rw [tab_conicPrime, getElem!_conicTable_bne_zero hp _ _ _ hi hj, hasInf_conicPrime cs hp0 hp,
    toNat_getElem!_invTable hp hi, getElem!_squareValues_bne_zero cs hp (Nat.mod_lt _ hp0)]

/-! ### The long table of the word primes -/

/-- The index `col < p` stepped by `s < p` modulo `p`, as `JPoints.Fast.patternLoop` steps it. -/
private theorem toNat_ite_add_lt {p s col : USize} (hs : s.toNat < p.toNat) (hp : p.toNat ≤ 64)
    (hcol : col.toNat < p.toNat) :
    (if col + s < p then col + s else col + s - p).toNat = (col.toNat + s.toNat) % p.toNat := by
  have h := USize.toNat_add_of_lt (x := col) (y := s) (by lia)
  rw [Nat.mod_eq_ite_of_lt_two_mul (by lia)]
  split_ifs with h1 h2 h2
  · lia [USize.lt_iff_toNat_lt.1 h1]
  · exact h
  · rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by lia)), h]
  · exact absurd (USize.lt_iff_toNat_lt.2 (by lia)) h1

private theorem getLsbD_patternLoop (t : ByteArray) {p s row : USize} (hs : s.toNat < p.toNat)
    (hp : p.toNat ≤ 64) (hrow : row.toNat + p.toNat < 2 ^ 32) {c col : USize}
    (hcol : col.toNat = c.toNat * s.toNat % p.toNat) (w : UInt64) (k : ℕ) :
    (patternLoop t p s row c col w).toBitVec.getLsbD k =
      (w.toBitVec.getLsbD k ||
        decide (c.toNat ≤ k ∧ k < p.toNat) && t[row.toNat + k * s.toNat % p.toNat]! != 0) := by
  fun_induction patternLoop t p s row c col w with
  | case1 c col w hc ih =>
    have hc' := USize.lt_iff_toNat_lt.1 hc
    have hc1 := USize.toNat_add_one_of_lt hc
    have hcp : col.toNat < p.toNat := hcol ▸ Nat.mod_lt _ (by lia)
    simp only [dite_eq_ite] at ih
    rw [ih (by rw [toNat_ite_add_lt hs hp hcp, hcol, hc1, Nat.mod_add_mod, Nat.succ_mul]),
      UInt64.getLsbD_or_toUInt64_shiftLeft _ _ (by rw [USize.toNat_toUInt64]; lia), rd8_eq_getElem!,
      USize.toNat_add_of_lt (by lia), hcol, USize.toNat_toUInt64, hc1]
    grind
  | case2 c col w hc =>
    have hc' : p.toNat ≤ c.toNat := Nat.not_lt.1 fun h ↦ hc (USize.lt_iff_toNat_lt.2 h)
    simp [show ¬(c.toNat ≤ k ∧ k < p.toNat) by lia]

private theorem getLsbD_classPattern (d : PrimeData) (hp0 : 0 < d.p) (hp : d.p < 64) (a b c : ℕ) :
    (classPattern d a b).toBitVec.getLsbD c = (decide (c < d.p) && d.classAdmits a b c) := by
  have hpu : d.p.toUSize.toNat = d.p := USize.toNat_ofNat_of_lt_32 (by lia)
  have hmod (x : ℕ) : (x % d.p).toUSize.toNat = x % d.p :=
    USize.toNat_ofNat_of_lt_32 ((Nat.mod_lt x hp0).trans (by lia))
  have hs (x : ℕ) : (x % d.p).toUSize.toNat < d.p.toUSize.toNat := by
    rw [hmod, hpu]
    exact Nat.mod_lt _ hp0
  simp only [classPattern, PrimeData.classAdmits, ByteArray.get!_eq_getElem!]
  split_ifs with ha hb
  · rw [UInt64.getLsbD_toBitVec, Nat.toUInt64_eq, UInt64.toNat_one_shiftLeft_sub_one hp,
      Nat.testBit_two_pow_sub_one]
    simp [hb]
  · rw [getLsbD_patternLoop _ (hs _) (by lia) (by simp [hpu]; lia) (by simp)]
    simp [hpu, hmod, beq_eq_false_iff_ne.2 hb]
  · have h1 := Nat.mul_le_mul_right d.p (Nat.mod_lt (b * ((d.inv[a]!).toNat % d.p)) hp0)
    have h2 := Nat.mul_lt_mul'' hp hp
    have hrow : (b * ((d.inv[a]!).toNat % d.p) % d.p * d.p).toUSize.toNat =
        b * (d.inv[a]!).toNat % d.p * d.p := by
      rw [USize.toNat_ofNat_of_lt_32 (by lia), Nat.mul_mod_mod]
    rw [getLsbD_patternLoop _ (hs _) (by lia) (by rw [hrow, hpu]; lia) (by simp), hrow]
    simp [hpu, hmod]

private theorem toNat_classPattern_lt (d : PrimeData) (hp0 : 0 < d.p) (hp : d.p < 64) (a b : ℕ) :
    (classPattern d a b).toNat < 2 ^ d.p :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [← UInt64.getLsbD_toBitVec, getLsbD_classPattern d hp0 hp]
    simp only [Bool.and_eq_false_imp, decide_eq_true_eq]
    lia

/-- The byte `y` of the class block of the pattern `pat` modulo `p`: the byte `y mod 8` of the
pattern word of the phase `64 (y / 8) mod p`. -/
private def blockByte (pat : UInt64) (p y : ℕ) : UInt8 :=
  (patternWord pat (combWord p) p (64 * (y / 8) % p) >>> (8 * (y % 8)).toUInt64).toUInt8

/-- The bit `i < 8` of the byte `y` of a class block is the bit `(8 y + i) mod p` of the pattern. -/
private theorem getLsbD_blockByte {pat : UInt64} {p : ℕ} (hpat : pat.toNat < 2 ^ p) (hp0 : 0 < p)
    (hp : p < 64) (y : ℕ) {i : ℕ} (hi : i < 8) :
    (blockByte pat p y).toBitVec.getLsbD i = pat.toBitVec.getLsbD ((8 * y + i) % p) := by
  rw [blockByte, UInt64.getLsbD_toUInt8_shiftRight _ (Nat.mod_lt _ (by lia)) hi,
    getLsbD_patternWord hpat hp0 hp (Nat.mod_lt _ hp0) (by lia), Nat.mod_add_mod]
  congr 2
  lia

/-- The bytes of a class block repeat with the period `p`, as its bits do. -/
private theorem blockByte_mod {pat : UInt64} {p : ℕ} (hpat : pat.toNat < 2 ^ p) (hp0 : 0 < p)
    (hp : p < 64) {ℓ : ℕ} (hℓ : p ∣ ℓ) (y : ℕ) : blockByte pat p (y % ℓ) = blockByte pat p y :=
  UInt8.toBitVec_inj.1 <| BitVec.eq_of_getLsbD_eq fun i hi ↦ by
    rw [getLsbD_blockByte hpat hp0 hp _ hi, getLsbD_blockByte hpat hp0 hp _ hi, Nat.add_mod,
      Nat.mul_mod, Nat.mod_mod_of_dvd y hℓ, ← Nat.mul_mod, ← Nat.add_mod]

/-- The class block of the pattern `pat` written from the byte `o` as
`JPoints.Fast.classBlocksLoop` writes it: its first `nw` words in the scratch array `sc`, their
first `ℓ` bytes repeated to `ℓ₂` bytes in the scratch array `sc₂`, and these repeated to the `n`
bytes of the block. -/
private theorem getElem!_copyRepeated_classWords {pat : UInt64} {p : ℕ} (hpat : pat.toNat < 2 ^ p)
    (hp0 : 0 < p) (hp : p < 64) {nw : USize} {ℓ ℓ₂ : ℕ} (hpℓ : p ∣ ℓ) (hℓ : 0 < ℓ)
    (hℓnw : ℓ ≤ 8 * nw.toNat) (hℓ₂ : ℓ ∣ ℓ₂) (hℓ₂0 : 0 < ℓ₂) {sc sc₂ tab : ByteArray}
    (hsc : 8 * nw.toNat ≤ sc.size) (hsc32 : sc.size < 2 ^ 32) (hsc₂ : ℓ₂ ≤ sc₂.size) {o n : ℕ}
    (htab : o ≤ tab.size) (x : ℕ) :
    (copyRepeated (copyRepeated (classWords pat (combWord p) p (64 % p) 0 nw 0 0 sc) ℓ 0 ℓ₂ sc₂)
      ℓ₂ o n tab)[x]! = if o ≤ x ∧ x < o + n then blockByte pat p (x - o) else tab[x]! := by
  rw [getElem!_copyRepeated hℓ₂0 (by rw [size_copyRepeated (by simpa)]; exact hsc₂) htab]
  split_ifs with hx
  · rw [getElem!_copyRepeated hℓ (by rw [size_classWords]; lia) (Nat.zero_le _),
      ite_eq_left ⟨Nat.zero_le _, by simpa using Nat.mod_lt _ hℓ₂0⟩, Nat.sub_zero,
      Nat.mod_mod_of_dvd _ hℓ₂, getElem!_classWords _ _ (by simp) (by simpa using hsc) hsc32,
      ite_eq_left ⟨by simp, by simpa using (Nat.mod_lt _ hℓ).trans_le hℓnw⟩]
    simpa [blockByte] using blockByte_mod hpat hp0 hp hpℓ (x - o)
  · rfl

/-- The byte `y` of the class blocks of the word prime `d.p` for chunks of `L` words
(`JPoints.Fast.classBlocks`): the byte `y mod s` of the class block `y / s`, `s = 8 (p + L)`. -/
private def classBlockByte (d : PrimeData) (L y : ℕ) : UInt8 :=
  blockByte (classPattern d (y / (8 * (d.p + L)) / d.p) (y / (8 * (d.p + L)) % d.p)) d.p
    (y % (8 * (d.p + L)))

private theorem classBlockByte_mul_add (d : PrimeData) (L : ℕ) {m r : ℕ} (hr : r < 8 * (d.p + L)) :
    classBlockByte d L (m * (8 * (d.p + L)) + r) =
      blockByte (classPattern d (m / d.p) (m % d.p)) d.p r := by
  have hs : 0 < 8 * (d.p + L) := by lia
  rw [classBlockByte, Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem size_classBlocksLoop (d : PrimeData) (comb : UInt64) (nw : USize) (ℓ : ℕ)
    {ℓ₂ : ℕ} (hℓ₂ : 0 < ℓ₂) {stride base n ci : ℕ} (sc : ByteArray) {sc₂ tab : ByteArray}
    (hsc₂ : ℓ₂ ≤ sc₂.size) (h : base + ci * stride ≤ tab.size) :
    (classBlocksLoop d comb nw ℓ ℓ₂ stride base n ci sc sc₂ tab).size =
      max tab.size (base + n * stride) := by
  fun_induction classBlocksLoop d comb nw ℓ ℓ₂ stride base n ci sc sc₂ tab with
  | case1 ci sc sc₂ tab hci p sc' sc₂' ih =>
    have hs₂ : ℓ₂ ≤ sc₂'.size := by rwa [size_copyRepeated (by simpa)]
    rw [ih hs₂ (by rw [size_copyRepeated_of_le_size hℓ₂ hs₂ h]; lia [Nat.succ_mul ci stride]),
      size_copyRepeated_of_le_size hℓ₂ hs₂ h]
    lia [Nat.succ_mul ci stride, Nat.mul_le_mul_right stride hci]
  | case2 ci sc sc₂ tab hci => lia [Nat.mul_le_mul_right stride (Nat.not_lt.1 hci)]

private theorem getElem!_classBlocksLoop_of_lt (d : PrimeData) (comb : UInt64) (nw : USize)
    (ℓ : ℕ) {ℓ₂ : ℕ} (hℓ₂ : 0 < ℓ₂) {stride base n ci : ℕ} (sc : ByteArray) {sc₂ tab : ByteArray}
    (hsc₂ : ℓ₂ ≤ sc₂.size) (h : base + ci * stride ≤ tab.size) {x : ℕ}
    (hx : x < base + ci * stride) :
    (classBlocksLoop d comb nw ℓ ℓ₂ stride base n ci sc sc₂ tab)[x]! = tab[x]! := by
  fun_induction classBlocksLoop d comb nw ℓ ℓ₂ stride base n ci sc sc₂ tab with
  | case1 ci sc sc₂ tab hci p sc' sc₂' ih =>
    have hs₂ : ℓ₂ ≤ sc₂'.size := by rwa [size_copyRepeated (by simpa)]
    rw [ih hs₂ (by rw [size_copyRepeated_of_le_size hℓ₂ hs₂ h]; lia [Nat.succ_mul ci stride])
      (by lia [Nat.succ_mul ci stride]), getElem!_copyRepeated hℓ₂ hs₂ h, ite_eq_right (by lia)]
  | case2 => rfl

private theorem getElem!_classBlocksLoop (d : PrimeData) (hp0 : 0 < d.p) (hp : d.p < 64)
    {nw : USize} {ℓ ℓ₂ : ℕ} (hpℓ : d.p ∣ ℓ) (hℓ : 0 < ℓ) (hℓnw : ℓ ≤ 8 * nw.toNat) (hℓ₂ : ℓ ∣ ℓ₂)
    (hℓ₂0 : 0 < ℓ₂) {L base n ci : ℕ} {sc sc₂ tab : ByteArray} (hsc : 8 * nw.toNat ≤ sc.size)
    (hsc32 : sc.size < 2 ^ 32) (hsc₂ : ℓ₂ ≤ sc₂.size)
    (htab : base + ci * (8 * (d.p + L)) ≤ tab.size) (x : ℕ) :
    (classBlocksLoop d (combWord d.p) nw ℓ ℓ₂ (8 * (d.p + L)) base n ci sc sc₂ tab)[x]! =
      if base + ci * (8 * (d.p + L)) ≤ x ∧ x < base + n * (8 * (d.p + L)) then
        classBlockByte d L (x - base)
      else tab[x]! := by
  fun_induction classBlocksLoop d (combWord d.p) nw ℓ ℓ₂ (8 * (d.p + L)) base n ci sc sc₂ tab with
  | case1 ci sc sc₂ tab hci p sc' sc₂' ih =>
    have := Nat.mul_le_mul_right (8 * (d.p + L)) hci
    have hs₂ : ℓ₂ ≤ sc₂'.size := by rwa [size_copyRepeated (by simpa)]
    rw [ih (by rw [size_classWords]; exact hsc) (by rwa [size_classWords]) hs₂
        (by rw [size_copyRepeated_of_le_size hℓ₂0 hs₂ htab]; lia [Nat.succ_mul ci (8 * (d.p + L))]),
      getElem!_copyRepeated_classWords (toNat_classPattern_lt d hp0 hp _ _) hp0 hp hpℓ hℓ hℓnw hℓ₂
        hℓ₂0 hsc hsc32 hsc₂ htab]
    split_ifs <;> first | rfl | lia |
      rw [show x - base = ci * (8 * (d.p + L)) + (x - (base + ci * (8 * (d.p + L)))) by lia,
        classBlockByte_mul_add d L (by lia)]
  | case2 ci sc sc₂ tab hci =>
    exact (ite_eq_right (by lia [Nat.mul_le_mul_right (8 * (d.p + L)) (Nat.not_lt.1 hci)])).symm

private theorem classBlocks_of_p_eq_zero {d : PrimeData} (h0 : d.p = 0) (L base : ℕ)
    (tab : ByteArray) : classBlocks d L base tab = tab := by
  rw [classBlocks, classBlocksLoop]
  simp [h0]

private theorem size_classBlocks (d : PrimeData) (L : ℕ) {base : ℕ} {tab : ByteArray}
    (hn : base ≤ tab.size) :
    (classBlocks d L base tab).size = max tab.size (base + blocksSize d.p L) := by
  rcases Nat.eq_zero_or_pos d.p with h0 | h0
  · rw [classBlocks_of_p_eq_zero h0, blocksSize, h0]
    lia
  · exact size_classBlocksLoop _ _ _ _ (Nat.mul_pos (Nat.mul_pos h0 (by lia)) (by lia)) _
      (by simp [ByteArray.size_mk]) (by simpa)

private theorem getElem!_classBlocks_of_lt (d : PrimeData) (L : ℕ) {base : ℕ} {tab : ByteArray}
    (hn : base ≤ tab.size) {x : ℕ} (hx : x < base) : (classBlocks d L base tab)[x]! = tab[x]! := by
  rcases Nat.eq_zero_or_pos d.p with h0 | h0
  · rw [classBlocks_of_p_eq_zero h0]
  · exact getElem!_classBlocksLoop_of_lt _ _ _ _ (Nat.mul_pos (Nat.mul_pos h0 (by lia)) (by lia))
      _ (by simp [ByteArray.size_mk]) (by simpa) (by simpa)

private theorem getElem!_classBlocks (d : PrimeData) (hp0 : 0 < d.p) (hp : d.p < 64)
    {L base : ℕ} {tab : ByteArray} (hn : base ≤ tab.size) (x : ℕ) :
    (classBlocks d L base tab)[x]! =
      if base ≤ x ∧ x < base + blocksSize d.p L then classBlockByte d L (x - base)
      else tab[x]! := by
  have h64 : 1 ≤ 64 / d.p := Nat.div_pos hp.le hp0
  have hℓ0 : 0 < d.p * (64 / d.p) := Nat.mul_pos hp0 h64
  have hℓ := Nat.mul_div_le 64 d.p
  have h256 : 1 ≤ 256 / (d.p * (64 / d.p)) := Nat.div_pos (by lia) hℓ0
  have hnw : ((d.p * (64 / d.p) + 7) / 8).toUSize.toNat = (d.p * (64 / d.p) + 7) / 8 :=
    USize.toNat_ofNat_of_lt_32 (by lia)
  have h512 := size_zeroBytes (n := 512) (by lia)
  rw [classBlocks]
  simp only [max_eq_right h64, max_eq_right h256]
  rw [getElem!_classBlocksLoop d hp0 hp (Dvd.intro _ rfl) hℓ0 (by rw [hnw]; lia) (Dvd.intro _ rfl)
    (Nat.mul_pos hℓ0 h256) (by rw [hnw, h512]; lia) (by rw [h512]; lia)
    (by simp [ByteArray.size_mk]) (by simpa) x,
    Nat.zero_mul, Nat.add_zero, blocksSize]

section LongTable

variable (L : ℕ)

private theorem size_foldl_classBlocks (ds : List PrimeData) {tab : ByteArray} {base : ℕ}
    (hn : base ≤ tab.size) :
    (ds.foldl (fun (tab, base) d ↦ (classBlocks d L base tab, base + blocksSize d.p L))
      (tab, base)).1.size = max tab.size (base + (ds.map fun d ↦ blocksSize d.p L).sum) := by
  induction ds generalizing tab base with
  | nil => simpa using hn
  | cons d ds ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (by rw [size_classBlocks d L hn]; lia), size_classBlocks d L hn]
    lia

variable {L}

private theorem getElem!_foldl_classBlocks_of_lt {ds : List PrimeData} {tab : ByteArray} {base : ℕ}
    (hn : base ≤ tab.size) {x : ℕ} (hx : x < base) :
    (ds.foldl (fun (tab, base) d ↦ (classBlocks d L base tab, base + blocksSize d.p L))
      (tab, base)).1[x]! = tab[x]! := by
  induction ds generalizing tab base with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih (by rw [size_classBlocks d L hn]; lia) (by lia),
      getElem!_classBlocks_of_lt d L hn hx]

private theorem getElem!_foldl_classBlocks {ds : List PrimeData} {tab : ByteArray} {base : ℕ}
    (hn : base ≤ tab.size) {k : ℕ} (hk : k < ds.length) (hp0 : 0 < ds[k].p) (hp : ds[k].p < 64)
    {y : ℕ} (hy : y < blocksSize ds[k].p L) :
    (ds.foldl (fun (tab, base) d ↦ (classBlocks d L base tab, base + blocksSize d.p L))
      (tab, base)).1[base + ((ds.take k).map fun d ↦ blocksSize d.p L).sum + y]! =
      classBlockByte ds[k] L y := by
  induction ds generalizing tab base k with
  | nil => simp at hk
  | cons d ds ih =>
    simp only [List.foldl_cons]
    cases k with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
        at hy hp0 hp ⊢
      rw [getElem!_foldl_classBlocks_of_lt (by rw [size_classBlocks d L hn]; lia) (by lia),
        getElem!_classBlocks d hp0 hp hn, ite_eq_left (by lia), Nat.add_sub_cancel_left]
    | succ k =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        at hy hp0 hp ⊢
      rw [← ih (tab := classBlocks d L base tab) (base := base + blocksSize d.p L)
        (by rw [size_classBlocks d L hn]; lia) (by simpa using hk) hp0 hp hy]
      congr 1
      lia

theorem size_longTable {ds : List PrimeData} :
    (longTable ds L).size = (ds.map fun d ↦ blocksSize d.p L).sum := by
  rw [longTable, size_foldl_classBlocks L ds (Nat.zero_le _), ByteArray.size_emptyWithCapacity,
    Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]

/-- The bit `kk` of the word `j < p + L` of the class block of `ci = a p + b`, `a, b < p`, of the
word prime `ds[k].p` in the long table is that of the class `(a, b, 64 j + kk)` modulo `p`. -/
theorem getLsbD_getElem!_longTable {ds : List PrimeData} {k : ℕ} (hk : k < ds.length)
    (hp : ds[k].p < 64) {ci j kk : ℕ} (hci : ci < ds[k].p * ds[k].p)
    (hj : j < ds[k].p + L) (hkk : kk < 64) :
    ((longTable ds L)[((ds.take k).map fun d ↦ blocksSize d.p L).sum +
        ci * (8 * (ds[k].p + L)) + 8 * j + kk / 8]!).toBitVec.getLsbD (kk % 8) =
      ds[k].classAdmits (ci / ds[k].p) (ci % ds[k].p) ((64 * j + kk) % ds[k].p) := by
  have hp0 : 0 < ds[k].p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hci)
  have hb : ci * (8 * (ds[k].p + L)) + (8 * j + kk / 8) < blocksSize ds[k].p L :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by lia) _)
      ((Nat.succ_mul ci _).symm.trans_le (Nat.mul_le_mul_right _ hci))
  rw [longTable, show ((ds.take k).map fun d ↦ blocksSize d.p L).sum +
      ci * (8 * (ds[k].p + L)) + 8 * j + kk / 8 =
        0 + ((ds.take k).map fun d ↦ blocksSize d.p L).sum +
          (ci * (8 * (ds[k].p + L)) + (8 * j + kk / 8)) by lia,
    getElem!_foldl_classBlocks (Nat.zero_le _) hk hp0 hp hb, classBlockByte_mul_add _ _ (by lia),
    getLsbD_blockByte (toNat_classPattern_lt _ hp0 hp _ _) hp0 hp _ (Nat.mod_lt _ (by lia)),
    getLsbD_classPattern _ hp0 hp, show 8 * (8 * j + kk / 8) + kk % 8 = 64 * j + kk by lia]
  simp [Nat.mod_lt _ hp0]

section WordPrimes

variable (L) (i₀ : ℤ) (H : ℕ)

private theorem size_foldl_wordPrime (ds : List PrimeData) (wps : Array WordPrime) (base : ℕ) :
    (ds.foldl (fun (wps, base) d ↦ (wps.push (wordPrime d L base i₀ H), base + blocksSize d.p L))
      (wps, base)).1.size = wps.size + ds.length := by
  induction ds generalizing wps base with
  | nil => rfl
  | cons d ds ih => simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]; lia

private theorem getElem?_foldl_wordPrime_of_lt (ds : List PrimeData) {wps : Array WordPrime}
    (base : ℕ) {i : ℕ} (hi : i < wps.size) :
    (ds.foldl (fun (wps, base) d ↦ (wps.push (wordPrime d L base i₀ H), base + blocksSize d.p L))
      (wps, base)).1[i]? = wps[i]? := by
  induction ds generalizing wps base with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by rw [Array.size_push]; lia), Array.getElem?_push_lt hi,
      Array.getElem?_eq_getElem hi]

private theorem getElem?_foldl_wordPrime (ds : List PrimeData) (wps : Array WordPrime) (base : ℕ)
    {k : ℕ} (hk : k < ds.length) :
    (ds.foldl (fun (wps, base) d ↦ (wps.push (wordPrime d L base i₀ H), base + blocksSize d.p L))
      (wps, base)).1[wps.size + k]? =
      some (wordPrime ds[k] L (base + ((ds.take k).map fun d ↦ blocksSize d.p L).sum) i₀ H) := by
  induction ds generalizing wps base k with
  | nil => simp at hk
  | cons d ds ih =>
    simp only [List.foldl_cons]
    cases k with
    | zero =>
      rw [Nat.add_zero, getElem?_foldl_wordPrime_of_lt _ _ _ _ _ (by rw [Array.size_push]; lia),
        Array.getElem?_push_size]
      simp
    | succ k =>
      rw [show wps.size + (k + 1) = (wps.push (wordPrime d L base i₀ H)).size + k by
        rw [Array.size_push]; lia, ih _ _ (by simpa using hk)]
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
        Nat.add_assoc]

theorem size_wordPrimes (ds : List PrimeData) : (wordPrimes ds L i₀ H).size = ds.length := by
  rw [wordPrimes, size_foldl_wordPrime, List.size_toArray, List.length_nil, Nat.zero_add]

variable {L i₀ H} in
theorem getElem_wordPrimes {ds : List PrimeData} {k : ℕ} (hk : k < (wordPrimes ds L i₀ H).size) :
    (wordPrimes ds L i₀ H)[k] = wordPrime (ds[k]'(by rwa [size_wordPrimes] at hk)) L
      ((ds.take k).map fun d ↦ blocksSize d.p L).sum i₀ H := by
  have h := getElem?_foldl_wordPrime L i₀ H ds #[] 0 (k := k) (by rwa [size_wordPrimes] at hk)
  rw [List.size_toArray, List.length_nil, Nat.zero_add, Nat.zero_add] at h
  exact Option.some_injective _ ((Array.getElem?_eq_getElem hk).symm.trans h)

end WordPrimes

end LongTable

end JPoints.Fast

end
