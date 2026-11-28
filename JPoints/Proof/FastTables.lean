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
(`JPoints.Fast.refAdmits12_eq_false_of_dead0`).

The long table of the word primes holds the class blocks of each prime one after the other
(`JPoints.Fast.longTable`). The bit `kk` of the word `j < p + L` of the class block of
`ci = a p + b` of the word prime `p = ds[k].p` says whether the class `(a, b, 64 j + kk)` modulo
`p` is admitted (`JPoints.Fast.getLsbD_getElem!_longTable`), and the word primes of
`JPoints.Fast.wordPrimes` hold the positions of their blocks (`JPoints.Fast.getElem_wordPrimes`).

## Main statements

* `JPoints.Fast.admits_primeData`: the tables of a prime decide `JPoints.refAdmits12`.
* `JPoints.Fast.refAdmits12_eq_false_of_dead0`: a prime whose table `t0` is empty admits no class
  `(a, b, c)` with `p ∣ a` and `p ∤ b`.
* `JPoints.Fast.getLsbD_getElem!_longTable`: the bits of the long table.

## Implementation notes

The lemmas on byte arrays and folds that Lean core lacks are in `JPoints.Proof.Containers`
(`ByteArray.getElem!_foldl_set!`, `ByteArray.getElem!_natFold_set!`,
`ByteArray.foldl_eq_foldl_data`, `List.foldl_ite_add_one_eq_add_countP`); Horner's rule modulo
`p`, which Mathlib lacks, is stated here (`Nat.foldr_range_mod_eq_sum_mod`). A byte of a
`ByteArray` is read by `getElem!` in the lemmas (`ByteArray.get!_eq_getElem!`), whose lemmas core
has. The tables hold values below `p < 256`, so that their bytes are exact. The residues of the
fast tables are natural numbers where those of the references are integers; the references reduce
them by `%`, so that they are nonnegative and the casts agree.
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

/-! ### The long table of the word primes -/

private theorem getLsbD_classPattern (d : PrimeData) (hp : d.p ≤ 64) (a b c : ℕ) :
    (classPattern d a b).toBitVec.getLsbD c = (decide (c < d.p) && d.classAdmits a b c) :=
  getLsbD_fold_or_one_shiftLeft (d.classAdmits a b) hp c

private theorem toNat_classPattern_lt (d : PrimeData) (hp : d.p ≤ 64) (a b : ℕ) :
    (classPattern d a b).toNat < 2 ^ d.p :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [← UInt64.getLsbD_toBitVec, getLsbD_classPattern d hp]
    simp only [Bool.and_eq_false_imp, decide_eq_true_eq]
    lia

/-- The byte `y` of the class blocks of the word prime `d.p` for chunks of `L` words
(`JPoints.Fast.classBlocks`): the byte `y mod 8` of the word `(y mod s) / 8` of the class block
`y / s`, `s = 8 (p + L)`, which is the pattern word of the class at the phase
`64 ((y mod s) / 8) mod p`. -/
private def classBlockByte (d : PrimeData) (L y : ℕ) : UInt8 :=
  (patternWord (classPattern d (y / (8 * (d.p + L)) / d.p) (y / (8 * (d.p + L)) % d.p))
    (combWord d.p) d.p (64 * (y % (8 * (d.p + L)) / 8) % d.p) >>> (8 * (y % 8)).toUInt64).toUInt8

private theorem size_fold_classWords (d : PrimeData) (L base m : ℕ) (tab : ByteArray) :
    (Nat.fold m (fun ci _ tab ↦
      classWords (classPattern d (ci / d.p) (ci % d.p)) (combWord d.p) d.p (64 % d.p)
        (base + ci * (8 * (d.p + L))).toUSize (d.p + L).toUSize 0 0 tab) tab).size = tab.size := by
  induction m with
  | zero => rw [Nat.fold_zero]
  | succ m ih => rw [Nat.fold_succ, size_classWords, ih]

private theorem classBlockByte_mul_add (d : PrimeData) (L : ℕ) {m r : ℕ} (hr : r < 8 * (d.p + L)) :
    classBlockByte d L (m * (8 * (d.p + L)) + r) =
      (patternWord (classPattern d (m / d.p) (m % d.p)) (combWord d.p) d.p (64 * (r / 8) % d.p) >>>
        (8 * (r % 8)).toUInt64).toUInt8 := by
  have hs : 0 < 8 * (d.p + L) := by lia
  rw [classBlockByte, Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.mul_left_comm m 8, Nat.add_mul_mod_self_left]

private theorem getElem!_fold_classWords (d : PrimeData) {L base m : ℕ} {tab : ByteArray}
    (hn : base + m * (8 * (d.p + L)) ≤ tab.size) (hsize : tab.size < 2 ^ 32) (x : ℕ) :
    (Nat.fold m (fun ci _ tab ↦
      classWords (classPattern d (ci / d.p) (ci % d.p)) (combWord d.p) d.p (64 % d.p)
        (base + ci * (8 * (d.p + L))).toUSize (d.p + L).toUSize 0 0 tab) tab)[x]! =
      if base ≤ x ∧ x < base + m * (8 * (d.p + L)) then classBlockByte d L (x - base)
      else tab[x]! := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ho : (base + m * (8 * (d.p + L))).toUSize.toNat = base + m * (8 * (d.p + L)) :=
      USize.toNat_ofNat_of_lt_32 (by lia)
    have hn' : (d.p + L).toUSize.toNat = d.p + L := USize.toNat_ofNat_of_lt_32 (by lia)
    rw [Nat.fold_succ, getElem!_classWords _ _ (by simp)
      (by rw [size_fold_classWords, ho, hn']; lia) (by rwa [size_fold_classWords]), ih (by lia),
      ho, hn', USize.toNat_zero]
    split_ifs <;> first | rfl | lia |
      rw [show x - base = m * (8 * (d.p + L)) + (x - (base + m * (8 * (d.p + L)))) by lia,
        classBlockByte_mul_add d L (by lia)]

private theorem getElem!_classBlocks (d : PrimeData) {L base : ℕ} {tab : ByteArray}
    (hn : base + blocksSize d.p L ≤ tab.size) (hsize : tab.size < 2 ^ 32) (x : ℕ) :
    (classBlocks d L base tab)[x]! =
      if base ≤ x ∧ x < base + blocksSize d.p L then classBlockByte d L (x - base)
      else tab[x]! :=
  getElem!_fold_classWords d hn hsize x

private theorem size_classBlocks (d : PrimeData) (L base : ℕ) (tab : ByteArray) :
    (classBlocks d L base tab).size = tab.size :=
  size_fold_classWords d L base _ tab

section LongTable

variable (L : ℕ)

private theorem size_foldl_classBlocks (ds : List PrimeData) (tab : ByteArray) (base : ℕ) :
    (ds.foldl (fun (tab, base) d ↦ (classBlocks d L base tab, base + blocksSize d.p L))
      (tab, base)).1.size = tab.size := by
  induction ds generalizing tab base with
  | nil => rfl
  | cons d ds ih => simp only [List.foldl_cons, ih, size_classBlocks]

variable {L}

private theorem getElem!_foldl_classBlocks_of_lt {ds : List PrimeData} {tab : ByteArray} {base : ℕ}
    (hn : base + (ds.map fun d ↦ blocksSize d.p L).sum ≤ tab.size) (hsize : tab.size < 2 ^ 32)
    {x : ℕ} (hx : x < base) :
    (ds.foldl (fun (tab, base) d ↦ (classBlocks d L base tab, base + blocksSize d.p L))
      (tab, base)).1[x]! = tab[x]! := by
  induction ds generalizing tab base with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons] at hn
    simp only [List.foldl_cons]
    rw [ih (by rw [size_classBlocks]; lia) (by rwa [size_classBlocks]) (by lia),
      getElem!_classBlocks d (by lia) hsize, ite_eq_right (by lia)]

private theorem getElem!_foldl_classBlocks {ds : List PrimeData} {tab : ByteArray} {base : ℕ}
    (hn : base + (ds.map fun d ↦ blocksSize d.p L).sum ≤ tab.size) (hsize : tab.size < 2 ^ 32)
    {k : ℕ} (hk : k < ds.length) {y : ℕ} (hy : y < blocksSize ds[k].p L) :
    (ds.foldl (fun (tab, base) d ↦ (classBlocks d L base tab, base + blocksSize d.p L))
      (tab, base)).1[base + ((ds.take k).map fun d ↦ blocksSize d.p L).sum + y]! =
      classBlockByte ds[k] L y := by
  induction ds generalizing tab base k with
  | nil => simp at hk
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons] at hn
    simp only [List.foldl_cons]
    cases k with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
        at hy ⊢
      rw [getElem!_foldl_classBlocks_of_lt (by rw [size_classBlocks]; lia)
        (by rwa [size_classBlocks]) (by lia), getElem!_classBlocks d (by lia) hsize,
        ite_eq_left (by lia), Nat.add_sub_cancel_left]
    | succ k =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ] at hy ⊢
      rw [← ih (tab := classBlocks d L base tab) (base := base + blocksSize d.p L)
        (by rw [size_classBlocks]; lia) (by rwa [size_classBlocks]) (by simpa using hk) hy]
      congr 1
      lia

private theorem foldl_add_blocksSize (ds : List PrimeData) :
    ds.foldl (fun n d ↦ n + blocksSize d.p L) 0 = (ds.map fun d ↦ blocksSize d.p L).sum := by
  rw [List.sum_eq_foldl, List.foldl_map]

theorem size_longTable {ds : List PrimeData} (h : (ds.map fun d ↦ blocksSize d.p L).sum ≤ 2 ^ 64) :
    (longTable ds L).size = (ds.map fun d ↦ blocksSize d.p L).sum := by
  rw [longTable, size_foldl_classBlocks, foldl_add_blocksSize, size_zeroBytes h]

/-- The bit `kk` of the word `j < p + L` of the class block of `ci = a p + b`, `a, b < p`, of the
word prime `ds[k].p` in the long table is that of the class `(a, b, 64 j + kk)` modulo `p`. -/
theorem getLsbD_getElem!_longTable {ds : List PrimeData}
    (hsize : (ds.map fun d ↦ blocksSize d.p L).sum < 2 ^ 32) {k : ℕ} (hk : k < ds.length)
    (hp : ds[k].p < 64) {ci j kk : ℕ} (hci : ci < ds[k].p * ds[k].p)
    (hj : j < ds[k].p + L) (hkk : kk < 64) :
    ((longTable ds L)[((ds.take k).map fun d ↦ blocksSize d.p L).sum +
        ci * (8 * (ds[k].p + L)) + 8 * j + kk / 8]!).toBitVec.getLsbD (kk % 8) =
      ds[k].classAdmits (ci / ds[k].p) (ci % ds[k].p) ((64 * j + kk) % ds[k].p) := by
  have hp0 : 0 < ds[k].p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hci)
  have hz := size_zeroBytes (n := (ds.map fun d ↦ blocksSize d.p L).sum) (by lia)
  have hb : ci * (8 * (ds[k].p + L)) + (8 * j + kk / 8) < blocksSize ds[k].p L :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by lia) _)
      ((Nat.succ_mul ci _).symm.trans_le (Nat.mul_le_mul_right _ hci))
  rw [longTable, foldl_add_blocksSize, show ((ds.take k).map fun d ↦ blocksSize d.p L).sum +
      ci * (8 * (ds[k].p + L)) + 8 * j + kk / 8 =
        0 + ((ds.take k).map fun d ↦ blocksSize d.p L).sum +
          (ci * (8 * (ds[k].p + L)) + (8 * j + kk / 8)) by lia,
    getElem!_foldl_classBlocks (by rw [hz]; lia) (by rw [hz]; exact hsize) hk hb,
    classBlockByte_mul_add _ _ (by lia), show (8 * j + kk / 8) / 8 = j by lia,
    show (8 * j + kk / 8) % 8 = kk / 8 by lia,
    UInt64.getLsbD_toUInt8_shiftRight _ (by lia) (by lia), show 8 * (kk / 8) + kk % 8 = kk by lia,
    getLsbD_patternWord (toNat_classPattern_lt _ (by lia) _ _) hp0 hp (Nat.mod_lt _ hp0) hkk,
    getLsbD_classPattern _ (by lia), Nat.mod_add_mod]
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
