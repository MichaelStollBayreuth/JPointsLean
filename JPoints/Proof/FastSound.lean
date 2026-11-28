/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Proof.FastRows
public import JPoints.Proof.TwoAdic

import JPoints.Mathlib.Algebra.BigOperators.Associated
import JPoints.Mathlib.Data.Int.GCD
import JPoints.Mathlib.Data.List.GetD
import JPoints.Proof.BruteForce
import JPoints.Proof.FastConic
import JPoints.Proof.FastRegion
import JPoints.Proof.FastTables
import JPoints.Proof.Order
import JPoints.Proof.Poly
import JPoints.Proof.Quintic
import JPoints.Proof.Sound
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# The tests of the fast search keep every point

The tests by which `JPoints.Fast.search` drops a triple `(a, b, c)` off the conic `b² = 4ac` keep
every coprime triple over which a point lies (`JPoints.HasPointOver`), for a coefficient list `cs`
of at most seven entries and of degree at least `5`: the conditions under which the sieve of a row
keeps the bit of `c` (`JPoints.Fast.rowAdmits_of_hasPointOver`), among them the real region
(`JPoints.Fast.regionAdmits_of_hasPointOver`), the tests of the bit primes, off the conic and of
the gcd (`JPoints.Fast.survivorTest_of_hasPointOver`), the step of the rows of `a`
(`JPoints.Fast.rowStep_dvd_of_hasPointOver`) and, for a quintic with `f₅ = ±1`, the squares `a`
(`JPoints.Fast.isSquare_of_hasPointOver`). Over a triple whose exact check lists a point lies a
point (`JPoints.Fast.hasPointOver_of_exactPoints_ne_nil`).

## Main statements

* `JPoints.Fast.hasPointOver_of_exactPoints_ne_nil`: a point lies over a triple whose exact check
  lists a point.
* `JPoints.Fast.rowAdmits_of_hasPointOver`: the sieve of a row keeps the bit of a coprime triple
  over which a point lies.
* `JPoints.Fast.regionAdmits_of_hasPointOver`: no cut of the real region holds such a triple.
* `JPoints.Fast.survivorTest_of_hasPointOver`: such a triple off the conic passes the tests of
  `JPoints.Fast.survivor`.
* `JPoints.Fast.rowStep_dvd_of_hasPointOver`: the step of the rows of `a` divides `b`.
* `JPoints.Fast.isSquare_of_hasPointOver`: for a quintic with `f₅ = ±1` the first coordinate is a
  square.

## Implementation notes

The tables of the odd primes of the search are those of `JPoints.Fast.primeData` at primes of
`JPoints.Fast.oddPrimes`, which decide `JPoints.refAdmits12` (`JPoints.Fast.admits_primeData`), so
that they admit every point (`JPoints.refAdmits12_of_hasPointOver`). The primes of the steps of the
rows are distinct (`JPoints.Fast.nodup_steps_mkCtx`), so that their product divides `b` when each
of them does (`List.Nodup.prod_primes_dvd`). The condition at 2 is that of `JPoints.twoadicTable`
on the coefficients padded to seven, the same curve (`JPoints.Fast.isTwoadicTable_twoadicFor`,
`JPoints.Fast.hasPointOver_map_range_getD`), through `JPoints.TwoAdic.sound_of_isTwoadicTable`.
The intervals of the real region are those of `JPoints.Fast.negIntervals`, whatever
`JPoints.Fast.regionPays` says (`JPoints.Fast.mem_region_mkCtx`), each of which passed its check,
so that `f < 0` on it and no point lies over a triple of its cut
(`JPoints.Fast.not_hasPointOver_of_cutLo_le`); the cut in `Int64` is that in `Int`
(`JPoints.Fast.RegionEnds.toInt_cutLo`, `JPoints.Fast.RegionEnds.toInt_cutHi`).
-/

@[expose] public section

namespace JPoints.Fast

open BruteForce
open scoped Std.WP

/-! ### The points over a triple -/

/-- The exact check of the brute force lists only points that lie over the triple. -/
theorem hasPointOver_of_exactPoints_ne_nil {cs : List ℤ} {H : ℕ} {all : Bool} {W : Option ℕ}
    {a b c : ℤ} (h : exactPoints cs H all W a b c ≠ []) : HasPointOver cs (a, b, c) := by
  obtain ⟨⟨a', b', c', d⟩, hp⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hk, hP⟩ := List.mem_filter.mp hp
  rw [candidates_eq] at hk
  simp only [Bool.and_eq_true, lifts_eq_decide (kummer_eq_zero_of_mem_kummerPoints hk),
    decide_eq_true_eq] at hP
  exact ⟨_, hk, hP.2⟩

/-- When a point lies over a triple for the coefficient list `cs`, one lies over it for the
coefficients of `cs` padded to seven: the curve is the same. -/
theorem hasPointOver_map_range_getD {cs : List ℤ} (h7 : cs.length ≤ 7) {t : ℤ × ℤ × ℤ}
    (h : HasPointOver cs t) : HasPointOver ((List.range 7).map (cs.getD · 0)) t := by
  have : (((List.range 7).map (cs.getD · 0)).getD · 0) = (cs.getD · 0) :=
    funext (List.getD_map_range_getD h7 0)
  simpa only [HasPointOver, this] using h

/-! ### The condition at 2 -/

/-- A table of the condition at 2 of `JPoints.Fast.twoadicFor` with words is that of
`JPoints.twoadicTable`, which keeps the classes of the condition at 2. -/
theorem isTwoadicTable_twoadicFor {cs : List ℤ} {u : Bool}
    (h : (twoadicFor cs u).masks.isEmpty = false) :
    IsTwoadicTable ((List.range 7).map (cs.getD · 0)).toArray (twoadicFor cs u).masks
      (twoadicFor cs u).alive := by
  cases u
  · simp [twoadicFor] at h
  · exact (twoadicTable_spec ((List.range 7).map (cs.getD · 0)).toArray
      (kummerInit ((List.range 7).map (cs.getD · 0)).toArray) (.replicate 4096 0)
      (.replicate 4096 false)).le_wp ⟨rfl, by simp, by simp⟩

private theorem exists_mkCtx_eq_twoadicFor (cs : List ℤ) (deg H rows : ℕ) (all : Bool)
    (W : Option ℕ) (tu : Tuning) :
    ∃ u, (mkCtx cs deg H rows all W tu).use2 = !(twoadicFor cs u).masks.isEmpty ∧
      (mkCtx cs deg H rows all W tu).mask2 = (twoadicFor cs u).masks ∧
      (mkCtx cs deg H rows all W tu).alive2 = (twoadicFor cs u).alive :=
  ⟨_, rfl, rfl, rfl⟩

/- The condition at 2 of the search keeps the class of a coprime triple with `a ≠ 0` over which
a point lies, when the search uses it. -/
private theorem twoadic_of_hasPointOver {cs : List ℤ} (h7 : cs.length ≤ 7) {deg H rows : ℕ}
    {all : Bool} {W : Option ℕ} {tu : Tuning} {a b c : ℤ} (habc : gcd a (gcd b c) = 1)
    (hp : HasPointOver cs (a, b, c)) (hu : (mkCtx cs deg H rows all W tu).use2 = true)
    (ha : a ≠ 0) :
    (mkCtx cs deg H rows all W tu).alive2[(a % 64).toNat * 64 + (b % 64).toNat]! = true ∧
      ((mkCtx cs deg H rows all W tu).mask2[(a % 64).toNat * 64 + (b % 64).toNat]!).toBitVec.getLsbD
        (c % 64).toNat = true := by
  obtain ⟨u, h1, h2, h3⟩ := exists_mkCtx_eq_twoadicFor cs deg H rows all W tu
  rw [h1, Bool.not_eq_true'] at hu
  have hS := TwoAdic.sound_of_isTwoadicTable
    (tw := ⟨(twoadicFor cs u).masks, (twoadicFor cs u).alive, true, 0, 0⟩)
    (isTwoadicTable_twoadicFor hu)
  have hp' := hasPointOver_map_range_getD h7 hp
  rw [List.toList_toArray] at hS
  rw [h2, h3]
  exact ⟨hS.alive2 rfl ha habc hp', hS.mask2 rfl ha habc hp'⟩

/-! ### The primes of the context -/

private theorem map_p_wordChoice_fst (cs : List ℤ) (deg H : ℕ) (tu : Tuning) :
    (wordChoice cs deg H tu).1.map (·.p) =
      oddPrimes.filter fun p ↦ p ≤ 61 && p ≤ max 7 (2 * H) := by
  simp only [wordChoice, List.map_map]
  exact List.map_id'' (fun _ ↦ rfl) _

/- The primes left for the bit primes are candidates for the word primes that are not word
primes. -/
private theorem mem_map_p_of_mem_wordChoice_snd_snd {cs : List ℤ} {deg H : ℕ} {tu : Tuning} {p : ℕ}
    (hp : p ∈ (wordChoice cs deg H tu).2.2) :
    p ∈ (wordChoice cs deg H tu).1.map (·.p) ∧ p ∉ (wordChoice cs deg H tu).2.1.map (·.p) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hp
  obtain ⟨hd, hw⟩ := List.mem_filter.1 hd
  refine ⟨List.mem_map_of_mem (List.mem_mergeSort.1 hd), fun h ↦ ?_⟩
  obtain ⟨e, he, hed⟩ := List.mem_map.1 h
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hw
  exact hw e he hed

/- The primes of the bit primes that `JPoints.Fast.pickBits` adds to `acc` come from `ps`, in
their order. -/
private theorem map_p_pickBits_prefix (cs : List ℤ) (deg : ℕ) (small : List PrimeData)
    (n : Option ℕ) (ps : List ℕ) (S : Float) (acc : Array PrimeData) :
    (pickBits cs deg small n ps S acc).toList.map (·.p) <+: acc.toList.map (·.p) ++ ps := by
  induction ps generalizing S acc with
  | nil => simp [pickBits]
  | cons p ps ih =>
    rw [pickBits]
    split_ifs
    · exact List.prefix_append _ _
    · refine (ih _ _).trans ?_
      split
      · rename_i d hd
        have h := List.find?_some hd
        simp only [beq_iff_eq] at h
        simp [h]
      · simp [primeData]

private theorem exists_mkCtx_bps_eq (cs : List ℤ) (deg H rows : ℕ) (all : Bool) (W : Option ℕ)
    (tu : Tuning) : ∃ S, (mkCtx cs deg H rows all W tu).bps = pickBits cs deg
      (wordChoice cs deg H tu).1 tu.bits ((wordChoice cs deg H tu).2.2 ++ oddPrimes.filter (61 < ·))
      S #[] :=
  ⟨_, rfl⟩

/- The bit primes of the search are the tables of primes of `JPoints.Fast.oddPrimes`. -/
private theorem eq_primeData_of_mem_bps_mkCtx {cs : List ℤ} {deg H rows : ℕ} {all : Bool}
    {W : Option ℕ} {tu : Tuning} {d : PrimeData} (hd : d ∈ (mkCtx cs deg H rows all W tu).bps) :
    d.p ∈ oddPrimes ∧ d = primeData cs deg d.p := by
  obtain ⟨S, hS⟩ := exists_mkCtx_bps_eq cs deg H rows all W tu
  exact ⟨p_mem_oddPrimes_of_mem_bps_mkCtx hd,
    forall_mem_pickBits (P := fun d ↦ d = primeData cs deg d.p)
      (fun e he ↦ (eq_primeData_of_mem_wordChoice_fst he).2.2) (fun _ _ ↦ rfl) (by simp) d
      (hS ▸ hd)⟩

private theorem steps_mkCtx (cs : List ℤ) (deg H rows : ℕ) (all : Bool) (W : Option ℕ)
    (tu : Tuning) :
    (mkCtx cs deg H rows all W tu).steps =
      (((wordChoice cs deg H tu).2.1.filter (·.dead0)).map (·.p)).toArray ++
        ((mkCtx cs deg H rows all W tu).bps.filter (·.dead0)).map (·.p) :=
  rfl

/- The primes of the steps of the rows are primes of `JPoints.Fast.oddPrimes` whose tables of the
classes `(0, 1, c)` are empty. -/
private theorem dead0_of_mem_steps_mkCtx {cs : List ℤ} {deg H rows : ℕ} {all : Bool} {W : Option ℕ}
    {tu : Tuning} {p : ℕ} (hp : p ∈ (mkCtx cs deg H rows all W tu).steps) :
    p ∈ oddPrimes ∧ (primeData cs deg p).dead0 = true := by
  simp only [steps_mkCtx, Array.mem_append, List.mem_toArray, List.mem_map, List.mem_filter,
    Array.mem_map, Array.mem_filter] at hp
  rcases hp with ⟨d, ⟨hd, h0⟩, rfl⟩ | ⟨d, ⟨hd, h0⟩, rfl⟩
  · obtain ⟨h1, -, h2⟩ := eq_primeData_of_mem_wordChoice_fst (mem_wordChoice_fst_of_mem_snd_fst hd)
    exact ⟨h1, h2 ▸ h0⟩
  · obtain ⟨h1, h2⟩ := eq_primeData_of_mem_bps_mkCtx hd
    exact ⟨h1, h2 ▸ h0⟩

/-! ### The primes of the steps are distinct -/

private theorem nodup_map_p_wordChoice_fst (cs : List ℤ) (deg H : ℕ) (tu : Tuning) :
    ((wordChoice cs deg H tu).1.map (·.p)).Nodup := by
  rw [map_p_wordChoice_fst]
  exact nodup_oddPrimes.filter _

private theorem nodup_map_p_wordChoice_snd_fst (cs : List ℤ) (deg H : ℕ) (tu : Tuning) :
    ((wordChoice cs deg H tu).2.1.map (·.p)).Nodup :=
  (((List.mergeSort_perm (wordChoice cs deg H tu).1 _).map (·.p)).nodup_iff.2
    (nodup_map_p_wordChoice_fst cs deg H tu)).sublist
      (((List.take_sublist _ _).trans List.filter_sublist).map _)

private theorem nodup_wordChoice_snd_snd_append (cs : List ℤ) (deg H : ℕ) (tu : Tuning) :
    ((wordChoice cs deg H tu).2.2 ++ oddPrimes.filter (61 < ·)).Nodup := by
  refine List.nodup_append.2 ⟨?_, nodup_oddPrimes.filter _, fun x hx y hy hxy ↦ ?_⟩
  · exact (((List.mergeSort_perm (wordChoice cs deg H tu).1 _).map (·.p)).nodup_iff.2
      (nodup_map_p_wordChoice_fst cs deg H tu)).sublist (List.filter_sublist.map _)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_map_p_of_mem_wordChoice_snd_snd hx).1
    lia [(eq_primeData_of_mem_wordChoice_fst he).2.1, of_decide_eq_true (List.mem_filter.1 hy).2]

private theorem notMem_map_p_wordChoice_snd_fst {cs : List ℤ} {deg H : ℕ} {tu : Tuning} {x : ℕ}
    (hx : x ∈ (wordChoice cs deg H tu).2.2 ++ oddPrimes.filter (61 < ·)) :
    x ∉ (wordChoice cs deg H tu).2.1.map (·.p) := by
  rcases List.mem_append.1 hx with h | h
  · exact (mem_map_p_of_mem_wordChoice_snd_snd h).2
  · intro hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    lia [(eq_primeData_of_mem_wordChoice_fst (mem_wordChoice_fst_of_mem_snd_fst he)).2.1,
      of_decide_eq_true (List.mem_filter.1 h).2]

/-- The primes of the steps of the rows are distinct: the word primes are distinct primes up to
`61`, and the bit primes distinct primes that are not word primes. -/
theorem nodup_steps_mkCtx (cs : List ℤ) (deg H rows : ℕ) (all : Bool) (W : Option ℕ)
    (tu : Tuning) :
    (mkCtx cs deg H rows all W tu).steps.toList.Nodup := by
  obtain ⟨S, hS⟩ := exists_mkCtx_bps_eq cs deg H rows all W tu
  have hB : ((mkCtx cs deg H rows all W tu).bps.toList.map (·.p)).Sublist
      ((wordChoice cs deg H tu).2.2 ++ oddPrimes.filter (61 < ·)) := by
    rw [hS]
    simpa using (map_p_pickBits_prefix cs deg _ tu.bits _ S #[]).sublist
  simp only [steps_mkCtx, Array.toList_append, Array.toList_map, Array.toList_filter]
  refine List.nodup_append.2 ⟨(nodup_map_p_wordChoice_snd_fst ..).sublist
    (List.filter_sublist.map _), (nodup_wordChoice_snd_snd_append ..).sublist
    ((List.filter_sublist.map _).trans hB), fun x hx y hy hxy ↦ ?_⟩
  exact notMem_map_p_wordChoice_snd_fst (hB.subset ((List.filter_sublist.map _).subset hy))
    (hxy ▸ (List.filter_sublist.map _).subset hx)

/-! ### The real region -/

/-- The real region keeps the bit of a triple over which a point lies, for `a, |b| ≤ 2 ^ 26`: each
of its intervals passed its check (`JPoints.Fast.check_of_mem_negIntervals`), so that no point lies
over a triple of its cut (`JPoints.Fast.not_hasPointOver_of_cutLo_le`), and the cut in `Int64` is
that in `Int` (`JPoints.Fast.RegionEnds.toInt_cutLo`, `JPoints.Fast.RegionEnds.toInt_cutHi`). -/
theorem regionAdmits_of_hasPointOver {cs : List ℤ} (h7 : cs.length ≤ 7) {deg H rows : ℕ}
    {all : Bool} {W : Option ℕ} {tu : Tuning} {a : ℕ} (ha : a ≤ 2 ^ 26) {b c : ℤ}
    (hb : |b| ≤ 2 ^ 26) (hp : HasPointOver cs (a, b, c)) :
    RegionAdmits (mkCtx cs deg H rows all W tu) a b c := by
  intro r hr ⟨h₁, h₂⟩
  obtain ⟨e, he, rfl⟩ := mem_region_mkCtx hr
  have hc := check_of_mem_negIntervals he
  rw [RegionEnds.toInt_cutLo hc (Int.natCast_nonneg a) (mod_cast ha) hb] at h₁
  rw [RegionEnds.toInt_cutHi hc (Int.natCast_nonneg a) (mod_cast ha) hb] at h₂
  exact not_hasPointOver_of_cutLo_le h7 hc h₁ h₂ hp

/-! ### The tests of a triple -/

private theorem degree_le_six {cs : List ℤ} (h7 : cs.length ≤ 7) : degree cs ≤ 6 :=
  (degree_le_length_sub_one cs).trans (by lia)

/- The table of an odd prime of the search admits the class of a triple over which a point
lies. -/
private theorem admits_of_hasPointOver {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs)
    {d : PrimeData} (hd : d.p ∈ oddPrimes) (hd' : d = primeData cs (degree cs) d.p) {a b c : ℤ}
    (hp : HasPointOver cs (a, b, c)) : d.admits a b c = true := by
  rw [hd', admits_primeData cs (degree_le_six h7) hd]
  exact refAdmits12_of_hasPointOver h7 rfl h5 (prime_of_mem_oddPrimes hd)
    (ne_two_of_mem_oddPrimes hd) hp

private theorem bitPass_eq_true {bps : Array PrimeData} {a b c : ℤ}
    (h : ∀ d ∈ bps, d.admits a b c = true) (k : ℕ) : bitPass bps a b c k = true := by
  fun_induction bitPass bps a b c k with
  | case1 k hk ih => simp [h _ (Array.getElem_mem hk), ih]
  | case2 => rfl

private theorem gcd_gcd_eq_one_iff (a b c : ℤ) :
    gcd a (gcd b c) = 1 ↔ Int.gcd a (Int.gcd b c) = 1 := by
  simp [← Int.coe_gcd]

private theorem natGcd_natGcd_natAbs (a b c : ℤ) :
    natGcd (natGcd a.natAbs b.natAbs) c.natAbs = Int.gcd a (Int.gcd b c) := by
  simp [natGcd_eq_gcd, Int.gcd_eq_natAbs_gcd_natAbs, Nat.gcd_assoc]

/-- The sieve of a row keeps the bit of a coprime triple over which a point lies, for
`a, |b| ≤ 2 ^ 26`: the condition at 2, the odd `c` for even `a` and `b`, the classes of the word
primes and the real region (`JPoints.Fast.regionAdmits_of_hasPointOver`) admit it. -/
theorem rowAdmits_of_hasPointOver {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs)
    {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning} {a : ℕ} (ha : a ≤ 2 ^ 26) {b c : ℤ}
    (hb : |b| ≤ 2 ^ 26) (habc : Int.gcd a (Int.gcd b c) = 1) (hp : HasPointOver cs (a, b, c)) :
    RowAdmits (mkCtx cs (degree cs) H rows all W tu) (wordChoice cs (degree cs) H tu).2.1 a b
      c where
  twoadic := twoadic_of_hasPointOver h7 ((gcd_gcd_eq_one_iff a b c).2 habc) hp
  odd := Int.emod_two_eq_one_of_gcd_gcd_eq_one habc
  words _ hd :=
    have h := eq_primeData_of_mem_wordChoice_fst (mem_wordChoice_fst_of_mem_snd_fst hd)
    admits_of_hasPointOver h7 h5 h.1 h.2.2 hp
  region := regionAdmits_of_hasPointOver h7 ha hb hp

/-- A coprime triple off the conic over which a point lies passes the tests of
`JPoints.Fast.survivor`. -/
theorem survivorTest_of_hasPointOver {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs)
    {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning} {a b c : ℤ}
    (hnc : (b * b != 4 * a * c) = true) (habc : Int.gcd a (Int.gcd b c) = 1)
    (hp : HasPointOver cs (a, b, c)) :
    survivorTest (mkCtx cs (degree cs) H rows all W tu) a b c = true := by
  simp only [survivorTest, hnc, natGcd_natGcd_natAbs, habc, Bool.and_true, beq_self_eq_true]
  exact bitPass_eq_true (fun d hd ↦ admits_of_hasPointOver h7 h5
    (eq_primeData_of_mem_bps_mkCtx hd).1 (eq_primeData_of_mem_bps_mkCtx hd).2 hp) 0

/-- A triple that passes the tests of `JPoints.Fast.survivor` is off the conic. -/
theorem bne_of_survivorTest {ctx : Ctx} {a b c : ℤ} (h : survivorTest ctx a b c = true) :
    (b * b != 4 * a * c) = true := by
  simp only [survivorTest, Bool.and_eq_true] at h
  exact h.1.2

/-- A triple that passes the tests of `JPoints.Fast.survivor` is coprime. -/
theorem gcd_gcd_eq_one_of_survivorTest {ctx : Ctx} {a b c : ℤ}
    (h : survivorTest ctx a b c = true) : Int.gcd a (Int.gcd b c) = 1 := by
  simp only [survivorTest, Bool.and_eq_true, beq_iff_eq, natGcd_natGcd_natAbs] at h
  exact h.2

/-! ### The rows of the search -/

private theorem rowStep_eq_prod (steps : Array ℕ) (a : ℕ) :
    rowStep steps a = (steps.toList.filter (a % · == 0)).prod := by
  rw [rowStep, ← Array.foldl_toList, ← List.foldl_filter, List.prod_eq_foldl]

theorem rowStep_pos (cs : List ℤ) (deg H rows : ℕ) (all : Bool) (W : Option ℕ) (tu : Tuning)
    (a : ℕ) : 0 < rowStep (mkCtx cs deg H rows all W tu).steps a := by
  rw [rowStep_eq_prod]
  exact List.prod_pos fun q hq ↦ (prime_of_mem_oddPrimes
    (dead0_of_mem_steps_mkCtx (Array.mem_toList_iff.1 (List.mem_filter.1 hq).1)).1).pos

/-- The step of the rows of `a` divides the second coordinate of a triple over which a point lies:
each of its primes divides `b`, since its classes `(0, b, c)` with `p ∤ b` admit no `c`, and they
are distinct. -/
theorem rowStep_dvd_of_hasPointOver {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs)
    {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning} {a : ℕ} {b c : ℤ}
    (hp : HasPointOver cs (a, b, c)) :
    (rowStep (mkCtx cs (degree cs) H rows all W tu).steps a : ℤ) ∣ b := by
  rw [rowStep_eq_prod]
  refine Int.natCast_dvd.2 (((nodup_steps_mkCtx ..).filter _).prod_primes_dvd _
    (fun q hq ↦ ?_) fun q hq ↦ ?_)
  · exact (prime_of_mem_oddPrimes
      (dead0_of_mem_steps_mkCtx (Array.mem_toList_iff.1 (List.mem_filter.1 hq).1)).1).prime
  · obtain ⟨hq, ha⟩ := List.mem_filter.1 hq
    obtain ⟨h1, h2⟩ := dead0_of_mem_steps_mkCtx (Array.mem_toList_iff.1 hq)
    refine Int.natCast_dvd.1 (by_contra fun hb ↦ ?_)
    have := refAdmits12_eq_false_of_dead0 cs (degree_le_six h7) h1 h2
      (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero (by simpa using ha))) hb c
    exact Bool.false_ne_true (this.symm.trans (refAdmits12_of_hasPointOver h7 rfl h5
      (prime_of_mem_oddPrimes h1) (ne_two_of_mem_oddPrimes h1) hp))

/-- For a quintic with `f₅ = ±1`, the first coordinate of a coprime triple over which a point lies
is a square (`JPoints.isSquare_of_mem_kummerPoints`). -/
theorem isSquare_of_hasPointOver {cs : List ℤ} (h6 : cs.getD 6 0 = 0)
    (h5 : (cs.getD 5 0).natAbs = 1) {a : ℕ} {b c : ℤ} (habc : Int.gcd a (Int.gcd b c) = 1)
    (hp : HasPointOver cs (a, b, c)) : IsSquare a := by
  obtain ⟨P, hP, hL⟩ := hp
  exact Int.isSquare_natCast_iff.1 (isSquare_of_mem_kummerPoints (Int.isUnit_iff_natAbs_eq.2 h5)
    h6 (Int.natCast_nonneg a) ((gcd_gcd_eq_one_iff _ _ _).2 habc) hP hL)

end JPoints.Fast

end
