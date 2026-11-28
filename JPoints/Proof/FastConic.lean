/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Search
public import JPoints.Proof.Admits
public import JPoints.Proof.Reference
public import Mathlib.Algebra.Field.ZMod

import JPoints.Mathlib.Data.ZMod.Basic
import JPoints.Proof.BruteForce
import JPoints.Proof.Containers
import JPoints.Proof.DoubleSieve
import JPoints.Proof.FastTables
import JPoints.Proof.Kummer
import JPoints.Proof.Order
import JPoints.Proof.Reduction
import Mathlib.Algebra.Order.Ring.Abs

/-!
# The conic pass of the fast search

The conic pass `JPoints.Fast.conicPass` lists the points over the triples of
`JPoints.BruteForce.boxTriples H` on the conic `b² = 4ac`, which are those of
`JPoints.conicTriples H`: `(0, 0, 1)` for `H ≥ 1`, then the triples `(s², 2 s t, t²)` of the double
points (`JPoints.conicTriples_eq`), each row `JPoints.doubleRow H s` over the `t` with
`|t| ≤ min(⌊√H⌋, ⌊H / 2s⌋)` coprime to `s` in increasing order, as the loops of the pass take them,
where `JPoints.Fast.natGcd` is `Nat.gcd` (`JPoints.Fast.natGcd_eq_gcd`). The pass hands a pair
`(s, t)` to the exact check only when it passes the sieve of the tables of
`JPoints.Fast.conicPrimes`, and it skips the `s` that a prime of the tables divides modulo which the
curve has no points at infinity; neither drops a pair with a point over its triple. Such a point
makes `F(t, s) = s⁶ f(t / s)` a square (`JPoints.isSquare_sexticForm_of_hasPointOver`), so that at
every odd prime `p ∤ s` the value `f(t / s)` is a square modulo `p`
(`JPoints.refIsFSquare_of_isSquare`), and at every odd prime `p ∣ s`, which does not divide `t`, so
is `f₆ ≡ F(t, s) / t⁶` (`JPoints.refHasInfinity_of_isSquare_sexticForm`); the tables of the pass
decide these tests (`JPoints.Fast.getElem!_tab_conicPrime_bne_zero`,
`JPoints.Fast.conicAdmits_conicPrimes_of_exactPoints_ne_nil`,
`JPoints.Fast.conicSkips_conicPrimes_eq_false_of_exactPoints_ne_nil`). Without its early exit the
pass appends the points over the triples in their order (`JPoints.Fast.toList_conicPass_false`);
with it, it stops as soon as there is a point, and its steps until then are those of the full pass,
which only append, so that it has the first point of the full pass
(`JPoints.Fast.head?_conicPass_true`).

## Main statements

* `JPoints.Fast.natGcd_eq_gcd`: Euclid's algorithm of the fast search computes the gcd.
* `JPoints.Fast.hasPointOver_of_exactPoints_ne_nil`: a point lies over a triple whose exact check
  lists a point.
* `JPoints.refHasInfinity_of_isSquare_sexticForm`: a square `F(t, s)` with `p ∣ s` coprime to `t`
  makes the curve have points at infinity modulo `p`.
* `JPoints.Fast.conicAdmits_conicPrimes_of_exactPoints_ne_nil`,
  `JPoints.Fast.conicSkips_conicPrimes_eq_false_of_exactPoints_ne_nil`: the sieve and the skip of
  the conic pass keep every pair with a point.
* `JPoints.Fast.toList_conicPass_false`: the conic pass lists the points over the triples of the
  box on the conic.
* `JPoints.Fast.head?_conicPass_true`: with its early exit, it has the first of these points.
-/

@[expose] public section

namespace JPoints

/-! ### The squares modulo a prime -/

/-- The value of `t / s` modulo a prime `p ∤ s`, by the inverse of `JPoints.refInverse`. -/
theorem val_intCast_div_natCast {p : ℕ} [Fact p.Prime] {s : ℕ} (hs : (s : ZMod p) ≠ 0) (t : ℤ) :
    ((t : ZMod p) / s).val = (t % p).toNat * refInverse p (s % p) % p := by
  rw [← ZMod.val_natCast p s, refInverse_val hs, ← ZMod.val_intCast_eq_toNat_emod,
    ← ZMod.val_mul, div_eq_mul_inv]

/-- A square `F(t, s)` with `p ∣ s` coprime to `t` makes the leading coefficient `f₆` a square
modulo the odd prime `p`, since `F(t, s) ≡ f₆ t⁶`: the curve has points at infinity modulo `p`. -/
theorem refHasInfinity_of_isSquare_sexticForm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {cs : List ℤ}
    {s t : ℤ} (hst : Int.gcd s t = 1) (hps : (p : ℤ) ∣ s)
    (h : IsSquare (sexticForm (cs.getD · 0) t s)) : refHasInfinity cs p = true := by
  have hs : (s : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mpr hps
  have ht : (t : ZMod p) ≠ 0 := (isCoprime_zero_left.mp (by
    simpa [hs] using (Int.isCoprime_iff_gcd_eq_one.mpr hst).map (Int.castRingHom (ZMod p)))).ne_zero
  rw [refHasInfinity, refIsSquare_eq hp2, decide_eq_true_iff]
  have h' := h.map (Int.castRingHom (ZMod p))
  simp only [eq_intCast, cast_sexticForm, hs, Finset.sum_range_succ, Finset.sum_range_zero] at h'
  convert h'.div (IsSquare.sq ((t : ZMod p) ^ 3)) using 1
  field

namespace BruteForce

/- The triples of `JPoints.BruteForce.boxTriples H` on the conic `b² = 4ac` are those of
`JPoints.conicTriples H`. -/
private theorem filter_boxTriples_eq_conicTriples (H : ℕ) :
    (boxTriples H).filter (fun (a, b, c) ↦ b * b == 4 * a * c) = JPoints.conicTriples H := by
  rw [boxTriples_eq, JPoints.conicTriples]
  exact List.filter_congr fun ⟨a, b, c⟩ _ ↦ by simp [sq, Bool.beq_eq_decide_eq]

end BruteForce

namespace Fast

theorem natGcd_eq_gcd (a b : ℕ) : natGcd a b = Nat.gcd a b := by
  induction a, b using natGcd.induct with
  | case1 a => simp [natGcd]
  | case2 a b hb ih =>
    rw [natGcd]
    simp only [hb, ↓reduceIte, ih]
    rw [Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]

/-! ### The points over a triple -/

/-- The exact check of the brute force lists only points that lie over the triple. -/
theorem hasPointOver_of_exactPoints_ne_nil {cs : List ℤ} {H : ℕ} {all : Bool} {W : Option ℕ}
    {a b c : ℤ} (h : exactPoints cs H all W a b c ≠ []) : HasPointOver cs (a, b, c) := by
  obtain ⟨⟨a', b', c', d⟩, hp⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hk, hP⟩ := List.mem_filter.mp hp
  rw [BruteForce.candidates_eq] at hk
  simp only [Bool.and_eq_true, BruteForce.lifts_eq_decide (kummer_eq_zero_of_mem_kummerPoints hk),
    decide_eq_true_eq] at hP
  exact ⟨_, hk, hP.2⟩

/-! ### The sieve of the conic -/

/- A point over the triple `(s², 2 s t, t²)` with `s > 0` makes `F(t, s)` a square. -/
private theorem isSquare_sexticForm_of_exactPoints_ne_nil {cs : List ℤ} {H : ℕ} {all : Bool}
    {W : Option ℕ} {s : ℕ} {t : ℤ} (hs : 0 < s)
    (h : exactPoints cs H all W (s * s : ℕ) (2 * s * t) (t * t) ≠ []) :
    IsSquare (sexticForm (cs.getD · 0) t s) := by
  refine isSquare_sexticForm_of_hasPointOver (by positivity) ?_
  simpa only [Nat.cast_mul, sq] using hasPointOver_of_exactPoints_ne_nil h

private theorem exists_eq_conicPrime_of_mem_conicPrimes {cs : List ℤ} {d : ConicPrime}
    (hd : d ∈ conicPrimes cs) : ∃ p ∈ oddPrimes, d = conicPrime cs p := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 hd)
  exact ⟨p, (List.mem_filter.1 hp).1, rfl⟩

/- At a prime `p ∣ s` of `JPoints.Fast.oddPrimes`, a pair `(s, t)` with `s > 0` coprime to `t` and
a point over the triple `(s², 2 s t, t²)` has points at infinity modulo `p`. -/
private theorem refHasInfinity_of_exactPoints_ne_nil {cs : List ℤ} {H : ℕ} {all : Bool}
    {W : Option ℕ} {p : ℕ} (hp : p ∈ oddPrimes) {s : ℕ} {t : ℤ} (hs : 0 < s)
    (hst : natGcd s t.natAbs = 1) (hps : p ∣ s)
    (h : exactPoints cs H all W (s * s : ℕ) (2 * s * t) (t * t) ≠ []) :
    refHasInfinity cs p = true := by
  have : Fact p.Prime := ⟨prime_of_mem_oddPrimes hp⟩
  refine refHasInfinity_of_isSquare_sexticForm (ne_two_of_mem_oddPrimes hp) ?_
    (Int.natCast_dvd_natCast.2 hps) (isSquare_sexticForm_of_exactPoints_ne_nil hs h)
  rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← natGcd_eq_gcd]

/- At a prime `p ∤ s` of `JPoints.Fast.oddPrimes`, a pair `(s, t)` with `s > 0` and a point over
the triple `(s², 2 s t, t²)` has `f(t / s)` a square modulo `p`. -/
private theorem refIsFSquare_of_exactPoints_ne_nil {cs : List ℤ} {H : ℕ} {all : Bool}
    {W : Option ℕ} {p : ℕ} (hp : p ∈ oddPrimes) {s : ℕ} {t : ℤ} (hs : 0 < s) (hps : ¬p ∣ s)
    (h : exactPoints cs H all W (s * s : ℕ) (2 * s * t) (t * t) ≠ []) :
    refIsFSquare cs p ((t % p).toNat * refInverse p (s % p) % p) = true := by
  have : Fact p.Prime := ⟨prime_of_mem_oddPrimes hp⟩
  have hs' : (s : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have := refIsFSquare_of_isSquare (ne_two_of_mem_oddPrimes hp) (b := s) (c := t) (mod_cast hs')
    ((isSquare_sexticForm_of_exactPoints_ne_nil hs h).map (Int.castRingHom (ZMod p)))
  rwa [Int.cast_natCast, val_intCast_div_natCast hs'] at this

/-- The sieve of the conic pass keeps every coprime pair `(s, t)` with `s > 0` and a point over the
triple `(s², 2 s t, t²)`: the tables of `JPoints.Fast.conicPrimes` are those of
`JPoints.Fast.conicPrime` at primes of `JPoints.Fast.oddPrimes`
(`JPoints.Fast.getElem!_tab_conicPrime_bne_zero`), and `F(t, s)` is a square
(`JPoints.isSquare_sexticForm_of_hasPointOver`), so that for `p ∣ s` the curve has points at
infinity modulo `p` (`JPoints.refHasInfinity_of_isSquare_sexticForm`), and otherwise `f(t / s)` is
a square modulo `p` (`JPoints.refIsFSquare_of_isSquare`). -/
theorem conicAdmits_conicPrimes_of_exactPoints_ne_nil {cs : List ℤ} {H : ℕ} {all : Bool}
    {W : Option ℕ} {s : ℕ} {t : ℤ} (hs : 0 < s) (hst : natGcd s t.natAbs = 1)
    (h : exactPoints cs H all W (s * s : ℕ) (2 * s * t) (t * t) ≠ []) :
    conicAdmits (conicPrimes cs) s t = true := by
  rw [conicAdmits, List.all_eq_true]
  intro d hd
  obtain ⟨p, hp, rfl⟩ := exists_eq_conicPrime_of_mem_conicPrimes hd
  have hp0 := pos_of_mem_oddPrimes hp
  simp only [p_conicPrime, ByteArray.get!_eq_getElem!]
  rw [getElem!_tab_conicPrime_bne_zero cs (lt_of_mem_oddPrimes hp) (Nat.mod_lt _ hp0)
    (Int.toNat_emod_lt t hp0)]
  split_ifs with hd
  · exact refHasInfinity_of_exactPoints_ne_nil hp hs hst (Nat.dvd_of_mod_eq_zero hd) h
  · exact refIsFSquare_of_exactPoints_ne_nil hp hs (fun h' ↦ hd (Nat.mod_eq_zero_of_dvd h')) h

/-- The conic pass skips no `s > 0` with a coprime `t` and a point over the triple
`(s², 2 s t, t²)`: the curve has points at infinity modulo every prime of
`JPoints.Fast.conicPrimes` that divides `s`, since `F(t, s)` is a square
(`JPoints.refHasInfinity_of_isSquare_sexticForm`). -/
theorem conicSkips_conicPrimes_eq_false_of_exactPoints_ne_nil {cs : List ℤ} {H : ℕ} {all : Bool}
    {W : Option ℕ} {s : ℕ} {t : ℤ} (hs : 0 < s) (hst : natGcd s t.natAbs = 1)
    (h : exactPoints cs H all W (s * s : ℕ) (2 * s * t) (t * t) ≠ []) :
    conicSkips (conicPrimes cs) s = false := by
  rw [conicSkips, List.any_eq_false]
  intro d hd
  obtain ⟨p, hp, rfl⟩ := exists_eq_conicPrime_of_mem_conicPrimes hd
  simp only [p_conicPrime, hasInf_conicPrime cs (pos_of_mem_oddPrimes hp) (lt_of_mem_oddPrimes hp),
    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and, Bool.not_eq_false]
  exact fun hd0 ↦ refHasInfinity_of_exactPoints_ne_nil hp hs hst (Nat.dvd_of_mod_eq_zero hd0) h

/-! ### The rows of the double points -/

/- The integers of absolute value at most `min(⌊√H⌋, ⌊H / 2s⌋)`, the range of a row of
`JPoints.Fast.conicLoop`, are the `t ∈ [-H, H]` with `t² ≤ H` and `|2st| ≤ H`, for `s > 0`. -/
private theorem intRange_min_eq_filter (H : ℕ) {s : ℕ} (hs : 0 < s) :
    BruteForce.intRange (min H.sqrt (H / (2 * s))) =
      (intRange H).filter fun t : ℤ ↦ t ^ 2 ≤ H ∧ |2 * (s : ℤ) * t| ≤ H := by
  refine List.Pairwise.eq_of_mem_iff (pairwise_lt_intRange _) ((pairwise_lt_intRange H).filter _)
    fun t ↦ ?_
  have hsq : t ^ 2 ≤ H ↔ |t| ≤ H.sqrt := by
    rw [Int.abs_eq_natAbs, Nat.cast_le, Nat.le_sqrt', ← Int.natAbs_sq, ← Nat.cast_le (α := ℤ),
      Nat.cast_pow]
  have hst : |2 * (s : ℤ) * t| ≤ H ↔ |t| ≤ ((H / (2 * s) : ℕ) : ℤ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * s), Int.natCast_div,
      Int.le_ediv_iff_mul_le (by positivity), mul_comm]
    push_cast
    rfl
  rw [List.mem_filter, decide_eq_true_eq, show t ∈ BruteForce.intRange _ ↔ _ from mem_intRange_iff,
    mem_intRange_iff, hsq, hst, Nat.cast_min, le_min_iff]
  lia [show (H.sqrt : ℤ) ≤ H from mod_cast Nat.sqrt_le_self H]

/- The row `JPoints.doubleRow H s`, `s > 0`, as `JPoints.Fast.conicRun` runs it: the `t` with
`|t| ≤ min(⌊√H⌋, ⌊H / 2s⌋)` coprime to `s`, in increasing order. -/
private theorem doubleRow_eq_filterMap (H : ℕ) {s : ℕ} (hs : 0 < s) :
    doubleRow H s = (BruteForce.intRange (min H.sqrt (H / (2 * s)))).filterMap fun t : ℤ ↦
      if natGcd s t.natAbs = 1 then some (((s * s : ℕ) : ℤ), 2 * s * t, t * t) else none := by
  rw [intRange_min_eq_filter H hs, List.filterMap_filter, doubleRow, ← List.filterMap_eq_map',
    List.filterMap_filter]
  refine List.filterMap_congr fun t _ ↦ ?_
  rw [natGcd_eq_gcd, ← Int.natAbs_natCast s, ← Int.gcd_eq_natAbs_gcd_natAbs]
  by_cases h : t ^ 2 ≤ H ∧ |2 * (s : ℤ) * t| ≤ H <;> by_cases hg : Int.gcd s t = 1 <;>
    simp [hg, sq]

/-! ### The conic pass -/

private theorem map_range_succ_add (t : ℤ) (n : ℕ) :
    (List.range (n + 1)).map (fun i : ℕ ↦ t + i) =
      t :: (List.range n).map fun i : ℕ ↦ t + 1 + i := by
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.cast_zero, add_zero,
    List.cons.injEq, true_and]
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply]; lia

/-- Without the early exit, the run of `JPoints.Fast.conicRun` over the `n` integers `t, t + 1, …`,
`s > 0`, appends the points over the triples `(s², 2 s u, u²)` with `gcd(s, |u|) = 1`, in this
order: its sieve keeps every pair with a point
(`JPoints.Fast.conicAdmits_conicPrimes_of_exactPoints_ne_nil`). -/
private theorem toList_conicRun_false (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) {s : ℕ}
    (hs : 0 < s) (t : ℤ) (out : Array Point) (n : ℕ) :
    (conicRun cs (conicPrimes cs) H all W false s t out n).toList = out.toList ++
      (((List.range n).map fun i : ℕ ↦ t + i).filterMap fun u : ℤ ↦
        if natGcd s u.natAbs = 1 then some (((s * s : ℕ) : ℤ), 2 * s * u, u * u) else none).flatMap
        fun (a, b, c) ↦ exactPoints cs H all W a b c := by
  induction n generalizing t out with
  | zero => simp [conicRun]
  | succ n ih =>
    rw [conicRun, map_range_succ_add, List.filterMap_cons]
    by_cases h : natGcd s t.natAbs = 1
    · by_cases hc : conicAdmits (conicPrimes cs) s t
      · simp [h, hc, ih, pushPoints]
      · have he : exactPoints cs H all W (s * s : ℕ) (2 * s * t) (t * t) = [] :=
          by_contra fun he ↦ hc (conicAdmits_conicPrimes_of_exactPoints_ne_nil hs h he)
        simpa [h, hc, ih] using he
    · simp [h, ih]

private theorem map_range_neg_add_eq_intRange (T : ℕ) :
    (List.range (2 * T + 1)).map (fun i : ℕ ↦ -(T : ℤ) + i) = BruteForce.intRange T :=
  List.map_congr_left fun _ _ ↦ neg_add_eq_sub _ _

/-- Without the early exit, the conic pass appends for the first coordinate `s²`, `s > 0`, the
points over the triples `(s², 2 s t, t²)` with `|t| ≤ T` and `gcd(s, |t|) = 1`, whether it skips
`s` or not: it skips no `s` with a point
(`JPoints.Fast.conicSkips_conicPrimes_eq_false_of_exactPoints_ne_nil`). -/
private theorem toList_ite_conicSkips (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) {s : ℕ}
    (hs : 0 < s) (T : ℕ) (out : Array Point) :
    (if conicSkips (conicPrimes cs) s then out
      else conicRun cs (conicPrimes cs) H all W false s (-(T : ℤ)) out (2 * T + 1)).toList =
      out.toList ++ ((BruteForce.intRange T).filterMap fun t : ℤ ↦
          if natGcd s t.natAbs = 1 then some (((s * s : ℕ) : ℤ), 2 * s * t, t * t)
          else none).flatMap fun (a, b, c) ↦ exactPoints cs H all W a b c := by
  split_ifs with hk
  · rw [List.flatMap_eq_nil_iff.2 fun x hx ↦ ?_, List.append_nil]
    obtain ⟨t, -, ht⟩ := List.mem_filterMap.1 hx
    split_ifs at ht with hg
    obtain rfl := Option.some.inj ht
    exact by_contra fun he ↦ by
      simp [conicSkips_conicPrimes_eq_false_of_exactPoints_ne_nil hs hg he] at hk
  · rw [toList_conicRun_false cs H all W hs, map_range_neg_add_eq_intRange]

private theorem conicLoop_false_succ (cs : List ℤ) (cps : List ConicPrime) (H : ℕ) (all : Bool)
    (W : Option ℕ) (s : ℕ) (out : Array Point) (n : ℕ) :
    conicLoop cs cps H all W false s out (n + 1) = conicLoop cs cps H all W false (s + 1)
      (if conicSkips cps s then out
        else conicRun cs cps H all W false s (-((min H.sqrt (H / (2 * s)) : ℕ) : ℤ)) out
          (2 * min H.sqrt (H / (2 * s)) + 1)) n :=
  rfl

/-- Without the early exit, the loop of `JPoints.Fast.conicLoop` over the `n` first coordinates
`s², (s + 1)², …`, `s > 0`, appends, for each `s'`, the points over the triples `(s'², 2 s' t, t²)`
with `|t| ≤ min(⌊√H⌋, ⌊H / 2s'⌋)` and `gcd(s', |t|) = 1`, in increasing `t`. -/
private theorem toList_conicLoop_false (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) {s : ℕ}
    (hs : 0 < s) (out : Array Point) (n : ℕ) :
    (conicLoop cs (conicPrimes cs) H all W false s out n).toList = out.toList ++
      ((List.range n).map (· + s)).flatMap fun s' ↦
        ((BruteForce.intRange (min H.sqrt (H / (2 * s')))).filterMap fun t : ℤ ↦
          if natGcd s' t.natAbs = 1 then some (((s' * s' : ℕ) : ℤ), 2 * s' * t, t * t)
          else none).flatMap fun (a, b, c) ↦ exactPoints cs H all W a b c := by
  induction n generalizing s out with
  | zero => simp [conicLoop]
  | succ n ih =>
    rw [conicLoop_false_succ, ih (Nat.succ_pos s), toList_ite_conicSkips cs H all W hs,
      List.range_succ_eq_map (n := n), List.map_cons, List.flatMap_cons, List.append_assoc,
      List.map_map, Nat.zero_add]
    congr 3
    exact List.map_congr_left fun x _ ↦ by simp only [Function.comp_apply]; lia

/-- The conic pass without the early exit appends the points over the triples of
`JPoints.BruteForce.boxTriples H` on the conic `b² = 4ac`, in their order: `(0, 0, 1)` for `H ≥ 1`,
then those of the double points (`JPoints.conicTriples_eq`), each row in increasing `t`. -/
theorem toList_conicPass_false (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ)
    (out : Array Point) :
    (conicPass cs H all W false out).toList = out.toList ++
      ((BruteForce.boxTriples H).filter fun (a, b, c) ↦ b * b == 4 * a * c).flatMap
        fun (a, b, c) ↦ exactPoints cs H all W a b c := by
  rw [BruteForce.filter_boxTriples_eq_conicTriples, conicPass,
    toList_conicLoop_false cs H all W Nat.one_pos, JPoints.conicTriples_eq, doubleTriples,
    List.range'_eq_map_range, List.flatMap_append, List.flatMap_map, List.flatMap_assoc,
    ← List.append_assoc]
  congr 1
  · split_ifs <;> simp [pushPoints]
  · rw [List.flatMap_map]
    refine List.flatMap_congr fun s _ ↦ ?_
    rw [Nat.add_comm 1 s, doubleRow_eq_filterMap H (Nat.succ_pos s)]

/-- With the early exit, a run of `JPoints.Fast.conicRun` has the first point of the run without
it: it stops when `out` is not empty, and until then it takes the same steps, which only append to
`out` (`JPoints.Fast.toList_conicRun_false`). -/
private theorem head?_conicRun_true (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) {s : ℕ}
    (hs : 0 < s) (t : ℤ) (out : Array Point) (n : ℕ) :
    (conicRun cs (conicPrimes cs) H all W true s t out n).toList.head? =
      (conicRun cs (conicPrimes cs) H all W false s t out n).toList.head? := by
  induction n generalizing t out with
  | zero => rfl
  | succ n ih =>
    cases h : out.isEmpty
    · rw [conicRun, toList_conicRun_false cs H all W hs,
        List.head?_append_of_ne_nil _ (by simpa using h)]
      simp [h]
    · rw [conicRun, conicRun]
      simp only [h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _

/-- With the early exit, the loop of `JPoints.Fast.conicLoop` has the first point of the loop
without it: it stops when `out` is not empty, its runs have the first points of the full runs
(`JPoints.Fast.head?_conicRun_true`), and the full loop only appends to them
(`JPoints.Fast.toList_conicLoop_false`). -/
private theorem head?_conicLoop_true (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) {s : ℕ}
    (hs : 0 < s) (out : Array Point) (n : ℕ) :
    (conicLoop cs (conicPrimes cs) H all W true s out n).toList.head? =
      (conicLoop cs (conicPrimes cs) H all W false s out n).toList.head? := by
  induction n generalizing s out with
  | zero => rfl
  | succ n ih =>
    cases h : out.isEmpty
    · rw [conicLoop, toList_conicLoop_false cs H all W hs,
        List.head?_append_of_ne_nil _ (by simpa using h)]
      simp [h]
    · rw [conicLoop, conicLoop_false_succ]
      simp only [h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih (Nat.succ_pos s), toList_conicLoop_false cs H all W (Nat.succ_pos s),
        toList_conicLoop_false cs H all W (Nat.succ_pos s), List.head?_append, List.head?_append]
      split_ifs
      · rfl
      · rw [head?_conicRun_true cs H all W hs]

/-- The conic pass with the early exit has the first point of the full pass: it stops as soon as
`out` is not empty, and until then it takes the same steps, which only append to `out`. -/
theorem head?_conicPass_true (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ)
    (out : Array Point) :
    (conicPass cs H all W true out).toList.head? =
      (conicPass cs H all W false out).toList.head? :=
  head?_conicLoop_true cs H all W Nat.one_pos ..

end Fast

end JPoints

end
