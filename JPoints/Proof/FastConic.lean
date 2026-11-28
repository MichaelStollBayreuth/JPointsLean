/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Search

import JPoints.Proof.BruteForce
import JPoints.Proof.Order
import JPoints.Proof.Reference
import Mathlib.Algebra.Order.Ring.Abs

/-!
# The conic pass of the fast search

The conic pass `JPoints.Fast.conicPass` lists the points over the triples of
`JPoints.BruteForce.boxTriples H` on the conic `b² = 4ac`, which are those of
`JPoints.conicTriples H`: `(0, 0, 1)` for `H ≥ 1`, then the triples `(s², 2 s t, t²)` of the double
points (`JPoints.conicTriples_eq`), each row `JPoints.doubleRow H s` over the `t` with
`|t| ≤ min(⌊√H⌋, ⌊H / 2s⌋)` coprime to `s` in increasing order, as the loops of the pass take them,
where `JPoints.Fast.natGcd` is `Nat.gcd` (`JPoints.Fast.natGcd_eq_gcd`). Without its early exit the
pass appends the points over these triples in their order (`JPoints.Fast.toList_conicPass_false`);
with it, it stops as soon as there is a point, and its steps until then are those of the full pass,
which only append, so that it has the first point of the full pass
(`JPoints.Fast.head?_conicPass_true`).

## Main statements

* `JPoints.Fast.natGcd_eq_gcd`: Euclid's algorithm of the fast search computes the gcd.
* `JPoints.Fast.toList_conicPass_false`: the conic pass lists the points over the triples of the
  box on the conic.
* `JPoints.Fast.head?_conicPass_true`: with its early exit, it has the first of these points.
-/

@[expose] public section

namespace JPoints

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

/-- Without the early exit, the run of `JPoints.Fast.conicRun` over the `n` integers `t, t + 1, …`
appends the points over the triples `(s², 2 s u, u²)` with `gcd(s, |u|) = 1`, in this order. -/
private theorem toList_conicRun_false (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) (s : ℕ)
    (t : ℤ) (out : Array Point) (n : ℕ) :
    (conicRun cs H all W false s t out n).toList = out.toList ++
      (((List.range n).map fun i : ℕ ↦ t + i).filterMap fun u : ℤ ↦
        if natGcd s u.natAbs = 1 then some (((s * s : ℕ) : ℤ), 2 * s * u, u * u) else none).flatMap
        fun (a, b, c) ↦ exactPoints cs H all W a b c := by
  induction n generalizing t out with
  | zero => simp [conicRun]
  | succ n ih =>
    rw [conicRun, map_range_succ_add, List.filterMap_cons]
    by_cases h : natGcd s t.natAbs = 1 <;> simp [h, ih, pushPoints]

private theorem map_range_neg_add_eq_intRange (T : ℕ) :
    (List.range (2 * T + 1)).map (fun i : ℕ ↦ -(T : ℤ) + i) = BruteForce.intRange T :=
  List.map_congr_left fun _ _ ↦ neg_add_eq_sub _ _

private theorem conicLoop_false_succ (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) (s : ℕ)
    (out : Array Point) (n : ℕ) :
    conicLoop cs H all W false s out (n + 1) = conicLoop cs H all W false (s + 1)
      (conicRun cs H all W false s (-((min H.sqrt (H / (2 * s)) : ℕ) : ℤ)) out
        (2 * min H.sqrt (H / (2 * s)) + 1)) n :=
  rfl

/-- Without the early exit, the loop of `JPoints.Fast.conicLoop` over the `n` first coordinates
`s², (s + 1)², …` appends, for each `s'`, the points over the triples `(s'², 2 s' t, t²)` with
`|t| ≤ min(⌊√H⌋, ⌊H / 2s'⌋)` and `gcd(s', |t|) = 1`, in increasing `t`. -/
private theorem toList_conicLoop_false (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) (s : ℕ)
    (out : Array Point) (n : ℕ) :
    (conicLoop cs H all W false s out n).toList = out.toList ++
      ((List.range n).map (· + s)).flatMap fun s' ↦
        ((BruteForce.intRange (min H.sqrt (H / (2 * s')))).filterMap fun t : ℤ ↦
          if natGcd s' t.natAbs = 1 then some (((s' * s' : ℕ) : ℤ), 2 * s' * t, t * t)
          else none).flatMap fun (a, b, c) ↦ exactPoints cs H all W a b c := by
  induction n generalizing s out with
  | zero => simp [conicLoop]
  | succ n ih =>
    rw [conicLoop_false_succ, ih, toList_conicRun_false, map_range_neg_add_eq_intRange,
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
  rw [BruteForce.filter_boxTriples_eq_conicTriples, conicPass, toList_conicLoop_false,
    JPoints.conicTriples_eq, doubleTriples, List.range'_eq_map_range, List.flatMap_append,
    List.flatMap_map, List.flatMap_assoc, ← List.append_assoc]
  congr 1
  · split_ifs <;> simp [pushPoints]
  · rw [List.flatMap_map]
    refine List.flatMap_congr fun s _ ↦ ?_
    rw [Nat.add_comm 1 s, doubleRow_eq_filterMap H (Nat.succ_pos s)]

/-- With the early exit, a run of `JPoints.Fast.conicRun` has the first point of the run without
it: it stops when `out` is not empty, and until then it takes the same steps, which only append to
`out` (`JPoints.Fast.toList_conicRun_false`). -/
private theorem head?_conicRun_true (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) (s : ℕ)
    (t : ℤ) (out : Array Point) (n : ℕ) :
    (conicRun cs H all W true s t out n).toList.head? =
      (conicRun cs H all W false s t out n).toList.head? := by
  induction n generalizing t out with
  | zero => rfl
  | succ n ih =>
    cases h : out.isEmpty
    · rw [conicRun, toList_conicRun_false, List.head?_append_of_ne_nil _ (by simpa using h)]
      simp [h]
    · rw [conicRun, conicRun]
      simp only [h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _

/-- With the early exit, the loop of `JPoints.Fast.conicLoop` has the first point of the loop
without it: it stops when `out` is not empty, its runs have the first points of the full runs
(`JPoints.Fast.head?_conicRun_true`), and the full loop only appends to them
(`JPoints.Fast.toList_conicLoop_false`). -/
private theorem head?_conicLoop_true (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) (s : ℕ)
    (out : Array Point) (n : ℕ) :
    (conicLoop cs H all W true s out n).toList.head? =
      (conicLoop cs H all W false s out n).toList.head? := by
  induction n generalizing s out with
  | zero => rfl
  | succ n ih =>
    cases h : out.isEmpty
    · rw [conicLoop, toList_conicLoop_false, List.head?_append_of_ne_nil _ (by simpa using h)]
      simp [h]
    · rw [conicLoop, conicLoop_false_succ]
      simp only [h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih, toList_conicLoop_false, toList_conicLoop_false, List.head?_append, List.head?_append,
        head?_conicRun_true]

/-- The conic pass with the early exit has the first point of the full pass: it stops as soon as
`out` is not empty, and until then it takes the same steps, which only append to `out`. -/
theorem head?_conicPass_true (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ)
    (out : Array Point) :
    (conicPass cs H all W true out).toList.head? =
      (conicPass cs H all W false out).toList.head? :=
  head?_conicLoop_true ..

end Fast

end JPoints

end
