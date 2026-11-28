/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Region
public import JPoints.Proof.Reference
public import Mathlib.Basic.Real.Basic

import JPoints.Mathlib.Algebra.Order.BigOperators.Ring.Finset
import JPoints.Mathlib.Algebra.QuadraticDiscriminant
import JPoints.Proof.Bits
import JPoints.Proof.Poly
import JPoints.Proof.RealRegion

/-!
# The real region of the fast search

The reals of an interval of the region are the `t` with `pl / 2 ^ sl ≤ t` unless it is open below
and `t ≤ ph / 2 ^ sh` unless it is open above (`JPoints.Fast.NegInterval.toSet`), an
order-connected set. The checks of `JPoints.Fast.NegInterval.check` give
`f(t) = ∑_{k < 7} f_k t ^ k < 0` on them (`JPoints.Fast.NegInterval.sum_neg_of_check`),
`f_k = cs.getD k 0`: the Taylor check of a piece by the Taylor coefficients that the repeated
divisions by `x - p` compute (`JPoints.Fast.foldr_add_eq_foldr_taylorShift`) and the bound of their
tail (`JPoints.Fast.abs_mul_foldr_le_taylorRest`), giving `JPoints.Fast.sum_neg_of_taylorNeg`; the
tail check by the dominant top coefficient (`Finset.sum_range_mul_pow_neg`), giving
`JPoints.Fast.sum_neg_of_tailBound_of_le` and `JPoints.Fast.sum_neg_of_tailBound_of_le_neg`, for a
tail piece and beyond an open end; and the coverage of the ends by the pieces
(`JPoints.Fast.sum_neg_of_negChain`).

Every integer `c` of the cut of the row `(a, b)`, `a > 0`, is `b t - a t²` at a real `t` of the
interval, by the intermediate value theorem between a point where `b t - a t²` is at most `c` (an
end of the interval, or a point beyond an open end, where `a t² - b t + c > 0` by
`quadratic_pos_of_pos_of_add_le_mul_abs`) and one where it is at least `c` (an end, or the vertex
`b / 2a`) (`JPoints.Fast.NegInterval.exists_quadratic_eq_zero_of_cutLo_le`); for `a = 0 < b`,
`c / b` lies in the interval (`JPoints.Fast.NegInterval.div_mem_toSet_of_cutLo_le`, by
`JPoints.Fast.NegInterval.div_le_div_of_cutLo_le` and
`JPoints.Fast.NegInterval.div_le_div_of_le_cutHi` at a closed end). A point over `(a, b, c)` would
make `f` at least `0` there (`JPoints.sum_nonneg_of_hasPointOver`,
`JPoints.eval_poly_div_nonneg_of_hasPointOver`), so that no point lies over the triples of a cut
(`JPoints.Fast.not_hasPointOver_of_cutLo_le`).

The cut of a row in `Int64` words is the cut in `Int` for `0 ≤ a ≤ 2 ^ 26` and `|b| ≤ 2 ^ 26`
(`JPoints.Fast.RegionEnds.toInt_cutLo`, `JPoints.Fast.RegionEnds.toInt_cutHi`), since the products
of the ring operations are at most `2 ^ 61` in absolute value and an open end of a cut is
`∓ 2 ^ 62` (`JPoints.Fast.cutBound`), and the cut is at most `2 ^ 62` in absolute value
(`JPoints.Fast.NegInterval.abs_cutLo_le`, `JPoints.Fast.NegInterval.abs_cutHi_le`).

## Main definitions

* `JPoints.Fast.NegInterval.toSet`: the reals of an interval of the region.

## Main statements

* `JPoints.Fast.check_of_mem_negIntervals`: the intervals of the region pass their check.
* `JPoints.Fast.NegInterval.sum_neg_of_check`: `f < 0` on a checked interval.
* `JPoints.Fast.not_hasPointOver_of_cutLo_le`: no point lies over the triples of a cut.
* `JPoints.Fast.RegionEnds.toInt_cutLo`, `JPoints.Fast.RegionEnds.toInt_cutHi`: the cut in `Int64`.
* `JPoints.Fast.NegInterval.abs_cutLo_le`, `JPoints.Fast.NegInterval.abs_cutHi_le`: the bounds of
  the cut.

## Implementation notes

The values of a list of coefficients `g` in increasing degree are those of Horner's rule,
`g.foldr (fun c s ↦ c + x * s) 0`, the form in which `JPoints.Fast.divLinear` divides. The facts
about `Int64` that Lean core lacks, an arithmetic shift by `k < 64`
(`Int64.toInt_shiftRight_ofNat`) and `min` and `max` (`Int64.toInt_min`, `Int64.toInt_max`), are in
`JPoints.Proof.Bits`. The products of the cut are mapped to `Int64` by `Int64.ofInt`, a ring
homomorphism, so that only the values that a shift, a division or a comparison reads need a bound.
-/

@[expose] public section

namespace JPoints.Fast

/-! ### Horner's rule -/

/-- The division of `JPoints.Fast.divLinear` by `x - p`: `g(x) = (x - p) q(x) + r` for the values
by Horner's rule, over any commutative ring. -/
private theorem foldr_eq_divLinear {R : Type*} [CommRing R] (p : ℤ) (g : List ℤ) (x : R) :
    g.foldr (fun (c : ℤ) s ↦ c + x * s) 0 =
      (x - p) * (divLinear p g).2.foldr (fun (c : ℤ) s ↦ c + x * s) 0 + (divLinear p g).1 := by
  fun_induction divLinear p g with
  | case1 => simp
  | case2 g₀ => simp
  | case3 g₀ g₁ gs rq ih =>
    simp only [List.foldr_cons, rq] at ih ⊢
    rw [ih]
    push_cast
    ring

private theorem length_divLinear_snd (p : ℤ) (g : List ℤ) :
    (divLinear p g).2.length = g.length - 1 := by
  fun_induction divLinear p g with
  | case1 => rfl
  | case2 g₀ => rfl
  | case3 g₀ g₁ gs rq ih => simp [rq, ih]

/-- The Taylor coefficients of `JPoints.Fast.taylorShift` at `p`: `g(p + u) = ∑_j U_j u ^ j` when
`g` has at most `n` coefficients, by the repeated divisions by `x - p` of
`JPoints.Fast.divLinear`. -/
theorem foldr_add_eq_foldr_taylorShift {R : Type*} [CommRing R] (p : ℤ) {n : ℕ} {g : List ℤ}
    (hn : g.length ≤ n) (u : R) :
    g.foldr (fun (c : ℤ) s ↦ c + (p + u) * s) 0 =
      (taylorShift p n g).foldr (fun (c : ℤ) s ↦ c + u * s) 0 := by
  induction n generalizing g with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn), taylorShift]
  | succ n ih =>
    rw [taylorShift, List.foldr_cons, foldr_eq_divLinear p, add_sub_cancel_left,
      ih (by rw [length_divLinear_snd]; lia), add_comm]

/-- The bound `JPoints.Fast.taylorRest us q` of `|∑_{j ≥ 1} U_j u ^ j|` for `|u| ≤ q`, the
coefficients `us = [U_0, U_1, …]`, over any linearly ordered commutative ring. -/
theorem abs_mul_foldr_le_taylorRest {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (us : List ℤ) {q : ℤ} {u : R} (hu : |u| ≤ q) :
    |u * us.tail.foldr (fun (c : ℤ) s ↦ c + u * s) 0| ≤ taylorRest us q := by
  have hq : (0 : R) ≤ q := (abs_nonneg u).trans hu
  rw [taylorRest]
  induction us.tail with
  | nil => simp
  | cons c l ih =>
    rw [List.foldr_cons, List.foldr_cons, abs_mul]
    push_cast at ih ⊢
    exact mul_le_mul hu ((abs_add_le _ _).trans (add_le_add le_rfl ih)) (abs_nonneg _) hq

/-- The scaled coefficients of `JPoints.Fast.scaledCoeffs`: `g(2 ^ s t) = 2 ^ (6 s) f(t)`. -/
private theorem foldr_scaledCoeffs {R : Type*} [CommRing R] (cs : List ℤ) (s : ℕ) (t : R) :
    (scaledCoeffs cs s).foldr (fun (c : ℤ) x ↦ c + 2 ^ s * t * x) 0 =
      2 ^ (6 * s) * ∑ k ∈ Finset.range 7, (cs.getD k 0 : R) * t ^ k := by
  simp only [scaledCoeffs, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.foldr_append, List.foldr_cons, List.foldr_nil,
    Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

private theorem length_scaledCoeffs (cs : List ℤ) (s : ℕ) : (scaledCoeffs cs s).length = 7 := by
  simp [scaledCoeffs]

/-! ### The checks -/

/-- The Taylor check: `2 ^ (6 s) f(t) = U_0 + ∑_{j ≥ 1} U_j u ^ j` at `u = 2 ^ s t - p`, at most
`U_0 + JPoints.Fast.taylorRest us q < 0`. -/
theorem sum_neg_of_taylorNeg {cs : List ℤ} {p q : ℤ} {s : ℕ} (h : taylorNeg cs p q s = true)
    {t : ℝ} (ht : |2 ^ s * t - p| ≤ q) : ∑ k ∈ Finset.range 7, (cs.getD k 0 : ℝ) * t ^ k < 0 := by
  have key := foldr_add_eq_foldr_taylorShift p (length_scaledCoeffs cs s).le (2 ^ s * t - p)
  rw [add_sub_cancel, foldr_scaledCoeffs] at key
  obtain ⟨r, rest, hus⟩ : ∃ r rest, taylorShift p 7 (scaledCoeffs cs s) = r :: rest := ⟨_, _, rfl⟩
  have hb := abs_mul_foldr_le_taylorRest (r :: rest) ht
  simp only [taylorNeg, hus, Bool.and_eq_true, decide_eq_true_eq, List.headD_cons] at h
  rw [hus, List.foldr_cons] at key
  rw [List.tail_cons] at hb
  refine neg_of_mul_neg_right (key.trans_lt ?_) (by positivity)
  have := (Int.cast_lt (R := ℝ)).mpr h.2
  push_cast at this
  linarith [le_abs_self ((2 ^ s * t - p) * rest.foldr (fun (c : ℤ) x ↦ c + (2 ^ s * t - p) * x) 0)]

-- What `JPoints.Fast.tailBound` says, over `ℝ`.
private theorem lt_and_sum_lt_of_tailBound {cs : List ℤ} {n r : ℕ} (h : tailBound cs n r = true) :
    n < 7 ∧ (∀ k < 7, n < k → (cs.getD k 0 : ℝ) = 0) ∧
      ∑ k ∈ Finset.range n, |(cs.getD k 0 : ℝ)| * (2 ^ r) ^ k <
        |(cs.getD n 0 : ℝ)| * (2 ^ r) ^ n := by
  simp only [tailBound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hn, hz⟩, hs⟩ := h
  refine ⟨hn, fun k hk hnk ↦ by rw [(hz k hk).resolve_left (by lia), Int.cast_zero], ?_⟩
  have := (Nat.cast_lt (α := ℝ)).mpr (show ∑ k ∈ Finset.range n,
    (cs.getD k 0).natAbs * 2 ^ (r * k) < (cs.getD n 0).natAbs * 2 ^ (r * n) from hs)
  push_cast [pow_mul, Nat.cast_natAbs, Int.cast_abs] at this
  exact this

theorem sum_neg_of_tailBound_of_le {cs : List ℤ} {n r : ℕ} (h : tailBound cs n r = true)
    (hn : cs.getD n 0 < 0) {t : ℝ} (ht : 2 ^ r ≤ t) :
    ∑ k ∈ Finset.range 7, (cs.getD k 0 : ℝ) * t ^ k < 0 :=
  have ⟨h7, hz, hs⟩ := lt_and_sum_lt_of_tailBound h
  Finset.sum_range_mul_pow_neg h7 hz (by positivity) ht hs (mod_cast hn)

/-- The tail check below `-2 ^ r`: the tail check above `2 ^ r` for `f(-t)`, whose coefficients
are `(-1) ^ k f_k`. -/
theorem sum_neg_of_tailBound_of_le_neg {cs : List ℤ} {n r : ℕ} (h : tailBound cs n r = true)
    (hn : (-1) ^ n * cs.getD n 0 < 0) {t : ℝ} (ht : t ≤ -2 ^ r) :
    ∑ k ∈ Finset.range 7, (cs.getD k 0 : ℝ) * t ^ k < 0 := by
  obtain ⟨h7, hz, hs⟩ := lt_and_sum_lt_of_tailBound h
  have key := Finset.sum_range_mul_pow_neg (φ := fun k ↦ (-1) ^ k * (cs.getD k 0 : ℝ))
    (r := 2 ^ r) (t := -t) h7 (fun k hk hnk ↦ by rw [hz k hk hnk, mul_zero]) (by positivity)
    (by linarith) (by simpa using hs) (mod_cast hn)
  convert key using 2 with k
  rw [neg_pow t, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private theorem mul_two_pow_sub_div {m : ℤ} {k s : ℕ} (hk : k ≤ s) :
    ((m * 2 ^ (s - k) : ℤ) : ℝ) / 2 ^ s = m / 2 ^ k := by
  push_cast
  rw [← pow_sub_mul_pow (2 : ℝ) hk, mul_comm (2 ^ (s - k) : ℝ),
    mul_div_mul_right _ _ (by positivity)]

/-- The check of a piece: on the common exponent `s`, the Taylor check of
`[nx / 2 ^ s, ny / 2 ^ s]` at its midpoint, or the tail check beyond `± 2 ^ r`. -/
private theorem sum_neg_of_pieceNeg {cs : List ℤ} {n r : ℕ} {x y : ℤ × ℕ}
    (h : pieceNeg cs n r x y = true) {t : ℝ} (hx : (x.1 : ℝ) / 2 ^ x.2 ≤ t)
    (hy : t ≤ (y.1 : ℝ) / 2 ^ y.2) :
    ∑ k ∈ Finset.range 7, (cs.getD k 0 : ℝ) * t ^ k < 0 := by
  simp only [pieceNeg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have h2 : (0 : ℝ) < 2 ^ max x.2 y.2 := by positivity
  rw [← mul_two_pow_sub_div (le_max_left x.2 y.2), div_le_iff₀' h2] at hx
  rw [← mul_two_pow_sub_div (le_max_right x.2 y.2), le_div_iff₀' h2] at hy
  push_cast at hx hy
  obtain ⟨-, h | ⟨ht, ⟨hn, hr⟩ | ⟨hn, hr⟩⟩⟩ := h
  · refine sum_neg_of_taylorNeg h (abs_le.mpr ?_)
    push_cast [pow_succ]
    constructor <;> linarith
  · refine sum_neg_of_tailBound_of_le ht hn (le_of_mul_le_mul_left ?_ h2)
    have := (Int.cast_le (R := ℝ)).mpr hr
    push_cast [pow_add] at this
    linarith
  · refine sum_neg_of_tailBound_of_le_neg ht hn (le_of_mul_le_mul_left ?_ h2)
    have := (Int.cast_le (R := ℝ)).mpr hr
    push_cast [pow_add] at this
    linarith

/-- The check of a chain of at least two breakpoints covers the reals from the first to the last:
each such real lies on a piece between two consecutive breakpoints. -/
theorem sum_neg_of_negChain {cs : List ℤ} {n r : ℕ} {bs : List (ℤ × ℕ)} (hb : 2 ≤ bs.length)
    (h : negChain cs n r bs = true) {t : ℝ}
    (h₁ : ((bs.headD (0, 0)).1 : ℝ) / 2 ^ (bs.headD (0, 0)).2 ≤ t)
    (h₂ : t ≤ ((bs.getLastD (0, 0)).1 : ℝ) / 2 ^ (bs.getLastD (0, 0)).2) :
    ∑ k ∈ Finset.range 7, (cs.getD k 0 : ℝ) * t ^ k < 0 := by
  fun_induction negChain cs n r bs with
  | case1 x y rest ih =>
    rw [Bool.and_eq_true] at h
    by_cases hy : t ≤ (y.1 : ℝ) / 2 ^ y.2
    · exact sum_neg_of_pieceNeg h.1 h₁ hy
    obtain _ | ⟨z, rest⟩ := rest
    · exact absurd h₂ hy
    · exact ih (by simp) h.2 (not_le.mp hy).le (by simpa [List.getLastD_cons] using h₂)
  | case2 bs hbs =>
    obtain _ | ⟨x, _ | ⟨y, rest⟩⟩ := bs
    · simp at hb
    · simp at hb
    · exact absurd rfl (hbs x y rest)

private theorem dyadicLE_iff {x y : ℤ × ℕ} :
    dyadicLE x y = true ↔ (x.1 : ℝ) / 2 ^ x.2 ≤ y.1 / 2 ^ y.2 := by
  rw [dyadicLE, decide_eq_true_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

private theorem NegInterval.check_eq_true_iff {cs : List ℤ} {e : NegInterval} :
    e.check cs = true ↔ 2 ≤ e.breaks.length ∧ negChain cs e.deg e.tail e.breaks = true ∧
      dyadicLE (e.breaks.headD (0, 0)) (e.pl, e.sl) = true ∧
      dyadicLE (e.pl, e.sl) (e.ph, e.sh) = true ∧
      dyadicLE (e.ph, e.sh) (e.breaks.getLastD (0, 0)) = true ∧ e.pl.natAbs ≤ 2 ^ 17 ∧
      e.ph.natAbs ≤ 2 ^ 17 ∧ e.sl ≤ 17 ∧ e.sh ≤ 17 ∧
      (e.openLo = true → tailBound cs e.deg e.tail = true ∧ (-1) ^ e.deg * cs.getD e.deg 0 < 0 ∧
        dyadicLE (e.pl, e.sl) (-2 ^ e.tail, 0) = true) ∧
      (e.openHi = true → tailBound cs e.deg e.tail = true ∧ cs.getD e.deg 0 < 0 ∧
        dyadicLE (2 ^ e.tail, 0) (e.ph, e.sh) = true) := by
  simp only [NegInterval.check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, and_assoc, Bool.eq_false_iff, ← imp_iff_not_or]

/-- The reals of the interval `e`: those at least `pl / 2 ^ sl` unless `e` is open below, and at
most `ph / 2 ^ sh` unless it is open above. -/
def NegInterval.toSet (e : NegInterval) : Set ℝ :=
  {t | (e.openLo = true ∨ (e.pl : ℝ) / 2 ^ e.sl ≤ t) ∧
    (e.openHi = true ∨ t ≤ (e.ph : ℝ) / 2 ^ e.sh)}

theorem NegInterval.ordConnected_toSet (e : NegInterval) : e.toSet.OrdConnected :=
  ⟨fun _ hx _ hy _ hz ↦ ⟨hx.1.imp_right (·.trans hz.1), hy.2.imp_right hz.2.trans⟩⟩

theorem NegInterval.left_mem_toSet {e : NegInterval}
    (h : (e.pl : ℝ) / 2 ^ e.sl ≤ e.ph / 2 ^ e.sh) : (e.pl : ℝ) / 2 ^ e.sl ∈ e.toSet :=
  ⟨.inr le_rfl, .inr h⟩

theorem NegInterval.right_mem_toSet {e : NegInterval}
    (h : (e.pl : ℝ) / 2 ^ e.sl ≤ e.ph / 2 ^ e.sh) : (e.ph : ℝ) / 2 ^ e.sh ∈ e.toSet :=
  ⟨.inr h, .inr le_rfl⟩

/-- Above the upper end of a checked interval that is open above, the tail check gives `f < 0`. -/
private theorem NegInterval.sum_neg_of_openHi {cs : List ℤ} {e : NegInterval}
    (he : e.check cs = true) (ho : e.openHi = true) {t : ℝ} (ht : (e.ph : ℝ) / 2 ^ e.sh < t) :
    ∑ k ∈ Finset.range 7, (cs.getD k 0 : ℝ) * t ^ k < 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := NegInterval.check_eq_true_iff.1 he
  obtain ⟨hb, hn, hr⟩ := h ho
  have := dyadicLE_iff.mp hr
  push_cast at this
  exact sum_neg_of_tailBound_of_le hb hn (by linarith)

/-- Below the lower end of a checked interval that is open below, the tail check gives `f < 0`. -/
private theorem NegInterval.sum_neg_of_openLo {cs : List ℤ} {e : NegInterval}
    (he : e.check cs = true) (ho : e.openLo = true) {t : ℝ} (ht : t < (e.pl : ℝ) / 2 ^ e.sl) :
    ∑ k ∈ Finset.range 7, (cs.getD k 0 : ℝ) * t ^ k < 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := NegInterval.check_eq_true_iff.1 he
  obtain ⟨hb, hn, hr⟩ := h ho
  have := dyadicLE_iff.mp hr
  push_cast at this
  exact sum_neg_of_tailBound_of_le_neg hb hn (by linarith)

/-- The ends of a checked interval lie between the first and the last breakpoint of a chain of
pieces that pass their checks (`JPoints.Fast.sum_neg_of_negChain`), and beyond an open end the
tail check gives `f < 0` (`JPoints.Fast.sum_neg_of_tailBound_of_le`,
`JPoints.Fast.sum_neg_of_tailBound_of_le_neg`). -/
theorem NegInterval.sum_neg_of_check {cs : List ℤ} {e : NegInterval} (he : e.check cs = true)
    {t : ℝ} (ht : t ∈ e.toSet) : ∑ k ∈ Finset.range 7, (cs.getD k 0 : ℝ) * t ^ k < 0 := by
  obtain ⟨h2, hc, hlo, -, hhi, -⟩ := NegInterval.check_eq_true_iff.1 he
  rcases lt_or_ge t ((e.pl : ℝ) / 2 ^ e.sl) with hl | hl
  · exact e.sum_neg_of_openLo he (ht.1.resolve_right hl.not_ge) hl
  rcases le_or_gt t ((e.ph : ℝ) / 2 ^ e.sh) with hh | hh
  · exact sum_neg_of_negChain h2 hc ((dyadicLE_iff.mp hlo).trans hl)
      (hh.trans (dyadicLE_iff.mp hhi))
  · exact e.sum_neg_of_openHi he (ht.2.resolve_right hh.not_ge) hh

private theorem NegInterval.div_le_div_of_check {cs : List ℤ} {e : NegInterval}
    (he : e.check cs = true) :
    (e.pl : ℝ) / 2 ^ e.sl ≤ e.ph / 2 ^ e.sh :=
  have ⟨_, _, _, h, _⟩ := NegInterval.check_eq_true_iff.1 he
  dyadicLE_iff.mp h

/-- Every interval of the region passed its check. -/
theorem check_of_mem_negIntervals {cs : List ℤ} {H : ℕ} {e : NegInterval}
    (h : e ∈ negIntervals cs H) : e.check cs = true :=
  (List.mem_filter.mp (List.mem_of_mem_take h)).2

/-! ### The cut of a row -/

private theorem neg_ediv_neg_le_iff {N D c : ℤ} (hD : 0 < D) : -((-N) / D) ≤ c ↔ N ≤ c * D := by
  rw [neg_le, Int.le_ediv_iff_mul_le hD]
  constructor <;> intro h <;> lia

private theorem mul_div_sub_mul_div_sq (a b p : ℤ) (s : ℕ) :
    (b : ℝ) * (p / 2 ^ s) - a * (p / 2 ^ s) ^ 2 =
      ((p * (b * 2 ^ s - a * p) : ℤ) : ℝ) / 2 ^ (2 * s) := by
  push_cast
  field

private theorem sub_le_of_neg_ediv_neg_le {a b c p : ℤ} {s : ℕ}
    (h : -((-(p * (b * 2 ^ s - a * p))) / 2 ^ (2 * s)) ≤ c) :
    (b : ℝ) * (p / 2 ^ s) - a * (p / 2 ^ s) ^ 2 ≤ c := by
  rw [mul_div_sub_mul_div_sq, div_le_iff₀ (by positivity)]
  exact_mod_cast (neg_ediv_neg_le_iff (by positivity)).mp h

private theorem le_sub_of_le_ediv {a b c p : ℤ} {s : ℕ}
    (h : c ≤ p * (b * 2 ^ s - a * p) / 2 ^ (2 * s)) :
    (c : ℝ) ≤ b * (p / 2 ^ s) - a * (p / 2 ^ s) ^ 2 := by
  rw [mul_div_sub_mul_div_sq, le_div_iff₀ (by positivity)]
  exact_mod_cast (Int.le_ediv_iff_mul_le (by positivity)).mp h

private theorem le_sub_of_le_ediv_four_mul {a b c : ℤ} (ha : 0 < a) (h : c ≤ b * b / (4 * a)) :
    (c : ℝ) ≤ b * (b / (2 * a)) - a * (b / (2 * a)) ^ 2 := by
  have ha' : (0 : ℝ) < a := mod_cast ha
  have hc : (c : ℝ) * (4 * a) ≤ b * b := mod_cast (Int.le_ediv_iff_mul_le (by lia)).mp h
  calc (c : ℝ) = c * (4 * a) / (4 * a) := by field
    _ ≤ b * b / (4 * a) := by gcongr
    _ = b * (b / (2 * a)) - a * (b / (2 * a)) ^ 2 := by field

/-- On an interval with an open end, `b t - a t²` is at most any `c` for `a > 0` at some `t` of
the interval far beyond that end (`quadratic_pos_of_pos_of_add_le_mul_abs`). -/
private theorem NegInterval.exists_mem_toSet_sub_le {e : NegInterval}
    (hle : (e.pl : ℝ) / 2 ^ e.sl ≤ e.ph / 2 ^ e.sh) (ho : (e.openLo || e.openHi) = true)
    {a b : ℤ} (ha : 0 < a) (c : ℝ) : ∃ t ∈ e.toSet, (b : ℝ) * t - a * t ^ 2 ≤ c := by
  suffices ∃ t ∈ e.toSet, |(b : ℝ)| + |c| + a ≤ |t| by
    obtain ⟨t, ht, h⟩ := this
    have := quadratic_pos_of_pos_of_add_le_mul_abs (b := -(b : ℝ)) (mod_cast ha : (0 : ℝ) < a)
      ((abs_neg (b : ℝ)).symm ▸
        h.trans (le_mul_of_one_le_left (abs_nonneg t) (mod_cast ha : (1 : ℝ) ≤ a)))
    exact ⟨t, ht, by linarith⟩
  rcases Bool.or_eq_true _ _ ▸ ho with ho | ho
  · exact ⟨min (e.pl / 2 ^ e.sl) (-(|(b : ℝ)| + |c| + a)),
      ⟨.inl ho, .inr ((min_le_left _ _).trans hle)⟩,
      (le_neg.mpr (min_le_right _ _)).trans (neg_le_abs _)⟩
  · exact ⟨max (e.ph / 2 ^ e.sh) (|(b : ℝ)| + |c| + a),
      ⟨.inr (hle.trans (le_max_left _ _)), .inl ho⟩, (le_max_right _ _).trans (le_abs_self _)⟩

private theorem exists_sub_le_of_cutLo_le {e : NegInterval}
    (hle : (e.pl : ℝ) / 2 ^ e.sl ≤ e.ph / 2 ^ e.sh) {a b c : ℤ} (ha : 0 < a)
    (h : e.cutLo a b ≤ c) : ∃ t ∈ e.toSet, (b : ℝ) * t - a * t ^ 2 ≤ c := by
  rw [NegInterval.cutLo, ite_eq_left ha] at h
  split_ifs at h with ho
  · exact e.exists_mem_toSet_sub_le hle ho ha c
  rcases min_le_iff.mp h with h | h
  · exact ⟨_, e.left_mem_toSet hle, sub_le_of_neg_ediv_neg_le h⟩
  · exact ⟨_, e.right_mem_toSet hle, sub_le_of_neg_ediv_neg_le h⟩

private theorem exists_le_sub_of_le_cutHi {e : NegInterval}
    (hle : (e.pl : ℝ) / 2 ^ e.sl ≤ e.ph / 2 ^ e.sh) {a b c : ℤ} (ha : 0 < a)
    (h : c ≤ e.cutHi a b) : ∃ t ∈ e.toSet, (c : ℝ) ≤ b * t - a * t ^ 2 := by
  rw [NegInterval.cutHi, ite_eq_left ha] at h
  split_ifs at h with hv
  · have ha' : (0 : ℝ) < 2 * a := by positivity
    refine ⟨_, ⟨hv.1.imp_right fun hv ↦ ?_, hv.2.imp_right fun hv ↦ ?_⟩,
      le_sub_of_le_ediv_four_mul ha h⟩
    · rw [div_le_div_iff₀ (by positivity) ha']
      exact_mod_cast (by linarith : e.pl * (2 * a) ≤ b * 2 ^ e.sl)
    · rw [div_le_div_iff₀ ha' (by positivity)]
      exact_mod_cast (by linarith : b * 2 ^ e.sh ≤ e.ph * (2 * a))
  rcases le_max_iff.mp h with h | h
  · exact ⟨_, e.left_mem_toSet hle, le_sub_of_le_ediv h⟩
  · exact ⟨_, e.right_mem_toSet hle, le_sub_of_le_ediv h⟩

/-- An integer `c` of the cut of the row `(a, b)`, `a > 0`, is `b t - a t²` at a real `t` of the
interval, by the intermediate value theorem on the reals of the interval, an order-connected set,
between a point where `b t - a t²` is at most `c` and one where it is at least `c`. -/
theorem NegInterval.exists_quadratic_eq_zero_of_cutLo_le {e : NegInterval}
    (hle : (e.pl : ℝ) / 2 ^ e.sl ≤ e.ph / 2 ^ e.sh) {a b c : ℤ} (ha : 0 < a)
    (h₁ : e.cutLo a b ≤ c) (h₂ : c ≤ e.cutHi a b) :
    ∃ t ∈ e.toSet, (a : ℝ) * t ^ 2 - b * t + c = 0 := by
  obtain ⟨t₁, ht₁, h₁⟩ := exists_sub_le_of_cutLo_le hle ha h₁
  obtain ⟨t₂, ht₂, h₂⟩ := exists_le_sub_of_le_cutHi hle ha h₂
  obtain ⟨t, ht, hg⟩ := e.ordConnected_toSet.isPreconnected.intermediate_value ht₁ ht₂
    (by fun_prop : Continuous fun t : ℝ ↦ (b : ℝ) * t - a * t ^ 2).continuousOn ⟨h₁, h₂⟩
  exact ⟨t, ht, by linarith⟩

theorem NegInterval.div_le_div_of_cutLo_le {e : NegInterval} (hl : e.openLo = false) {b c : ℤ}
    (hb : 0 < b) (h : e.cutLo 0 b ≤ c) : (e.pl : ℝ) / 2 ^ e.sl ≤ c / b := by
  simp only [NegInterval.cutLo, lt_irrefl, ↓reduceIte, true_and, hb, hl, Bool.false_eq_true] at h
  rw [div_le_div_iff₀ (by positivity) (mod_cast hb)]
  exact_mod_cast (by linarith [(neg_ediv_neg_le_iff (by positivity)).mp h] :
    e.pl * b ≤ c * 2 ^ e.sl)

theorem NegInterval.div_le_div_of_le_cutHi {e : NegInterval} (hh : e.openHi = false) {b c : ℤ}
    (hb : 0 < b) (h : c ≤ e.cutHi 0 b) : (c : ℝ) / b ≤ e.ph / 2 ^ e.sh := by
  simp only [NegInterval.cutHi, lt_irrefl, ↓reduceIte, true_and, hb, hh, Bool.false_eq_true] at h
  rw [div_le_div_iff₀ (mod_cast hb) (by positivity)]
  exact_mod_cast (by linarith [(Int.le_ediv_iff_mul_le (by positivity)).mp h] :
    c * 2 ^ e.sh ≤ e.ph * b)

/-- The cut of the row `(0, b)` puts `c / b` in the interval: at a closed end by
`JPoints.Fast.NegInterval.div_le_div_of_cutLo_le` and
`JPoints.Fast.NegInterval.div_le_div_of_le_cutHi`, at an open end trivially. -/
theorem NegInterval.div_mem_toSet_of_cutLo_le {e : NegInterval} {b c : ℤ} (hb : 0 < b)
    (h₁ : e.cutLo 0 b ≤ c) (h₂ : c ≤ e.cutHi 0 b) : (c : ℝ) / b ∈ e.toSet :=
  ⟨e.openLo.eq_false_or_eq_true.imp id fun hl ↦ e.div_le_div_of_cutLo_le hl hb h₁,
    e.openHi.eq_false_or_eq_true.imp id fun hh ↦ e.div_le_div_of_le_cutHi hh hb h₂⟩

/-- No point lies over a triple whose `c` is in the cut of the row `(a, b)` by a checked interval:
it would make `f` at least `0` at a real point of the interval, where `f < 0`. The cut is empty
unless `a > 0` or `a = 0 < b`. -/
theorem not_hasPointOver_of_cutLo_le {cs : List ℤ} (h7 : cs.length ≤ 7) {e : NegInterval}
    (he : e.check cs = true) {a b c : ℤ} (h₁ : e.cutLo a b ≤ c) (h₂ : c ≤ e.cutHi a b) :
    ¬HasPointOver cs (a, b, c) := by
  intro hp
  have hab : 0 < a ∨ a = 0 ∧ 0 < b := by
    by_contra! hn
    simp only [NegInterval.cutLo, NegInterval.cutHi] at h₁ h₂
    split_ifs at h₁ h₂ <;> lia
  rcases hab with ha | ⟨rfl, hb⟩
  · obtain ⟨t, ht, ht'⟩ :=
      e.exists_quadratic_eq_zero_of_cutLo_le (e.div_le_div_of_check he) ha h₁ h₂
    exact (e.sum_neg_of_check he ht).not_ge (sum_nonneg_of_hasPointOver ha.ne' hp ht')
  · have h := eval_poly_div_nonneg_of_hasPointOver h7 hb.ne' hp
    rw [eval_poly h7] at h
    refine (e.sum_neg_of_check he (e.div_mem_toSet_of_cutLo_le hb h₁ h₂)).not_ge ?_
    exact_mod_cast h

/-! ### The cut in `Int64` -/

private theorem bmod_eq_of_abs_le {x : ℤ} (h : |x| ≤ 2 ^ 62) : x.bmod (2 ^ 64) = x := by
  have := abs_le.mp h
  exact Int.bmod_eq_of_le (by norm_num; lia) (by norm_num; lia)

private theorem toInt_ofInt_of_abs_le {x : ℤ} (h : |x| ≤ 2 ^ 62) : (Int64.ofInt x).toInt = x := by
  have := abs_le.mp h
  exact Int64.toInt_ofInt_of_le (by lia) (by lia)

private theorem abs_mul_two_pow_le {b : ℤ} {s : ℕ} (hb : |b| ≤ 2 ^ 26) (hs : s ≤ 17) :
    |b * 2 ^ s| ≤ 2 ^ 43 := by
  rw [abs_mul, abs_pow, abs_two, show (2 : ℤ) ^ 43 = 2 ^ 26 * 2 ^ 17 by norm_num]
  gcongr
  norm_num

private theorem abs_mul_le_of_abs_le {a p : ℤ} (ha : |a| ≤ 2 ^ 26) (hp : |p| ≤ 2 ^ 17) :
    |a * p| ≤ 2 ^ 43 := by
  rw [abs_mul, show (2 : ℤ) ^ 43 = 2 ^ 26 * 2 ^ 17 by norm_num]
  gcongr

private theorem abs_mul_sub_le {p a b : ℤ} {s : ℕ} (hp : |p| ≤ 2 ^ 17) (hs : s ≤ 17)
    (ha : |a| ≤ 2 ^ 26) (hb : |b| ≤ 2 ^ 26) : |p * (b * 2 ^ s - a * p)| ≤ 2 ^ 61 := by
  rw [abs_mul, show (2 : ℤ) ^ 61 = 2 ^ 17 * (2 ^ 43 + 2 ^ 43) by norm_num]
  exact mul_le_mul hp ((abs_sub _ _).trans (add_le_add (abs_mul_two_pow_le hb hs)
    (abs_mul_le_of_abs_le ha hp))) (abs_nonneg _) (by norm_num)

private theorem abs_mul_add_mul_le {a p : ℤ} (ha : |a| ≤ 2 ^ 26) (hp : |p| ≤ 2 ^ 17) :
    |a * p + a * p| ≤ 2 ^ 62 :=
  (abs_add_le _ _).trans (by linarith [abs_mul_le_of_abs_le ha hp])

private theorem toInt_ofInt_shiftRight {x : ℤ} (h : |x| ≤ 2 ^ 62) {k : ℕ} (hk : k < 64) :
    (Int64.ofInt x >>> Int64.ofNat k).toInt = x / 2 ^ k := by
  rw [Int64.toInt_shiftRight_ofNat _ hk, toInt_ofInt_of_abs_le h]

private theorem toInt_neg_ofInt_neg_shiftRight {x : ℤ} (h : |x| ≤ 2 ^ 62) {k : ℕ} (hk : k < 64) :
    (-(Int64.ofInt (-x) >>> Int64.ofNat k)).toInt = -((-x) / 2 ^ k) := by
  rw [Int64.toInt_neg, toInt_ofInt_shiftRight (by rwa [abs_neg]) hk]
  refine bmod_eq_of_abs_le ?_
  rw [abs_neg]
  exact (Int.abs_ediv_le_abs _ _).trans (by rwa [abs_neg])

private theorem toInt_cutBound : cutBound.toInt = 2 ^ 62 := by decide

private theorem toInt_neg_cutBound : (-cutBound).toInt = -2 ^ 62 := by decide

private theorem toInt_loPos {e : NegInterval} {a b : ℤ} (hpl : |e.pl| ≤ 2 ^ 17)
    (hph : |e.ph| ≤ 2 ^ 17) (hsl : e.sl ≤ 17) (hsh : e.sh ≤ 17) (ha : |a| ≤ 2 ^ 26)
    (hb : |b| ≤ 2 ^ 26) :
    ((RegionEnds.ofNegInterval e).loPos (.ofInt a) (.ofInt b)).toInt =
      if e.openLo || e.openHi then -2 ^ 62
      else min (-((-(e.pl * (b * 2 ^ e.sl - a * e.pl))) / 2 ^ (2 * e.sl)))
        (-((-(e.ph * (b * 2 ^ e.sh - a * e.ph))) / 2 ^ (2 * e.sh))) := by
  simp only [RegionEnds.loPos, RegionEnds.ofNegInterval, ← Int64.ofInt_mul, ← Int64.ofInt_sub,
    ← Int64.ofInt_neg]
  rw [apply_ite Int64.toInt, toInt_neg_cutBound, Int64.toInt_min,
    toInt_neg_ofInt_neg_shiftRight ((abs_mul_sub_le hpl hsl ha hb).trans (by norm_num)) (by lia),
    toInt_neg_ofInt_neg_shiftRight ((abs_mul_sub_le hph hsh ha hb).trans (by norm_num)) (by lia)]

private theorem toInt_ofInt_mul_self_div {a b : ℤ} (ha : |a| ≤ 2 ^ 26) (hb : |b| ≤ 2 ^ 26) :
    (Int64.ofInt (b * b) / Int64.ofInt (4 * a)).toInt = b * b / (4 * a) := by
  have hbb : |b * b| ≤ 2 ^ 62 :=
    (abs_mul _ _).trans_le ((mul_le_mul hb hb (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have h4a : |4 * a| ≤ 2 ^ 62 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
    linarith
  rw [Int64.toInt_div, toInt_ofInt_of_abs_le hbb, toInt_ofInt_of_abs_le h4a,
    Int.tdiv_eq_ediv_of_nonneg (mul_self_nonneg b)]
  exact bmod_eq_of_abs_le ((Int.abs_ediv_le_abs _ _).trans hbb)

private theorem toInt_hiPos {e : NegInterval} {a b : ℤ} (hpl : |e.pl| ≤ 2 ^ 17)
    (hph : |e.ph| ≤ 2 ^ 17) (hsl : e.sl ≤ 17) (hsh : e.sh ≤ 17) (ha : |a| ≤ 2 ^ 26)
    (hb : |b| ≤ 2 ^ 26) :
    ((RegionEnds.ofNegInterval e).hiPos (.ofInt a) (.ofInt b)).toInt =
      if (e.openLo ∨ 2 * (a * e.pl) ≤ b * 2 ^ e.sl) ∧ (e.openHi ∨ b * 2 ^ e.sh ≤ 2 * (a * e.ph))
      then b * b / (4 * a)
      else max (e.pl * (b * 2 ^ e.sl - a * e.pl) / 2 ^ (2 * e.sl))
        (e.ph * (b * 2 ^ e.sh - a * e.ph) / 2 ^ (2 * e.sh)) := by
  have h4 : (4 : UInt64).toInt64 = Int64.ofInt 4 := rfl
  simp only [RegionEnds.hiPos, RegionEnds.ofNegInterval, h4, ← Int64.ofInt_mul, ← Int64.ofInt_sub,
    ← Int64.ofInt_add]
  rw [apply_ite Int64.toInt]
  refine if_congr ?_ (toInt_ofInt_mul_self_div ha hb) ?_
  · rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      Int64.le_iff_toInt_le, Int64.le_iff_toInt_le,
      toInt_ofInt_of_abs_le (abs_mul_add_mul_le ha hpl),
      toInt_ofInt_of_abs_le (abs_mul_add_mul_le ha hph),
      toInt_ofInt_of_abs_le ((abs_mul_two_pow_le hb hsl).trans (by norm_num)),
      toInt_ofInt_of_abs_le ((abs_mul_two_pow_le hb hsh).trans (by norm_num)), two_mul, two_mul]
  · rw [Int64.toInt_max,
      toInt_ofInt_shiftRight ((abs_mul_sub_le hpl hsl ha hb).trans (by norm_num)) (by lia),
      toInt_ofInt_shiftRight ((abs_mul_sub_le hph hsh ha hb).trans (by norm_num)) (by lia)]

private theorem toInt_loZero {e : NegInterval} {b : ℤ} (hpl : |e.pl| ≤ 2 ^ 17) (hsl : e.sl ≤ 17)
    (hb : |b| ≤ 2 ^ 26) :
    ((RegionEnds.ofNegInterval e).loZero (.ofInt b)).toInt =
      if e.openLo then -2 ^ 62 else -((-(b * e.pl)) / 2 ^ e.sl) := by
  simp only [RegionEnds.loZero, RegionEnds.ofNegInterval, ← Int64.ofInt_mul, ← Int64.ofInt_neg]
  rw [apply_ite Int64.toInt, toInt_neg_cutBound, toInt_neg_ofInt_neg_shiftRight
    ((abs_mul_le_of_abs_le hb hpl).trans (by norm_num)) (by lia)]

private theorem toInt_hiZero {e : NegInterval} {b : ℤ} (hph : |e.ph| ≤ 2 ^ 17) (hsh : e.sh ≤ 17)
    (hb : |b| ≤ 2 ^ 26) :
    ((RegionEnds.ofNegInterval e).hiZero (.ofInt b)).toInt =
      if e.openHi then 2 ^ 62 else b * e.ph / 2 ^ e.sh := by
  simp only [RegionEnds.hiZero, RegionEnds.ofNegInterval, ← Int64.ofInt_mul]
  rw [apply_ite Int64.toInt, toInt_cutBound,
    toInt_ofInt_shiftRight ((abs_mul_le_of_abs_le hb hph).trans (by norm_num)) (by lia)]

private theorem abs_le_of_check {cs : List ℤ} {e : NegInterval} (he : e.check cs = true) :
    |e.pl| ≤ 2 ^ 17 ∧ |e.ph| ≤ 2 ^ 17 ∧ e.sl ≤ 17 ∧ e.sh ≤ 17 := by
  obtain ⟨-, -, -, -, -, hpl, hph, hsl, hsh, -⟩ := NegInterval.check_eq_true_iff.1 he
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact ⟨mod_cast hpl, mod_cast hph, hsl, hsh⟩

private theorem ofInt_zero_lt_ofInt_iff {x : ℤ} (hx : |x| ≤ 2 ^ 26) :
    Int64.ofInt 0 < Int64.ofInt x ↔ 0 < x := by
  rw [Int64.lt_iff_toInt_lt, toInt_ofInt_of_abs_le (by norm_num),
    toInt_ofInt_of_abs_le (hx.trans (by norm_num))]

private theorem toInt64_zero_eq_ofInt_zero : (0 : UInt64).toInt64 = Int64.ofInt 0 := rfl

/- The dispatch of `JPoints.Fast.RegionEnds.cutLo` and `JPoints.Fast.RegionEnds.cutHi` on the signs
of `a` and `b` is that of the cut in `Int`, for `0 ≤ a` and `|a|, |b| ≤ 2 ^ 26`. -/
private theorem toInt_ite_ite {a b : ℤ} (ha : 0 ≤ a) (ha2 : |a| ≤ 2 ^ 26) (hb : |b| ≤ 2 ^ 26)
    {x y z : Int64} {X Y Z : ℤ} (hx : 0 < a → x.toInt = X) (hy : 0 < b → y.toInt = Y)
    (hz : z.toInt = Z) :
    (if (0 : UInt64).toInt64 < Int64.ofInt a then x
      else if Int64.ofInt a == (0 : UInt64).toInt64 && (0 : UInt64).toInt64 < Int64.ofInt b then y
      else z).toInt = if 0 < a then X else if a = 0 ∧ 0 < b then Y else Z := by
  rw [toInt64_zero_eq_ofInt_zero]
  by_cases ha0 : 0 < a
  · rw [ite_eq_left ((ofInt_zero_lt_ofInt_iff ha2).mpr ha0), ite_eq_left ha0, hx ha0]
  obtain rfl : a = 0 := by lia
  rw [ite_eq_right (mt (ofInt_zero_lt_ofInt_iff ha2).mp ha0), ite_eq_right ha0]
  by_cases hb0 : 0 < b
  · rw [ite_eq_left (by
      rw [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact (ofInt_zero_lt_ofInt_iff hb).mpr hb0), ite_eq_left ⟨rfl, hb0⟩, hy hb0]
  · rw [ite_eq_right (by
      rw [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact mt (ofInt_zero_lt_ofInt_iff hb).mp hb0), ite_eq_right fun h ↦ hb0 h.2, hz]

/-- The lower end of the cut in `Int64` is that in `Int`, since every product of the cut is at most
`2 ^ 61` in absolute value for an interval that passes its check, `0 ≤ a ≤ 2 ^ 26` and
`|b| ≤ 2 ^ 26`. -/
theorem RegionEnds.toInt_cutLo {cs : List ℤ} {e : NegInterval} (he : e.check cs = true)
    {a b : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2 ^ 26) (hb : |b| ≤ 2 ^ 26) :
    ((RegionEnds.ofNegInterval e).cutLo (.ofInt a) (.ofInt b)).toInt = e.cutLo a b := by
  obtain ⟨hpl, hph, hsl, hsh⟩ := abs_le_of_check he
  have ha2 : |a| ≤ 2 ^ 26 := abs_le.mpr ⟨by lia, ha'⟩
  exact toInt_ite_ite ha ha2 hb (fun _ ↦ toInt_loPos hpl hph hsl hsh ha2 hb)
    (fun _ ↦ toInt_loZero hpl hsl hb) rfl

/-- The upper end of the cut in `Int64` is that in `Int`, since every product of the cut is at most
`2 ^ 61` in absolute value for an interval that passes its check, `0 ≤ a ≤ 2 ^ 26` and
`|b| ≤ 2 ^ 26`. -/
theorem RegionEnds.toInt_cutHi {cs : List ℤ} {e : NegInterval} (he : e.check cs = true)
    {a b : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2 ^ 26) (hb : |b| ≤ 2 ^ 26) :
    ((RegionEnds.ofNegInterval e).cutHi (.ofInt a) (.ofInt b)).toInt = e.cutHi a b := by
  obtain ⟨hpl, hph, hsl, hsh⟩ := abs_le_of_check he
  have ha2 : |a| ≤ 2 ^ 26 := abs_le.mpr ⟨by lia, ha'⟩
  exact toInt_ite_ite ha ha2 hb (fun _ ↦ toInt_hiPos hpl hph hsl hsh ha2 hb)
    (fun _ ↦ toInt_hiZero hph hsh hb) rfl

private theorem abs_neg_ediv_neg_le (x y : ℤ) : |-((-x) / y)| ≤ |x| := by
  rw [abs_neg, ← abs_neg x]
  exact Int.abs_ediv_le_abs _ _

theorem NegInterval.abs_cutLo_le {cs : List ℤ} {e : NegInterval} (he : e.check cs = true)
    {a b : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2 ^ 26) (hb : |b| ≤ 2 ^ 26) : |e.cutLo a b| ≤ 2 ^ 62 := by
  obtain ⟨hpl, hph, hsl, hsh⟩ := abs_le_of_check he
  have ha2 : |a| ≤ 2 ^ 26 := abs_le.mpr ⟨by lia, ha'⟩
  rw [NegInterval.cutLo]
  split_ifs
  · norm_num
  · exact abs_min_le_max_abs_abs.trans (max_le
      ((abs_neg_ediv_neg_le _ _).trans ((abs_mul_sub_le hpl hsl ha2 hb).trans (by norm_num)))
      ((abs_neg_ediv_neg_le _ _).trans ((abs_mul_sub_le hph hsh ha2 hb).trans (by norm_num))))
  · norm_num
  · exact (abs_neg_ediv_neg_le _ _).trans ((abs_mul_le_of_abs_le hb hpl).trans (by norm_num))
  · norm_num

theorem NegInterval.abs_cutHi_le {cs : List ℤ} {e : NegInterval} (he : e.check cs = true)
    {a b : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2 ^ 26) (hb : |b| ≤ 2 ^ 26) : |e.cutHi a b| ≤ 2 ^ 62 := by
  obtain ⟨hpl, hph, hsl, hsh⟩ := abs_le_of_check he
  have ha2 : |a| ≤ 2 ^ 26 := abs_le.mpr ⟨by lia, ha'⟩
  rw [NegInterval.cutHi]
  split_ifs
  · exact (Int.abs_ediv_le_abs _ _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul hb hb (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  · exact abs_max_le_max_abs_abs.trans (max_le
      ((Int.abs_ediv_le_abs _ _).trans ((abs_mul_sub_le hpl hsl ha2 hb).trans (by norm_num)))
      ((Int.abs_ediv_le_abs _ _).trans ((abs_mul_sub_le hph hsh ha2 hb).trans (by norm_num))))
  · norm_num
  · exact (Int.abs_ediv_le_abs _ _).trans ((abs_mul_le_of_abs_le hb hph).trans (by norm_num))
  · norm_num

end JPoints.Fast

end
