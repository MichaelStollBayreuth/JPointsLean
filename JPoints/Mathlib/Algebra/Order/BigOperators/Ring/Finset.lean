/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A dominant top coefficient

Candidates for `Mathlib.Algebra.Order.BigOperators.Ring.Finset`: when the term `c n r ^ n` of a sum
`∑ k ≤ n, c k r ^ k` with nonnegative coefficients `c k`, `k < n`, over a linearly ordered
commutative semiring exceeds the sum of the others at some `r > 0`, it does so at every `t ≥ r`
(`Finset.sum_range_mul_pow_lt_mul_pow_of_le`), since `t ^ k r ^ n ≤ r ^ k t ^ n` for `k ≤ n`; so
that over a linearly ordered commutative ring a sum `∑ k ≤ n, φ k t ^ k` has the sign of `φ n` at
every `t ≥ r` when `|φ n| r ^ n` exceeds `∑ k < n, |φ k| r ^ k` (`Finset.sum_range_mul_pow_neg`,
for `φ n < 0`).

## Main statements

* `Finset.sum_range_mul_pow_lt_mul_pow_of_le`: the top term stays dominant above `r`.
* `Finset.sum_range_mul_pow_neg`: the sign above `r`.
-/

@[expose] public section

namespace Finset

section CommSemiring

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem pow_mul_pow_le_pow_mul_pow {r t : R} (hr : 0 ≤ r) (ht : r ≤ t) {k n : ℕ}
    (hk : k ≤ n) : t ^ k * r ^ n ≤ r ^ k * t ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc t ^ k * r ^ (k + m) = t ^ k * r ^ k * r ^ m := by ring
    _ ≤ t ^ k * r ^ k * t ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr ht m)
      (mul_nonneg (pow_nonneg (hr.trans ht) k) (pow_nonneg hr k))
    _ = r ^ k * t ^ (k + m) := by ring

theorem sum_range_mul_pow_lt_mul_pow_of_le {c : ℕ → R} {n : ℕ} (hc : ∀ k < n, 0 ≤ c k)
    {r t : R} (hr : 0 < r) (ht : r ≤ t) (h : ∑ k ∈ range n, c k * r ^ k < c n * r ^ n) :
    ∑ k ∈ range n, c k * t ^ k < c n * t ^ n := by
  refine lt_of_mul_lt_mul_right ?_ (pow_nonneg hr.le n)
  calc (∑ k ∈ range n, c k * t ^ k) * r ^ n
      ≤ (∑ k ∈ range n, c k * r ^ k) * t ^ n := by
        rw [sum_mul, sum_mul]
        refine sum_le_sum fun k hk ↦ ?_
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_mul_pow_le_pow_mul_pow hr.le ht
          (mem_range.mp hk).le) (hc k (mem_range.mp hk))
    _ < c n * r ^ n * t ^ n := mul_lt_mul_of_pos_right h (pow_pos (hr.trans_le ht) n)
    _ = c n * t ^ n * r ^ n := mul_right_comm ..

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A sum `∑ k < N, φ k t ^ k` whose terms vanish above `n < N` is negative at every `t ≥ r` when
`φ n < 0` and `|φ n| r ^ n` exceeds `∑ k < n, |φ k| r ^ k` for some `r > 0`
(`Finset.sum_range_mul_pow_lt_mul_pow_of_le` for the coefficients `|φ k|`). -/
theorem sum_range_mul_pow_neg {φ : ℕ → R} {n N : ℕ} (hn : n < N) (hz : ∀ k < N, n < k → φ k = 0)
    {r t : R} (hr : 0 < r) (ht : r ≤ t) (h : ∑ k ∈ range n, |φ k| * r ^ k < |φ n| * r ^ n)
    (hφ : φ n < 0) : ∑ k ∈ range N, φ k * t ^ k < 0 := by
  rw [← sum_subset (range_subset_range.2 hn) fun k hk hk' ↦ by
    rw [hz k (mem_range.1 hk) (by simp at hk'; lia), zero_mul], sum_range_succ]
  have h1 := sum_range_mul_pow_lt_mul_pow_of_le (fun k _ ↦ abs_nonneg (φ k)) hr ht h
  have h2 : ∑ k ∈ range n, φ k * t ^ k ≤ ∑ k ∈ range n, |φ k| * t ^ k :=
    sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hr.le.trans ht) k)
  rw [abs_of_neg hφ] at h1
  grind

end CommRing

end Finset

end
