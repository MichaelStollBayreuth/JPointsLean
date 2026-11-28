/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# A bound by a prefix sum

Candidates for `Mathlib.Algebra.Order.BigOperators.Group.List`: the values of the first `k` entries
of a list and the value of the entry `k` sum to at most the sum of all its values
(`List.sum_take_map_add_le`).
-/

@[expose] public section

namespace List

theorem sum_take_map_add_le {α : Type*} (l : List α) (f : α → ℕ) {k : ℕ} (hk : k < l.length) :
    ((l.take k).map f).sum + f l[k] ≤ (l.map f).sum := by
  have h := sum_take_add_sum_drop (l.map f) (k + 1)
  rw [sum_take_succ _ _ (by simpa), ← map_take, getElem_map] at h
  lia

end List

end
