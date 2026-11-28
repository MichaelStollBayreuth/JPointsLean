/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Data.List.GetD

/-!
# The entries of a list padded by its default

Candidates for `Mathlib.Data.List.GetD`: the list of the first `n` entries of `l.getD · d` has the
entries of `l` when `l` has at most `n` of them (`List.getD_map_range_getD`), next to
`List.getD_eq_default`.
-/

@[expose] public section

namespace List

/-- The list of the first `n` entries of `l.getD · d` has the same entries as `l` when `l` has at
most `n` of them. -/
theorem getD_map_range_getD {α : Type*} {l : List α} {n : ℕ} (h : l.length ≤ n) (d : α)
    (k : ℕ) : ((range n).map (l.getD · d)).getD k d = l.getD k d := by
  rcases Nat.lt_or_ge k n with hk | hk
  · simp [hk]
  · rw [getD_eq_default _ _ (by simpa using hk), getD_eq_default _ _ (Nat.le_trans h hk)]

end List

end
