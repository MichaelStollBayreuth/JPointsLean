/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Cli
public import JPoints.Proof.FastSearch

import JPoints.Proof.BruteForce

/-!
# The points that `j-points-lean` prints

The copies in core Lean of the degree, of the curve searched and of the map back to the curve
given are the definitions of the specification (`JPoints.Fast.degree_eq`,
`JPoints.Fast.searchedCoeffs_eq`, `JPoints.Fast.backPoint_eq`). So the points that `j-points-lean`
prints (`JPoints.Fast.Cli.lines`), those of the fast search on the curve searched taken back to the
curve given, are the points of the specification in the order of `j-points`, for every tuning, and
under `-1` the first of them.

## Main statements

* `JPoints.Fast.orderedPoints_eq_map_fastPointsWith`: the points of the program are those of
  `JPoints.orderedPoints`, in their order.
* `JPoints.Fast.head?_orderedPoints_eq_map_fastFirstWith`: under `-1`, the first of them.
-/

@[expose] public section

namespace JPoints.Fast

theorem degree_eq : degree = JPoints.degree := rfl

theorem backPoint_eq : backPoint = JPoints.backPoint := rfl

theorem searchedCoeffs_eq (cs : List ℤ) : searchedCoeffs cs = JPoints.searchedCoeffs cs := by
  simp [searchedCoeffs, JPoints.searchedCoeffs, degree_eq, Int.abs_eq_natAbs, -Nat.cast_natAbs]

/-- The points that `j-points-lean` prints for the coefficient list `cs` (`JPoints.Fast.Cli.lines`)
are those of the specification, in the order of `j-points`, for every tuning `tu`. -/
theorem orderedPoints_eq_map_fastPointsWith (tu : Tuning) (cs : List ℤ) (H : ℕ) (all : Bool)
    (W : Option ℕ) :
    orderedPoints cs H all W = (fastPointsWith tu (searchedCoeffs cs).1 H all W).map
      (backPoint (searchedCoeffs cs).2.1 (searchedCoeffs cs).2.2) := by
  rw [orderedPoints_eq_map_bruteForce, fastPointsWith_eq_bruteForce, searchedCoeffs_eq,
    backPoint_eq]

/-- Under `-1`, `j-points-lean` prints the first point of the specification in the order of
`j-points`, for every tuning `tu`. -/
theorem head?_orderedPoints_eq_map_fastFirstWith (tu : Tuning) (cs : List ℤ) (H : ℕ) (all : Bool)
    (W : Option ℕ) :
    (orderedPoints cs H all W).head? = (fastFirstWith tu (searchedCoeffs cs).1 H all W).map
      (backPoint (searchedCoeffs cs).2.1 (searchedCoeffs cs).2.2) := by
  rw [orderedPoints_eq_map_bruteForce, List.head?_map, fastFirstWith_eq_head?, searchedCoeffs_eq,
    backPoint_eq]

end JPoints.Fast

end
