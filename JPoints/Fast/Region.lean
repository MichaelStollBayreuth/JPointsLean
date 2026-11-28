/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Tables

-- The `#guard` examples run code of the imported module at compile time.
meta import JPoints.Fast.Tables

/-!
# The real region

Over a triple `(a, b, c)` on which a point of the Jacobian of `y² = f(x)` lies, `f(t) ≥ 0` at every
real root `t` of `a t² - b t + c` when `a ≠ 0`, and `f(c / b) ≥ 0` when `a = 0 ≠ b`. So an interval
`[lo, hi]` on which `f < 0` excludes from the row `(a, b)` with `a > 0` every integer `c` in the
image of `[lo, hi]` under `g(t) = b t - a t²` (then `a t² - b t + c` has a root in `[lo, hi]`), and
from the row `(0, b)` with `b > 0` every integer `c` with `b lo ≤ c ≤ b hi`. Here
`f(t) = ∑_{k < 7} f_k t ^ k` with `f_k = cs.getD k 0`.

The intervals of a curve are found by a search that nothing needs to trust
(`JPoints.Fast.negCandidates`): a subdivision of `[-2 ^ r, 2 ^ r]` into halves, which keeps the
pieces on which the Taylor check finds `f < 0`, drops those on which it finds `f > 0` and halves the
others, the pieces that touch joined into intervals, and the tails beyond `± 2 ^ r` added where the
tail check gives them the sign `-`, as pieces up to `± 2 ^ 17` and as an open end of their interval.
Each interval carries the breakpoints of its pieces and whether it is open below (`f < 0` on
`(-∞, hi]`) or open above (`f < 0` on `[lo, ∞)`), and the search keeps only the intervals that pass
the exact check `JPoints.Fast.NegInterval.check` (`JPoints.Fast.negIntervals`), which tests every
piece and every open end again, so that the soundness of the region rests on the checks alone:

* the Taylor check of the piece `[(p - q) / 2 ^ s, (p + q) / 2 ^ s]` (`JPoints.Fast.taylorNeg`):
  with `2 ^ (6 s) f(x / 2 ^ s) = ∑_{j < 7} U_j (x - p) ^ j`, the bound
  `U_0 + ∑_{j ≥ 1} |U_j| q ^ j < 0` gives `f < 0` on the piece;
* the tail check (`JPoints.Fast.tailBound`): `|f_n| 2 ^ (r n) > ∑_{k < n} |f_k| 2 ^ (r k)` for the
  top coefficient `f_n` gives `f(t)` the sign of `f_n` for `t ≥ 2 ^ r` and that of `(-1) ^ n f_n`
  for `t ≤ -2 ^ r`;
* the coverage (`JPoints.Fast.negChain`): consecutive breakpoints bound the pieces;
* an open end: the tail check with `lo ≤ -2 ^ r` below, `2 ^ r ≤ hi` above.

The ends `lo = pl / 2 ^ sl` and `hi = ph / 2 ^ sh` that the rows read are rounded inward to
`|pl|, |ph| ≤ 2 ^ 17` and `sl, sh ≤ 17`, so that for `0 ≤ a ≤ 2 ^ 26` and `|b| ≤ 2 ^ 26` every
product of the cut of a row is at most `2 ^ 61` in absolute value: the cut is computed in `Int64`
(`JPoints.Fast.RegionEnds.cutLo`, `JPoints.Fast.RegionEnds.cutHi`), which agrees there with its
specification in `Int` (`JPoints.Fast.NegInterval.cutLo`, `JPoints.Fast.NegInterval.cutHi`). For
`a > 0` the image of an interval with an open end under `g(t) = b t - a t²` has no lower bound, and
its upper bound is `b² / 4a` when the vertex `b / 2a` lies in the interval, however far out, so that
an open end of a cut is `∓ 2 ^ 62` (`JPoints.Fast.cutBound`), beyond every `c ∈ [-H, H]`.

## Main definitions

* `JPoints.Fast.taylorShift`: the Taylor coefficients of a polynomial with integer coefficients.
* `JPoints.Fast.taylorNeg`: the Taylor check of a piece.
* `JPoints.Fast.tailBound`: the tail check.
* `JPoints.Fast.pieceNeg`, `JPoints.Fast.negChain`: the checks of a piece and of an interval.
* `JPoints.Fast.NegInterval`: an interval with its certificate and its ends for the rows, and
  `JPoints.Fast.NegInterval.check`, the check of all of it.
* `JPoints.Fast.negIntervals`: the checked intervals of a curve.
* `JPoints.Fast.NegInterval.cutLo`, `JPoints.Fast.NegInterval.cutHi`: the cut of a row, in `Int`.
* `JPoints.Fast.RegionEnds`: the ends of an interval in `Int64` words, and
  `JPoints.Fast.RegionEnds.cutLo`, `JPoints.Fast.RegionEnds.cutHi`, the cut of a row in `Int64`,
  with `JPoints.Fast.cutBound` at an open end.

## Implementation notes

The checks run once per curve, on dyadic numbers `n / 2 ^ s` held as pairs `(n, s)`, in `Int`:
the Taylor coefficients of the integer polynomial `∑_k f_k 2 ^ (s (6 - k)) x ^ k` at the integer
`p`, by repeated division by `x - p` (`JPoints.Fast.divLinear`). Lean's `Int` is a scalar only
below `2 ^ 31`, so that the rows, which run the cut for every interval, use `Int64`. A row reads
the cut through its blocks (`JPoints.Fast.Search`), so that the rounding of the ends to 17 bits
costs at most a few `c` at each end of a cut for heights up to about `2 ^ 19`, and about
`H / 2 ^ 17` near `2 ^ 26`.
-/

@[expose] public section

namespace JPoints.Fast

/-! ### The polynomial -/

/-- The coefficients `g_k = f_k 2 ^ (s (6 - k))`, `k < 7`, of the polynomial
`∑_k g_k x ^ k = 2 ^ (6 s) f(x / 2 ^ s)`, for `f_k = cs.getD k 0`. -/
def scaledCoeffs (cs : List Int) (s : Nat) : List Int :=
  (List.range 7).map fun k ↦ cs.getD k 0 * 2 ^ (s * (6 - k))

/-- The remainder `r` and the coefficients `q` of the quotient of the division of
`∑_k g_k x ^ k` by `x - p`, all coefficients in increasing degree:
`∑_k g_k x ^ k = (x - p) ∑_k q_k x ^ k + r`, by Horner's rule. -/
def divLinear (p : Int) : List Int → Int × List Int
  | [] => (0, [])
  | [g₀] => (g₀, [])
  | g₀ :: g₁ :: gs =>
    let rq := divLinear p (g₁ :: gs)
    (g₀ + p * rq.1, rq.1 :: rq.2)

/-- The first `n` Taylor coefficients `U_0, U_1, …` of `∑_k g_k x ^ k` at `x = p`, the remainders
of the repeated divisions by `x - p` (`JPoints.Fast.divLinear`): for `n` at least the length of
`g`, `∑_k g_k (p + u) ^ k = ∑_j U_j u ^ j`. -/
def taylorShift (p : Int) : Nat → List Int → List Int
  | 0, _ => []
  | n + 1, g =>
    let rq := divLinear p g
    rq.1 :: taylorShift p n rq.2

/-- The bound `∑_{j ≥ 1} |U_j| q ^ j` of the Taylor coefficients `us = [U_0, U_1, …]`, by Horner's
rule in `q`. -/
def taylorRest (us : List Int) (q : Int) : Int :=
  us.tail.foldr (fun u acc ↦ q * (u.natAbs + acc)) 0

/-- The Taylor check of the piece `[(p - q) / 2 ^ s, (p + q) / 2 ^ s]`: with the Taylor
coefficients `U_j` of `2 ^ (6 s) f(x / 2 ^ s)` at `x = p` (`JPoints.Fast.taylorShift` of
`JPoints.Fast.scaledCoeffs`), `0 ≤ q` and `U_0 + ∑_{j ≥ 1} |U_j| q ^ j < 0`. If it holds, then
`f(t) < 0` for every real `t` with `|2 ^ s t - p| ≤ q` (`JPoints.Fast.sum_neg_of_taylorNeg`). -/
def taylorNeg (cs : List Int) (p q : Int) (s : Nat) : Bool :=
  let us := taylorShift p 7 (scaledCoeffs cs s)
  0 ≤ q && us.headD 0 + taylorRest us q < 0

/-- The tail check of the degree `n < 7` at `2 ^ r`: `f_k = 0` for `n < k < 7` and
`∑_{k < n} |f_k| 2 ^ (r k) < |f_n| 2 ^ (r n)`. If it holds, then `f(t)` has the sign of `f_n` for
every real `t ≥ 2 ^ r` and that of `(-1) ^ n f_n` for every real `t ≤ -2 ^ r`. -/
def tailBound (cs : List Int) (n r : Nat) : Bool :=
  n < 7 && ((List.range 7).all fun k ↦ k ≤ n || cs.getD k 0 == 0) &&
    decide (((List.range n).map fun k ↦ (cs.getD k 0).natAbs * 2 ^ (r * k)).sum <
      (cs.getD n 0).natAbs * 2 ^ (r * n))

/-! ### The intervals and their checks -/

/-- `x ≤ y` for the dyadic numbers `x.1 / 2 ^ x.2` and `y.1 / 2 ^ y.2`. -/
def dyadicLE (x y : Int × Nat) : Bool := x.1 * 2 ^ y.2 ≤ y.1 * 2 ^ x.2

/-- `x = y` for the dyadic numbers `x.1 / 2 ^ x.2` and `y.1 / 2 ^ y.2`. -/
def dyadicEq (x y : Int × Nat) : Bool := x.1 * 2 ^ y.2 == y.1 * 2 ^ x.2

/-- The check of the piece `[x, y]` between the dyadic numbers `x.1 / 2 ^ x.2 ≤ y.1 / 2 ^ y.2`
(on the common exponent `s`, the ends `nx / 2 ^ s` and `ny / 2 ^ s`): the Taylor check at the
midpoint (`JPoints.Fast.taylorNeg`), or the tail check of the degree `n` at `2 ^ r`
(`JPoints.Fast.tailBound`) with the piece beyond `2 ^ r` and `f_n < 0`, or beyond `-2 ^ r` and
`(-1) ^ n f_n < 0`. If it holds, then `f(t) < 0` for every real `t ∈ [x, y]`. -/
def pieceNeg (cs : List Int) (n r : Nat) (x y : Int × Nat) : Bool :=
  let s := max x.2 y.2
  let nx := x.1 * 2 ^ (s - x.2)
  let ny := y.1 * 2 ^ (s - y.2)
  nx ≤ ny && (taylorNeg cs (nx + ny) (ny - nx) (s + 1) ||
    tailBound cs n r && (cs.getD n 0 < 0 && 2 ^ (r + s) ≤ nx ||
      (-1) ^ n * cs.getD n 0 < 0 && ny ≤ -2 ^ (r + s)))

/-- The check of the breakpoints `x₀, x₁, …`: every piece `[x_i, x_{i+1}]` passes
`JPoints.Fast.pieceNeg`. If it holds, then `f(t) < 0` for every real `t` between the first and
the last breakpoint (`JPoints.Fast.sum_neg_of_negChain`). -/
def negChain (cs : List Int) (n r : Nat) : List (Int × Nat) → Bool
  | x :: y :: rest => pieceNeg cs n r x y && negChain cs n r (y :: rest)
  | _ => true

/-- An interval of the region with its certificate: the breakpoints of its pieces, for
`JPoints.Fast.negChain` with the degree `deg` and the exponent `tail` of the tail check, its ends
`lo = pl / 2 ^ sl` and `hi = ph / 2 ^ sh` for the rows, and whether it is open below (all `t ≤ hi`)
or open above (all `t ≥ lo`), by the tail check. -/
structure NegInterval where
  /-- The degree of the tail check. -/
  deg : Nat
  /-- The exponent `r` of the tail check at `2 ^ r`. -/
  tail : Nat
  /-- The breakpoints of the pieces, dyadic numbers `n / 2 ^ s` as pairs `(n, s)`. -/
  breaks : List (Int × Nat)
  /-- The numerator of the lower end. -/
  pl : Int
  /-- The exponent of the lower end. -/
  sl : Nat
  /-- The numerator of the upper end. -/
  ph : Int
  /-- The exponent of the upper end. -/
  sh : Nat
  /-- Whether the interval is open below, all `t ≤ hi`. -/
  openLo : Bool := false
  /-- Whether the interval is open above, all `t ≥ lo`. -/
  openHi : Bool := false

/-- The check of the interval `e`: at least two breakpoints, which pass `JPoints.Fast.negChain`,
the ends for the rows between the first and the last breakpoint in the order
`first ≤ lo ≤ hi ≤ last`, `|pl|, |ph| ≤ 2 ^ 17` and `sl, sh ≤ 17`, and for an open end the tail
check of the degree `n = deg` at `2 ^ tail` (`JPoints.Fast.tailBound`), with `lo ≤ -2 ^ tail` and
`(-1) ^ n f_n < 0` when `e` is open below, and with `2 ^ tail ≤ hi` and `f_n < 0` when it is open
above. If it holds, then `f(t) < 0` for every real `t` with `pl / 2 ^ sl ≤ t` unless `e` is open
below and with `t ≤ ph / 2 ^ sh` unless `e` is open above
(`JPoints.Fast.NegInterval.sum_neg_of_check`). -/
def NegInterval.check (cs : List Int) (e : NegInterval) : Bool :=
  2 ≤ e.breaks.length && negChain cs e.deg e.tail e.breaks &&
    dyadicLE (e.breaks.headD (0, 0)) (e.pl, e.sl) && dyadicLE (e.pl, e.sl) (e.ph, e.sh) &&
    dyadicLE (e.ph, e.sh) (e.breaks.getLastD (0, 0)) &&
    e.pl.natAbs ≤ 2 ^ 17 && e.ph.natAbs ≤ 2 ^ 17 && e.sl ≤ 17 && e.sh ≤ 17 &&
    (!e.openLo || tailBound cs e.deg e.tail && (-1) ^ e.deg * cs.getD e.deg 0 < 0 &&
      dyadicLE (e.pl, e.sl) (-2 ^ e.tail, 0)) &&
    (!e.openHi || tailBound cs e.deg e.tail && cs.getD e.deg 0 < 0 &&
      dyadicLE (2 ^ e.tail, 0) (e.ph, e.sh))

/-! ### The search -/

/-- The pieces `(n₁, n₂, s)`, standing for `[n₁ / 2 ^ s, n₂ / 2 ^ s]`, of the subdivision of the
piece `[n₁ / 2 ^ s, n₂ / 2 ^ s]` into halves to the depth `fuel` on which the Taylor bound of
`JPoints.Fast.taylorNeg` gives `f < 0`, in increasing order and prepended to `acc`: a piece on
which it gives `f < 0` is kept, one on which it gives `f > 0` dropped, any other halved. -/
def negPieces (cs : List Int) : Nat → Int → Int → Nat → List (Int × Int × Nat) →
    List (Int × Int × Nat)
  | fuel, n₁, n₂, s, acc =>
    let us := taylorShift (n₁ + n₂) 7 (scaledCoeffs cs (s + 1))
    let rest := taylorRest us (n₂ - n₁)
    let u₀ := us.headD 0
    if u₀ + rest < 0 then (n₁, n₂, s) :: acc
    else if 0 < u₀ - rest then acc
    else match fuel with
      | 0 => acc
      | fuel + 1 =>
        negPieces cs fuel (2 * n₁) (n₁ + n₂) (s + 1)
          (negPieces cs fuel (n₁ + n₂) (2 * n₂) (s + 1) acc)

/-- The pieces `ps` in increasing order joined into the maximal runs of touching pieces, each
given by its breakpoints. -/
def chains (ps : List (Int × Int × Nat)) : List (List (Int × Nat)) :=
  ps.foldr (fun (n₁, n₂, s) acc ↦
    match acc with
    | (x :: xs) :: rest =>
      if dyadicEq (n₂, s) x then ((n₁, s) :: x :: xs) :: rest
      else [(n₁, s), (n₂, s)] :: acc
    | _ => [(n₁, s), (n₂, s)] :: acc) []

/-- The breakpoint lists `ch` with the tail `[2 ^ r, 2 ^ 17]` appended: to the last list if it
ends at `2 ^ r`, as a list of its own otherwise. -/
def addRightTail (r : Nat) (ch : List (List (Int × Nat))) : List (List (Int × Nat)) :=
  match ch.getLast? with
  | some bs =>
    if dyadicEq (bs.getLastD (0, 0)) (2 ^ r, 0) then ch.dropLast ++ [bs ++ [(2 ^ 17, 0)]]
    else ch ++ [[(2 ^ r, 0), (2 ^ 17, 0)]]
  | none => [[(2 ^ r, 0), (2 ^ 17, 0)]]

/-- The breakpoint lists `ch` with the tail `[-2 ^ 17, -2 ^ r]` prepended: to the first list if
it starts at `-2 ^ r`, as a list of its own otherwise. -/
def addLeftTail (r : Nat) (ch : List (List (Int × Nat))) : List (List (Int × Nat)) :=
  match ch with
  | bs :: rest =>
    if dyadicEq (bs.headD (0, 0)) (-2 ^ r, 0) then ((-2 ^ 17, 0) :: bs) :: rest
    else [(-2 ^ 17, 0), (-2 ^ r, 0)] :: ch
  | [] => [[(-2 ^ 17, 0), (-2 ^ r, 0)]]

/-- The least `k ≤ 17` with `|n| ≤ 2 ^ (k + s)`, or `18` if there is none. -/
def dyadicMagnitude (n : Int) (s : Nat) : Nat :=
  ((List.range 18).find? fun k ↦ n.natAbs ≤ 2 ^ (k + s)).getD 18

/-- The dyadic number `p / 2 ^ e ≥ x.1 / 2 ^ x.2` with `e = 17 - k` for the magnitude `k` of `x`
and `p` the ceiling of `x.1 2 ^ e / 2 ^ x.2`, so that `|p| ≤ 2 ^ 17` when `|x| ≤ 2 ^ 17`. -/
def roundUp (x : Int × Nat) : Int × Nat :=
  let e := 17 - dyadicMagnitude x.1 x.2
  (if x.2 ≤ e then x.1 * 2 ^ (e - x.2) else -((-x.1) / 2 ^ (x.2 - e)), e)

/-- The dyadic number `p / 2 ^ e ≤ x.1 / 2 ^ x.2` with `e = 17 - k` for the magnitude `k` of `x`
and `p` the floor of `x.1 2 ^ e / 2 ^ x.2`, so that `|p| ≤ 2 ^ 17` when `|x| ≤ 2 ^ 17`. -/
def roundDown (x : Int × Nat) : Int × Nat :=
  let e := 17 - dyadicMagnitude x.1 x.2
  (if x.2 ≤ e then x.1 * 2 ^ (e - x.2) else x.1 / 2 ^ (x.2 - e), e)

/-- The depth `e` of the search for the height bound `H`: its pieces are at least `2 ^ (-e)`
long, `e = log₂ H - 2` between `4` and `17`, so that a cut of a row loses at most a few `c` at
its ends for `H ≤ 2 ^ 19`, and up to about `H / 2 ^ 17` above, where `e` stays `17`, against the
`512` of a block. -/
def regionDepth (H : Nat) : Nat := max 4 (min 17 (H.log2 - 2))

/-- The candidate intervals of the region of the curve with the coefficient list `cs`, for the
height bound `H`, which `JPoints.Fast.negIntervals` checks: the tail exponent `r ≤ 17` of the
degree `n` (the least that passes `JPoints.Fast.tailBound`; without one the search runs on
`[-2 ^ 17, 2 ^ 17]` without tails), the runs of the pieces of `JPoints.Fast.negPieces` on
`[-2 ^ r, 2 ^ r]` to the depth `r + 1 + JPoints.Fast.regionDepth H`, with the tails beyond
`± 2 ^ r` on which `f < 0` as pieces up to `± 2 ^ 17`, the last interval open above and the first
open below where they end in such a tail, each with its ends rounded inward to 17 bits. -/
def negCandidates (cs : List Int) (H : Nat) : List NegInterval :=
  let n := degree cs
  let fn := cs.getD n 0
  let r := (List.range 18).find? (tailBound cs n)
  let d := r.getD 17
  let ch := chains (negPieces cs (d + 1 + regionDepth H) (-2 ^ d) (2 ^ d) 0 [])
  let oh := r.isSome && d < 17 && fn < 0
  let ol := r.isSome && d < 17 && (-1) ^ n * fn < 0
  let ch := if oh then addRightTail d ch else ch
  let ch := if ol then addLeftTail d ch else ch
  ch.mapIdx fun i bs ↦
    let lo := roundUp (bs.headD (0, 0))
    let hi := roundDown (bs.getLastD (0, 0))
    { deg := n, tail := d, breaks := bs, pl := lo.1, sl := lo.2, ph := hi.1, sh := hi.2,
      openLo := ol && i == 0, openHi := oh && i + 1 == ch.length }

/-- The intervals of the region of the curve with the coefficient list `cs` for the height bound
`H`: the candidates of `JPoints.Fast.negCandidates` that pass `JPoints.Fast.NegInterval.check`, at
most eight. On each of them `f < 0`. -/
def negIntervals (cs : List Int) (H : Nat) : List NegInterval :=
  ((negCandidates cs H).filter (·.check cs)).take 8

/-! ### The cut of a row -/

/-- The lower end of the cut of the row `(a, b)` by the interval `e`, in `Int`: for `a > 0` the
ceiling of `min(g(lo), g(hi))` with `g(t) = b t - a t²` (from
`g(pl / 2 ^ sl) = pl (b 2 ^ sl - a pl) / 4 ^ sl`), or `-2 ^ 62` when `e` is open on either side;
for `a = 0 < b` the ceiling of `b lo`, or `-2 ^ 62` when `e` is open below; and `1` otherwise.
Every integer `c` from `JPoints.Fast.NegInterval.cutLo` to `JPoints.Fast.NegInterval.cutHi` is
`g(t)` for a real `t` of the interval when `a > 0`, and has `c / b` in the interval when
`a = 0 < b`. -/
def NegInterval.cutLo (e : NegInterval) (a b : Int) : Int :=
  if 0 < a then
    if e.openLo || e.openHi then -2 ^ 62
    else min (-((-(e.pl * (b * 2 ^ e.sl - a * e.pl))) / 2 ^ (2 * e.sl)))
      (-((-(e.ph * (b * 2 ^ e.sh - a * e.ph))) / 2 ^ (2 * e.sh)))
  else if a = 0 ∧ 0 < b then if e.openLo then -2 ^ 62 else -((-(b * e.pl)) / 2 ^ e.sl)
  else 1

/-- The upper end of the cut of the row `(a, b)` by the interval `e`, in `Int`: for `a > 0` the
floor of the maximum of `g(t) = b t - a t²` on the interval, which is `b² / 4a` when the vertex
`b / 2a` lies in it (`lo ≤ b / 2a` unless `e` is open below, `b / 2a ≤ hi` unless it is open
above) and `max(g(lo), g(hi))` otherwise; for `a = 0 < b` the floor of `b hi`, or `2 ^ 62` when `e`
is open above; and `0` otherwise (see `JPoints.Fast.NegInterval.cutLo`). -/
def NegInterval.cutHi (e : NegInterval) (a b : Int) : Int :=
  if 0 < a then
    if (e.openLo ∨ 2 * (a * e.pl) ≤ b * 2 ^ e.sl) ∧ (e.openHi ∨ b * 2 ^ e.sh ≤ 2 * (a * e.ph)) then
      b * b / (4 * a)
    else max (e.pl * (b * 2 ^ e.sl - a * e.pl) / 2 ^ (2 * e.sl))
      (e.ph * (b * 2 ^ e.sh - a * e.ph) / 2 ^ (2 * e.sh))
  else if a = 0 ∧ 0 < b then if e.openHi then 2 ^ 62 else b * e.ph / 2 ^ e.sh
  else 0

/-- The ends `lo = pl / 2 ^ sl` and `hi = ph / 2 ^ sh` of an interval of the region in the
`Int64` words that the rows read, and whether it is open below or above
(`JPoints.Fast.RegionEnds.ofNegInterval`). -/
structure RegionEnds where
  /-- The numerator `pl` of the lower end. -/
  pl : Int64
  /-- The numerator `ph` of the upper end. -/
  ph : Int64
  /-- The power `2 ^ sl`. -/
  zl : Int64
  /-- The power `2 ^ sh`. -/
  zh : Int64
  /-- The exponent `sl`. -/
  sl : Int64
  /-- The exponent `sh`. -/
  sh : Int64
  /-- The exponent `2 sl`. -/
  kl : Int64
  /-- The exponent `2 sh`. -/
  kh : Int64
  /-- Whether the interval is open below. -/
  openLo : Bool
  /-- Whether the interval is open above. -/
  openHi : Bool

/-- The ends of the interval `e` in `Int64` words. -/
def RegionEnds.ofNegInterval (e : NegInterval) : RegionEnds :=
  { pl := .ofInt e.pl, ph := .ofInt e.ph, zl := .ofInt (2 ^ e.sl), zh := .ofInt (2 ^ e.sh),
    sl := .ofNat e.sl, sh := .ofNat e.sh, kl := .ofNat (2 * e.sl), kh := .ofNat (2 * e.sh),
    openLo := e.openLo, openHi := e.openHi }

/-- The bound `2 ^ 62` of the cuts of the rows in `Int64`, the cut at an open end of an interval
(`JPoints.Fast.RegionEnds.loPos`, `JPoints.Fast.RegionEnds.loZero`,
`JPoints.Fast.RegionEnds.hiZero`), beyond every `c ∈ [-H, H]` for `H ≤ 2 ^ 62`. -/
@[inline] def cutBound : Int64 := (4611686018427387904 : UInt64).toInt64

/-- The lower end of the cut of the row `(a, b)`, `a > 0`, by the interval of `r`, in `Int64`:
`-2 ^ 62` (`JPoints.Fast.cutBound`) when it is open on either side, otherwise the ceiling of
`min(g(lo), g(hi))` by arithmetic shifts (`JPoints.Fast.NegInterval.cutLo`). -/
@[inline] def RegionEnds.loPos (r : RegionEnds) (a b : Int64) : Int64 :=
  if r.openLo || r.openHi then -cutBound
  else min (-((-(r.pl * (b * r.zl - a * r.pl))) >>> r.kl))
    (-((-(r.ph * (b * r.zh - a * r.ph))) >>> r.kh))

/-- The upper end of the cut of the row `(a, b)`, `a > 0`, by the interval of `r`, in `Int64`:
`b² / 4a` when the vertex `b / 2a` lies in the interval (`lo ≤ b / 2a` unless it is open below,
`b / 2a ≤ hi` unless it is open above), otherwise the floor of `max(g(lo), g(hi))` by arithmetic
shifts (`JPoints.Fast.NegInterval.cutHi`). -/
@[inline] def RegionEnds.hiPos (r : RegionEnds) (a b : Int64) : Int64 :=
  let al := a * r.pl
  let ah := a * r.ph
  let bl := b * r.zl
  let bh := b * r.zh
  if (r.openLo || al + al ≤ bl) && (r.openHi || bh ≤ ah + ah) then
    b * b / ((4 : UInt64).toInt64 * a)
  else max ((r.pl * (bl - al)) >>> r.kl) ((r.ph * (bh - ah)) >>> r.kh)

/-- The lower end of the cut of the row `(0, b)`, `b > 0`, by the interval of `r`, in `Int64`:
`-2 ^ 62` (`JPoints.Fast.cutBound`) when it is open below, otherwise the ceiling of `b lo`. -/
@[inline] def RegionEnds.loZero (r : RegionEnds) (b : Int64) : Int64 :=
  if r.openLo then -cutBound else -((-(b * r.pl)) >>> r.sl)

/-- The upper end of the cut of the row `(0, b)`, `b > 0`, by the interval of `r`, in `Int64`:
`2 ^ 62` (`JPoints.Fast.cutBound`) when it is open above, otherwise the floor of `b hi`. -/
@[inline] def RegionEnds.hiZero (r : RegionEnds) (b : Int64) : Int64 :=
  if r.openHi then cutBound else (b * r.ph) >>> r.sh

/-- The lower end of the cut of the row `(a, b)` by the interval of `r`, in `Int64`
(`JPoints.Fast.RegionEnds.loPos`, `JPoints.Fast.RegionEnds.loZero`, and `1` otherwise): equal to
`JPoints.Fast.NegInterval.cutLo e a b` for `r = JPoints.Fast.RegionEnds.ofNegInterval e`,
`0 ≤ a ≤ 2 ^ 26`, `|b| ≤ 2 ^ 26` and an `e` that passes `JPoints.Fast.NegInterval.check`, since
then every product is at most `2 ^ 61` in absolute value
(`JPoints.Fast.RegionEnds.toInt_cutLo`). -/
def RegionEnds.cutLo (r : RegionEnds) (a b : Int64) : Int64 :=
  if (0 : UInt64).toInt64 < a then r.loPos a b
  else if a == (0 : UInt64).toInt64 && (0 : UInt64).toInt64 < b then r.loZero b
  else (1 : UInt64).toInt64

/-- The upper end of the cut of the row `(a, b)` by the interval of `r`, in `Int64`
(`JPoints.Fast.RegionEnds.hiPos`, `JPoints.Fast.RegionEnds.hiZero`, and `0` otherwise): equal to
`JPoints.Fast.NegInterval.cutHi e a b` under the bounds of `JPoints.Fast.RegionEnds.cutLo`
(`JPoints.Fast.RegionEnds.toInt_cutHi`). -/
def RegionEnds.cutHi (r : RegionEnds) (a b : Int64) : Int64 :=
  if (0 : UInt64).toInt64 < a then r.hiPos a b
  else if a == (0 : UInt64).toInt64 && (0 : UInt64).toInt64 < b then r.hiZero b
  else (0 : UInt64).toInt64

/-! ### Examples -/

-- The value `f(t) = ∑_{k < 7} f_k t ^ k` at a rational `t`, for `f_k = cs.getD k 0`.
private def polyAt (cs : List Int) (t : Rat) : Rat :=
  ((List.range 7).map fun k ↦ (cs.getD k 0 : Rat) * t ^ k).sum

-- `y² = -7 x⁶ + 6 x⁵ - 9 x⁴ - 6 x³ - 3 x² + 8 x - 10` has `f < 0` everywhere, `f(1) = -21`, and
-- its region is one interval with the ends `±2 ^ 17`, open on both sides, which cuts the row
-- `(1, 0)` up to `0` and every `c` from the row `(0, 1)`.
#guard polyAt [-10, 8, -3, -6, -9, 6, -7] 1 == -21 && polyAt [-10, 8, -3, -6, -9, 6, -7] 0 == -10
#guard (negIntervals [-10, 8, -3, -6, -9, 6, -7] 1000).map
    (fun e ↦ (e.pl, e.sl, e.ph, e.sh, e.openLo, e.openHi)) == [(-2 ^ 17, 0, 2 ^ 17, 0, true, true)]
#guard (negIntervals [-10, 8, -3, -6, -9, 6, -7] 1000).map
    (fun e ↦ (e.cutLo 1 0, e.cutHi 1 0, e.cutLo 0 1, e.cutHi 0 1)) ==
  [(-2 ^ 62, 0, -2 ^ 62, 2 ^ 62)]

-- `y² = -x⁶ - 2 x⁵ + x⁴ + 4 x³ - x² + 2 x + 3` has `f < 0` outside a bounded interval: its region
-- is an interval open below and one open above, and the second cuts the row `(1, 10 ^ 6)`, whose
-- vertex `5 · 10 ^ 5` lies beyond `2 ^ 17`, up to `b² / 4a = 2.5 · 10 ^ 11`.
#guard (negIntervals [3, 2, -1, 4, 1, -2, -1] (10 ^ 6)).map (fun e ↦ (e.openLo, e.openHi)) ==
  [(true, false), (false, true)]
#guard (negIntervals [3, 2, -1, 4, 1, -2, -1] (10 ^ 6)).map (·.cutHi 1 (10 ^ 6)) ==
  [-729753, 250000000000]

-- The intervals of a sextic with `f₆ > 0`, a quintic with `f₅ > 0` and a sextic with `f > 0`
-- everywhere, and `f < 0` at their ends and midpoints by the exact values.
#guard (negIntervals [1, 6, 5, 22, 22, 8, 1] 1000).length == 1 &&
  (negIntervals [1, 178, 817, -274, 16, 1] 1000).length == 3 &&
  (negIntervals [1, 2, 3, 4, 5, 6, 7] 1000).isEmpty
#guard [[1, 6, 5, 22, 22, 8, 1], [21, 116, 171, 128, 55, 12, 1], [1, 2, -1, 3, 1, 2],
    [1, 178, 817, -274, 16, 1]].all fun cs ↦ (negIntervals cs 1000).all fun e ↦
  let lo : Rat := e.pl / (2 ^ e.sl : Nat)
  let hi : Rat := e.ph / (2 ^ e.sh : Nat)
  polyAt cs lo < 0 && polyAt cs hi < 0 && polyAt cs ((lo + hi) / 2) < 0

-- The Taylor coefficients of `(x + 1) ^ 2 = 1 + 2 x + x²` at `1` and the check of pieces of
-- `f = -1 + t²`, negative on `(-1, 1)`.
#guard taylorShift 1 3 [1, 2, 1] == [4, 4, 1]
#guard taylorNeg [-1, 0, 1] 0 1 1 && !taylorNeg [-1, 0, 1] 0 1 0
#guard tailBound [1, 2, -1, 3, 1, 2] 5 1 && !tailBound [1, 2, -1, 3, 1, 2] 5 0

-- The cut of rows by `[1, 2]`: `(1, 0)` gives `-t²` with the image `[-4, -1]`, `(1, 3)` gives
-- `3 t - t²` with the maximum `9 / 4` at `3 / 2`, `(0, 3)` gives `[3, 6]`; by `[-1/2, 1/4]` the
-- row `(2, -1)` gives `-t - 2 t²` with the image `[-3/8, 1/8]`.
#guard
  let e : NegInterval := { deg := 0, tail := 0, breaks := [], pl := 1, sl := 0, ph := 2, sh := 0 }
  [(e.cutLo 1 0, e.cutHi 1 0), (e.cutLo 1 3, e.cutHi 1 3), (e.cutLo 0 3, e.cutHi 0 3)] ==
    [(-4, -1), (2, 2), (3, 6)]
#guard
  let e : NegInterval := { deg := 0, tail := 0, breaks := [], pl := -1, sl := 1, ph := 1, sh := 2 }
  (e.cutLo 2 (-1), e.cutHi 2 (-1)) == (0, 0)

-- The cut in `Int64` against the cut in `Int`, on the intervals of four curves and rows at the
-- bounds.
#guard [[-10, 8, -3, -6, -9, 6, -7], [1, 6, 5, 22, 22, 8, 1], [1, 2, -1, 3, 1, 2],
    [3, 2, -1, 4, 1, -2, -1]].all fun cs ↦
  (negIntervals cs 3000).all fun e ↦
    [(0, 1), (0, 2 ^ 26), (1, -3), (1, 5), (7, 100), (2 ^ 26, -(2 ^ 26)), (2 ^ 26, 2 ^ 26),
      (12345, -999), (3, 2 ^ 26)].all fun (a, b) ↦
      let r := RegionEnds.ofNegInterval e
      (r.cutLo (.ofInt a) (.ofInt b)).toInt == e.cutLo a b &&
        (r.cutHi (.ofInt a) (.ofInt b)).toInt == e.cutHi a b

end JPoints.Fast

end
