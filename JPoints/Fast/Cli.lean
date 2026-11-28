/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Search
public import JPoints.Model.Input

-- The `#guard` examples run code of the imported modules at compile time.
meta import JPoints.Fast.Search
meta import JPoints.Model.Input

/-!
# The program `j-points-lean`

`j-points-lean 'a_0 a_1 ... a_d' H [-a] [-w W] [-1] [-q]` prints the points that
`j-points 'a_0 a_1 ... a_d' H -q` prints with the same options, one per line, as `(a, b, c, d)`: the
points of the fast search (`JPoints.Fast.fastPoints`) on the curve that `j-points` searches
(`JPoints.Fast.searchedCoeffs`), taken back to the curve given (`JPoints.Fast.backPoint`); under
`-1` only the first of them, by the search with an early exit (`JPoints.Fast.fastFirstWith`). The
option `-q` is accepted and changes nothing, since the points are always printed alone. The options
`-t2 0|1`, `-tw n`, `-tb n`, `-tr 0|1` and `-tL n` override the choices of the search
(`JPoints.Fast.Tuning`: the condition at 2, the numbers of the word primes and of the bit primes,
the real region, used by default when it pays, and the largest number of the words of a chunk of a
row), which change its speed, never its output. It refuses, with a message on the
standard error and the exit status 1, a command line that it cannot read, more than seven
coefficients, a polynomial of degree less than 5 or not squarefree (`JPoints.Cli.squarefree`, the
test of `j-points`), and a height bound outside `[1, 2 ^ 26]`.

## Main definitions

* `JPoints.Fast.searchedCoeffs`, `JPoints.Fast.backPoint`: the curve searched and the map of its
  points back to the curve given, as the specification has them.
* `JPoints.Fast.Cli.Args`: the command line, read by `JPoints.Fast.Cli.parseArgs`.
* `JPoints.Fast.Cli.lines`: the lines that the program prints, or its refusal.
* `JPoints.Fast.Cli.run`: the program.

## Implementation notes

`JPoints.Fast.searchedCoeffs` and `JPoints.Fast.backPoint` are copies in core Lean of the
definitions `JPoints.searchedCoeffs` and `JPoints.backPoint` of the specification, with
`(cs.getD 1 0).natAbs = 1` for `|cs.getD 1 0| = 1` (`JPoints.Fast.searchedCoeffs_eq`,
`JPoints.Fast.backPoint_eq`), so that the program prints the points of `JPoints.orderedPoints` in
their order (`JPoints.Fast.orderedPoints_eq_map_fastPointsWith`). As the model of the program
does, a closed standard output ends the program quietly with the exit status 141.
-/

@[expose] public section

namespace JPoints.Fast

/-- The coefficients of the curve that `j-points` searches for the coefficient list `cs`, and
whether it reversed and whether it negated them: a sextic with `f₀ = 0` and `f₁ = ±1` becomes the
quintic `y² = x⁶ f(1 / x)`, and a quintic, given or so obtained, with leading coefficient `-1`
becomes `y² = f(-x)` (the specification's `JPoints.searchedCoeffs`). -/
def searchedCoeffs (cs : List Int) : List Int × Bool × Bool :=
  let rev : Bool := degree cs = 6 ∧ cs.getD 0 0 = 0 ∧ (cs.getD 1 0).natAbs = 1
  let cs₁ := if rev then (List.range 7).reverse.map (cs.getD · 0) else cs
  let neg : Bool := degree cs₁ = 5 ∧ cs₁.getD 5 0 = -1
  (if neg then (List.range 7).map (fun i ↦ (-1) ^ i * cs₁.getD i 0) else cs₁, rev, neg)

/-- A point of the curve searched taken back to the curve given: after a reversal `(c, b, a, d)`,
after a negation the second coordinate negated, and then the four coordinates negated if the first
nonzero of the first three is negative (the specification's `JPoints.backPoint`). -/
def backPoint (rev neg : Bool) : Point → Point
  | (a, b, c, d) =>
    let (a, c) := if rev then (c, a) else (a, c)
    let b := if neg then -b else b
    if a < 0 ∨ a = 0 ∧ (b < 0 ∨ b = 0 ∧ c < 0) then (-a, -b, -c, -d) else (a, b, c, d)

namespace Cli

/-- The command line of `j-points-lean`. -/
structure Args where
  /-- The coefficients `a_0, …, a_d`. -/
  coeffs : List Int
  /-- The height bound. -/
  height : Nat
  /-- The option `-a`. -/
  all : Bool := false
  /-- The bound `W` of `-w` on the fourth coordinate. -/
  bound : Option Nat := none
  /-- The option `-1`. -/
  onePoint : Bool := false
  /-- The choices of `-t2`, `-tw`, `-tb`, `-tr` and `-tL`. -/
  tuning : Tuning := {}

/-- The options after the height bound, from left to right, into `a`. -/
def parseOptions (a : Args) : List String → Option Args
  | [] => some a
  | "-a" :: rest => parseOptions { a with all := true } rest
  | "-q" :: rest => parseOptions a rest
  | "-1" :: rest => parseOptions { a with onePoint := true } rest
  | "-w" :: w :: rest => do parseOptions { a with bound := some (← w.toNat?) } rest
  | "-t2" :: t :: rest => do
    parseOptions { a with tuning.twoadic := some ((← t.toNat?) != 0) } rest
  | "-tw" :: t :: rest => do parseOptions { a with tuning.words := some (← t.toNat?) } rest
  | "-tb" :: t :: rest => do parseOptions { a with tuning.bits := some (← t.toNat?) } rest
  | "-tr" :: t :: rest => do
    parseOptions { a with tuning.region := some ((← t.toNat?) != 0) } rest
  | "-tL" :: t :: rest => do parseOptions { a with tuning.chunk := some (← t.toNat?) } rest
  | _ => none

/-- The command line, if it can be read: the coefficients separated by blanks, the height bound,
and the options. -/
def parseArgs : List String → Option Args
  | cs :: h :: rest => do
    let coeffs ← ((cs.splitOn " ").filter (· ≠ "")).mapM String.toInt?
    parseOptions { coeffs, height := ← h.toNat? } rest
  | _ => none

/-- The usage message. -/
def usage : String :=
  "Usage: j-points-lean 'a_0 a_1 ... a_d' H [-a] [-w W] [-1] [-q] [-t2 0|1] [-tw n] [-tb n] " ++
    "[-tr 0|1] [-tL n]"

/-- The lines that `j-points-lean` prints for the words `args` of its command line, or the
message with which it refuses them. -/
def lines (args : List String) : Except String (List String) := do
  let some a := parseArgs args | throw usage
  let cs := a.coeffs
  if 7 < cs.length then throw "j-points-lean: more than seven coefficients"
  if degree cs < 5 then throw "j-points-lean: the degree is less than 5"
  let coeffs := ((List.range 7).map (cs.getD · 0)).toArray
  if !(JPoints.Cli.squarefree coeffs (degree cs)).run then
    throw "j-points-lean: the polynomial is not squarefree"
  if a.height < 1 ∨ maxSearchHeight < a.height then
    throw "j-points-lean: the height bound is not in [1, 2^26]"
  let (cs', rev, neg) := searchedCoeffs cs
  let points := if a.onePoint then (fastFirstWith a.tuning cs' a.height a.all a.bound).toList
    else fastPointsWith a.tuning cs' a.height a.all a.bound
  return (points.map (backPoint rev neg)).map fun (a, b, c, d) ↦ s!"({a}, {b}, {c}, {d})"

/-- The program `j-points-lean`: the lines of `JPoints.Fast.Cli.lines` with the exit status 0,
or its refusal on the standard error with the exit status 1; 141 when the reader of the standard
output is gone (`IO.Error.resourceVanished`). -/
def run (args : List String) : IO UInt32 := do
  match lines args with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok ls =>
    let out ← IO.getStdout
    try
      for l in ls do out.putStrLn l
      out.flush
      return 0
    catch
      | .resourceVanished .. => return 141
      | e => throw e

/-! ### Examples

The lines of `j-points cs H -q` at the pin, the same lines under the tuning options `-tr 0` and
`-tL 8`, and four refusals. -/

-- The message with which the program refuses the command line `args`, if it does.
private def refusal (args : List String) : Option String :=
  match lines args with
  | .error msg => some msg
  | .ok _ => none

#guard (lines ["1 4 3 -8 2 8 7", "8"]).toOption ==
  some ["(1, -2, 1, -6)", "(1, 0, 0, 1)", "(1, -1, 0, 4)", "(1, -1, 0, -8)", "(7, 6, 3, -2)"]
#guard (lines ["1 4 3 -8 2 8 7", "8", "-1", "-q"]).toOption == some ["(1, -2, 1, -6)"]
#guard (lines ["1 4 3 -8 2 8 7", "8", "-tr", "0"]).toOption ==
  (lines ["1 4 3 -8 2 8 7", "8"]).toOption
#guard (lines ["1 4 3 -8 2 8 7", "8", "-tL", "8"]).toOption ==
  (lines ["1 4 3 -8 2 8 7", "8"]).toOption
#guard (lines ["4 -6 10 8 -1 -10 1", "6", "-a", "-w", "30"]).toOption ==
  some ["(0, 0, 1, 26)", "(0, 1, 0, 4)", "(0, 1, 0, -4)"]
#guard refusal ["1 0 0 0 1 0 0 1"] == some usage
#guard refusal ["2 1 4 2 2 1", "10"] == some "j-points-lean: the polynomial is not squarefree"
#guard refusal ["1 2 3 4", "10"] == some "j-points-lean: the degree is less than 5"
#guard refusal ["1 0 0 0 0 1", "67108865"] ==
  some "j-points-lean: the height bound is not in [1, 2^26]"

end Cli

end JPoints.Fast

end
