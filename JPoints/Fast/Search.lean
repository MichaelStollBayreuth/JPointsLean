/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Region
public import JPoints.Fast.Tables
public import JPoints.Model.BruteForce
public import JPoints.Model.Constants
public import JPoints.Model.TwoAdic

-- The `#guard` examples run code of the imported modules at compile time.
meta import JPoints.Fast.Region
meta import JPoints.Fast.Tables
meta import JPoints.Model.BruteForce
meta import JPoints.Model.TwoAdic

/-!
# The fast search

`JPoints.Fast.fastPoints cs H all W` lists the points of `JPoints.bruteForce cs H all W`, in the
same order, by a sieve: the triples of `JPoints.BruteForce.orderedTriples H` on the conic `b² = 4ac`
first (by the loops of `JPoints.Fast.conicPass` over their parameters), then the others, each in
lexicographic order, every triple that it keeps tested by the exact check of the brute force
(`JPoints.Fast.exactPoints`). It skips only triples over which no point lies: on the conic, the
triples `(s², 2 s t, t²)` whose pair `(s, t)` fails the test of a prime of
`JPoints.Fast.conicPrimes` (for `p ∤ s`, `f(t / s)` a square modulo `p`; for `p ∣ s`, points at
infinity modulo `p`), and off the conic those that the sieve of the rows drops. The rows `(a, b)`
are bit arrays of the `c ∈ [-H, H]` in words of 64 bits, each word the AND of a fill word (the
condition at 2 of `JPoints.twoadicTable` for `a ≠ 0`, and the odd `c` when `a` and `b` are even)
with the words of the classes `(a, b)` modulo the word primes; the bits left are tested at the bit
primes, for the conic and for `gcd(a, b, c) = 1`, and the triples left go to the exact check. A
class `(a, b)` modulo a prime `p` admits no `c` only when `p ∣ a`, `p ∤ b` and the curve has no
points at infinity or no square `f(x)` modulo `p`, so that the rows of `a` are those with `b` a
multiple of the product of these primes (`JPoints.Fast.rowStep`). For a quintic with `f₅ = ±1` the
first coordinate of a point is a square, so that only the rows with `a` a square are searched. The
blocks of eight words of a row whose `c` all lie in the cut of the row by an interval of the real
region (`JPoints.Fast.negIntervals`: `f < 0` on it, so that no point lies over a triple whose
quadratic `a t² - b t + c` has a root in it) are skipped.

## Main definitions

* `JPoints.Fast.exactPoints`: the points over a triple, by the exact check of the brute force.
* `JPoints.Fast.conicPrimes`, `JPoints.Fast.conicAdmits`, `JPoints.Fast.conicSkips`: the tables of
  the conic pass, the test of a pair `(s, t)` and the skip of an `s`.
* `JPoints.Fast.conicPass`: the points over the triples on the conic, by their parameters.
* `JPoints.Fast.Tuning`: the choices of the search that the command line may override.
* `JPoints.Fast.Ctx`: the tables and the bounds that the loops over the rows read.
* `JPoints.Fast.blockLoop`: the sieve of a row, eight words at a time, from the long table.
* `JPoints.Fast.rowOffsets`, `JPoints.Fast.nextOffsets`: the class offsets of the rows in the long
  table, computed for the first row of each first coordinate and stepped from row to row.
* `JPoints.Fast.chunkLoop`: the sieve of a row of more than one chunk, chunk by chunk, those in the
  ranges of the real region skipped (`JPoints.Fast.coverEnd`).
* `JPoints.Fast.regionRanges`, `JPoints.Fast.runRanges`: the blocks of a row in the cuts of the
  real region, and the sieve of the others.
* `JPoints.Fast.search`: the points of both passes, in an array.
* `JPoints.Fast.fastPointsWith`, `JPoints.Fast.fastPoints`: the points of the brute force by the
  sieve, with a tuning and with the default one.
* `JPoints.Fast.fastFirstWith`, `JPoints.Fast.fastFirst`: the first of them, by the passes of the
  search with an early exit (`JPoints.Fast.searchFirst`, `JPoints.Fast.mainFirst`), which stops
  within the row of the first point (`JPoints.Fast.rowsFirst`).

## Implementation notes

The bit `k` of the word `i` of a row is `c = 64 i + k`, the words `i` from `⌊-H / 64⌋` to
`⌊H / 64⌋`, as in `j-points`, so that one word of the condition at 2 fills every word of a row; the
bit positions of a row are `n = c + 64 ⌈H / 64⌉`. The words of the word primes come from one long
table (`JPoints.Fast.longTable`), with a class block of `p + L` words for each class `(a, b)`
modulo each word prime `p`, `L` the words of a chunk of a row, so that the words of a chunk are
consecutive in the block from every phase: a row is cut into chunks of `ctx.cb` blocks of eight
words, at most `256` words by default, and the word `w` of the chunk `c` is read from the phase
`(f + c L) mod p` of the chunk plus `w - c L`, `f` the phase of the first word of the row. The
words of a block live in eight parameters of `JPoints.Fast.blockLoop`, which ANDs into them the
eight words of every word prime from the long table at the offset of the prime in the chunk plus
the byte of the block (one addition and one 64-bit load each, `JPoints.Fast.rd64`), so that the
words of a row are never stored; the bounds of the reads are tested once per prime and block, with
no test left in the reads, and a read that would fail the test is skipped, which only keeps more
bits. The class offsets of a row are kept in an array threaded through the rows: computed with
remainders for the first row of each first coordinate `a` (`JPoints.Fast.rowOffsets`), then
moved from row to row by one addition, one comparison and one subtraction per prime
(`JPoints.Fast.nextOffsets`, by the increments `JPoints.Fast.offsetIncrements`); the offsets of the
chunks after the first are the class offsets plus the phase deltas of `ctx.dph`, computed into a
second array (`JPoints.Fast.chunkOffsets`). After the class offsets come the ranges of the blocks
in the cuts of the region; the cuts are computed in `Int64` (`JPoints.Fast.RegionEnds.cutLo`), and
a chunk of a row is cut by the range of each interval in turn, every part by the ranges of the next
intervals (`JPoints.Fast.runRanges`), so that the block loop runs once for each run of blocks
between the ranges, with the masks of the row's ends where a run meets them, and no range is read
more than once for each part. A chunk whose blocks come before the block that
`JPoints.Fast.coverEnd` reaches from its first block, by the ranges of the intervals taken in turn,
lies in the ranges and is skipped without its offsets, together with the chunks after it before the
one that contains that block, so that a row that the region cuts whole costs its cuts and one test
when its ranges, taken in turn, reach its end. The points are pushed onto an array in the order of
the search. The loops of a row take a flag `first`: with it set, as in the search for the first
point (`JPoints.Fast.rowsFirst`), the loop over the bits stops at the first survivor that pushes a
point, the bits of the blocks after it in its run are not read, and the runs and the chunks after it
are not sieved, so that no survivor of the row after the first point goes to the exact check. The
loops are specialized to the value of the flag at their call (`@[specialize first]`), so that the
full search runs them without the tests, and the block loop of either search compiles to the same
code. The arrays are threaded linearly, so that they are updated in place; `Array.markLinear` marks
them, so that a run with `LEAN_ABORT_ON_NONLINEAR=1` stops at a copy.

Which primes and tables the search uses changes its speed, never its result, since every triple over
which a point lies passes the tests of every odd prime (`JPoints.refAdmits12_of_hasPointOver`) and
of the condition at 2 (`JPoints.TwoAdic.sound_of_isTwoadicTable`); so does the real region, whose
intervals are those that pass the exact check `JPoints.Fast.NegInterval.check`; and so do the primes
of the conic pass and their order, since every pair whose triple has a point over it, which makes
`s⁶ f(t / s)` a square (`JPoints.isSquare_sexticForm_of_hasPointOver`), passes the tests of their
tables (`JPoints.Fast.conicAdmits_conicPrimes_of_isSquare_sexticForm`,
`JPoints.Fast.conicSkips_conicPrimes_eq_false_of_isSquare_sexticForm`). The search runs for
coefficient lists of at most seven entries, of degree at least 5 and for height bounds up to
`JPoints.maxSearchHeight`, the bound `2 ^ 26` of `j-points`; otherwise `JPoints.Fast.fastPoints` is
the brute force.
-/

@[expose] public section

namespace JPoints.Fast

open JPoints.BruteForce

/-- A point `(a, b, c, d)` of the Kummer surface. -/
abbrev Point := Int × Int × Int × Int

/-- The points over the triple `(a, b, c)` within the bounds `H`, `all` and `W`, by the exact check
of `JPoints.bruteForce`: the candidates of the Kummer equation within the bounds that lift. -/
def exactPoints (cs : List Int) (H : Nat) (all : Bool) (W : Option Nat) (a b c : Int) :
    List Point :=
  (candidates cs a b c).filter fun (a, b, c, d) ↦ inBounds H all W a b c d && lifts cs a b c d

/-- The array `out` with the points over `(a, b, c)` (`JPoints.Fast.exactPoints`) pushed. -/
@[noinline] def pushPoints (cs : List Int) (H : Nat) (all : Bool) (W : Option Nat) (a b c : Int)
    (out : Array Point) : Array Point :=
  out ++ exactPoints cs H all W a b c

/-! ### The conic -/

/-- The tables of the sieve of the conic pass of the curve with the coefficient list `cs`: those of
the odd primes up to `61` (`JPoints.Fast.conicPrime`), the most selective first. -/
def conicPrimes (cs : List Int) : List ConicPrime :=
  ((oddPrimes.filter (· ≤ 61)).map (conicPrime cs)).mergeSort fun d e ↦
    d.count * e.p ^ 2 ≤ e.count * d.p ^ 2

/-- Whether the pair `(s, t)` passes the sieve of the conic pass at the primes of `cps`: at each
prime `p`, the byte of the classes of `s` and `t` modulo `p` in its table
(`JPoints.Fast.ConicPrime.tab`) is not zero, tested in the order of `cps` up to the first zero. -/
@[inline] def conicAdmits (cps : List ConicPrime) (s : Nat) (t : Int) : Bool :=
  cps.all fun d ↦ d.tab.get! (s % d.p * d.p + (t % (d.p : Int)).toNat) != 0

/-- Whether the conic pass skips the triples `(s², 2 s t, t²)` of `s`: a prime of `cps` divides `s`
and the curve has no points at infinity modulo it. -/
@[inline] def conicSkips (cps : List ConicPrime) (s : Nat) : Bool :=
  cps.any fun d ↦ s % d.p == 0 && !d.hasInf

/-- The array `out` with the points over the triples `(s², 2 s t, t²)` of the conic pushed
(`JPoints.Fast.pushPoints`), for those of the `n` integers `t, t + 1, …`, in increasing order, that
pass the sieve of the tables `cps` (`JPoints.Fast.conicAdmits`) and have `gcd(s, |t|) = 1`; when
`first` is set, the loop stops as soon as `out` is not empty. -/
def conicRun (cs : List Int) (cps : List ConicPrime) (H : Nat) (all : Bool) (W : Option Nat)
    (first : Bool) (s : Nat) (t : Int) (out : Array Point) : Nat → Array Point
  | 0 => out
  | n + 1 =>
    if first && !out.isEmpty then out
    else
      let out := if conicAdmits cps s t && natGcd s t.natAbs == 1 then
          pushPoints cs H all W (s * s : Nat) (2 * s * t) (t * t) out
        else out
      conicRun cs cps H all W first s (t + 1) out n

/-- The array `out` with the points over the triples of the conic `b² = 4ac` with `a > 0` pushed,
for the `n` first coordinates `s², (s + 1)², …`: for each `s` that the tables `cps` do not skip
(`JPoints.Fast.conicSkips`) the triples `(s², 2 s t, t²)` with `|t| ≤ min(⌊√H⌋, ⌊H / (2 s)⌋)`, so
that `|b| ≤ H` and `c ≤ H`, that pass the sieve of `cps` and have `gcd(s, |t|) = 1`, in increasing
`t` (`JPoints.Fast.conicRun`); when `first` is set, the loop stops as soon as `out` is not
empty. -/
def conicLoop (cs : List Int) (cps : List ConicPrime) (H : Nat) (all : Bool) (W : Option Nat)
    (first : Bool) (s : Nat) (out : Array Point) : Nat → Array Point
  | 0 => out
  | n + 1 =>
    if first && !out.isEmpty then out
    else
      let T := min H.sqrt (H / (2 * s))
      let out := if conicSkips cps s then out
        else conicRun cs cps H all W first s (-(T : Int)) out (2 * T + 1)
      conicLoop cs cps H all W first (s + 1) out n

/-- The array `out` with the points over the triples of `JPoints.BruteForce.boxTriples H` on the
conic `b² = 4ac` pushed in their order, without a list of the `b ∈ [-H, H]`: `(0, 0, 1)` for
`H ≥ 1`, then the triples of `JPoints.Fast.conicLoop` for `s = 1, …, ⌊√H⌋`, which are those with
`a = s²` (the first coordinate of a coprime triple on the conic with `a > 0` is a square,
`4 s² ∣ b²` means `b = 2 s t`, then `c = t²`, and `gcd(s², 2 s t, t²) = 1` means `gcd(s, t) = 1`),
with the sieve and the skip of the tables of `JPoints.Fast.conicPrimes`, which drop no triple over
which a point lies; when `first` is set, the pass stops as soon as `out` is not empty. -/
def conicPass (cs : List Int) (H : Nat) (all : Bool) (W : Option Nat) (first : Bool)
    (out : Array Point) : Array Point :=
  conicLoop cs (conicPrimes cs) H all W first 1
    (if 1 ≤ H then pushPoints cs H all W 0 0 1 out else out) H.sqrt

/-! ### The context of the rows -/

/-- The choices of the search, each `none` for the rule of `JPoints.Fast.mkCtx`: the number of
the word primes, the number of the bit primes, whether the condition at 2 is used, whether the
real region is used, and the largest number of the words of a chunk of a row. -/
structure Tuning where
  /-- The largest number of the word primes (`JPoints.Fast.wordChoice`, ten by default). -/
  words : Option Nat := none
  /-- The number of the bit primes, the first of the candidates of `JPoints.Fast.pickBits` (by
  default as many as pay, at most `16`). -/
  bits : Option Nat := none
  /-- Whether the rows with `a ≠ 0` start from the words of the condition at 2. -/
  twoadic : Option Bool := none
  /-- Whether the rows skip the blocks of the real region (by default when it pays,
  `JPoints.Fast.regionFor`). -/
  region : Option Bool := none
  /-- The largest number of the words of a chunk of a row (`256` by default, at most `1024`,
  `JPoints.Fast.chunkBlocks`). -/
  chunk : Option Nat := none

/-- The data of a bit prime `p` in words for the test of `JPoints.Fast.PrimeData.admitsWords`. -/
structure BitResidues where
  /-- The prime. -/
  p : UInt64
  /-- The residue `(-cOff) mod p`, which turns the bit position `n = c + cOff` into `c` modulo
  `p`. -/
  rc : UInt64
  /-- The residue `(-H) mod p`, which turns `b + H` into `b` modulo `p`. -/
  rb : UInt64

/-- The data in words of the prime `d.p` for the height bound `H` and the offset `cOff` of the
bit positions. -/
def bitResidues (H cOff : Nat) (d : PrimeData) : BitResidues :=
  { p := d.p.toUInt64, rc := ((d.p - cOff % d.p) % d.p).toUInt64
    rb := ((d.p - H % d.p) % d.p).toUInt64 }

/-- The tables and the bounds that the loops over the rows read. -/
structure Ctx where
  /-- The coefficient list of the curve. -/
  cs : List Int
  /-- The height bound. -/
  H : Nat
  /-- The option `-a`. -/
  all : Bool
  /-- The bound `W` of `-w` on the fourth coordinate. -/
  W : Option Nat
  /-- The primes tested per bit. -/
  bps : Array PrimeData
  /-- The data in words of the primes of `bps`, in their order (`JPoints.Fast.bitResidues`). -/
  bres : Array BitResidues
  /-- The word primes, whose words are ANDed into the rows from the long table `tab`. -/
  wps : Array WordPrime
  /-- The long table of the word primes (`JPoints.Fast.longTable`). -/
  tab : ByteArray
  /-- The word and bit primes `p` whose classes `(0, b, c)` with `p ∤ b` admit no `c`: the rows
  `(a, b)` with `p ∣ a` and `p ∤ b` are skipped. -/
  steps : Array Nat
  /-- The offset `64 ⌈H / 64⌉` of the bit positions: the bit `n` of a row is `c = n - cOff`. -/
  cOff : Nat
  /-- The number of the blocks of eight words of a row. -/
  nb : USize
  /-- The height bound as a `USize`. -/
  hU : USize
  /-- The residue `(-H) mod 64`, which turns `b + H` into `b` modulo `64`. -/
  h64 : USize
  /-- Whether the rows with `a ≠ 0` start from the words of the condition at 2. -/
  use2 : Bool
  /-- At `(a mod 64) * 64 + (b mod 64)`, the word of the condition at 2. -/
  mask2 : Array UInt64
  /-- At `(a mod 64) * 64 + (b mod 64)`, whether the condition at 2 admits any `c`. -/
  alive2 : Array Bool
  /-- The mask of the word 0 of the first block of a row: the bits of `[-H, H]`. -/
  m₀ : UInt64
  /-- The mask of the word 1 of the first block of a row: the bits of `[-H, H]`. -/
  m₁ : UInt64
  /-- The mask of the word 2 of the first block of a row: the bits of `[-H, H]`. -/
  m₂ : UInt64
  /-- The mask of the word 3 of the first block of a row: the bits of `[-H, H]`. -/
  m₃ : UInt64
  /-- The mask of the word 4 of the first block of a row: the bits of `[-H, H]`. -/
  m₄ : UInt64
  /-- The mask of the word 5 of the first block of a row: the bits of `[-H, H]`. -/
  m₅ : UInt64
  /-- The mask of the word 6 of the first block of a row: the bits of `[-H, H]`. -/
  m₆ : UInt64
  /-- The mask of the word 7 of the first block of a row: the bits of `[-H, H]`. -/
  m₇ : UInt64
  /-- The mask of the word 0 of the last block of a row: the bits of `[-H, H]`. -/
  l₀ : UInt64
  /-- The mask of the word 1 of the last block of a row: the bits of `[-H, H]`. -/
  l₁ : UInt64
  /-- The mask of the word 2 of the last block of a row: the bits of `[-H, H]`. -/
  l₂ : UInt64
  /-- The mask of the word 3 of the last block of a row: the bits of `[-H, H]`. -/
  l₃ : UInt64
  /-- The mask of the word 4 of the last block of a row: the bits of `[-H, H]`. -/
  l₄ : UInt64
  /-- The mask of the word 5 of the last block of a row: the bits of `[-H, H]`. -/
  l₅ : UInt64
  /-- The mask of the word 6 of the last block of a row: the bits of `[-H, H]`. -/
  l₆ : UInt64
  /-- The mask of the word 7 of the last block of a row: the bits of `[-H, H]`. -/
  l₇ : UInt64
  /-- The word index `8 (nb - 1)` of the first word of the last block of a row. -/
  wl : USize
  /-- The ends in `Int64` of the intervals of the real region whose blocks the rows skip: those of
  `JPoints.Fast.negIntervals`, or none when the search does not use the region
  (`JPoints.Fast.regionFor`). -/
  region : Array RegionEnds
  /-- The height bound as an `Int64`. -/
  hI : Int64
  /-- The offset `cOff` of the bit positions as an `Int64`. -/
  cI : Int64
  /-- The number `nb` of the blocks of a row as an `Int64`. -/
  nbI : Int64
  /-- The number of the blocks of a chunk of a row, at least `1`; the words of a chunk are
  `L = 8 cb`. -/
  cb : USize
  /-- The phase deltas of the chunks of a row (`JPoints.Fast.chunkPhases`): at `c K + k`, for the
  `K` word primes, `8 ((f + c L) mod p) - 8 f` modulo `2 ^ 32` for the word prime `wps[k]`. -/
  dph : Array UInt32

/-- The fraction of the classes modulo `d.p` that the tables of `d` admit. -/
def PrimeData.rate (d : PrimeData) : Float := d.count.toFloat / (d.p ^ 3).toFloat

/-- The bit primes from the candidates `ps`, in their order: with `n = some k`, the first `k`;
otherwise while there are fewer than `16` and the table of `p²` entries costs less than the
tests that it saves on the `S` triples expected to reach it, `p² ≤ 32 S`. The tables of the
primes up to `61` are those of `small`. -/
def pickBits (cs : List Int) (deg : Nat) (small : List PrimeData) (n : Option Nat) :
    List Nat → Float → Array PrimeData → Array PrimeData
  | [], _, acc => acc
  | p :: ps, S, acc =>
    if n.elim (16 ≤ acc.size || 32 * S < (p * p).toFloat) (· ≤ acc.size) then acc
    else
      let d := match small.find? (·.p == p) with
        | some d => d
        | none => primeData cs deg p
      pickBits cs deg small n ps (S * d.rate) (acc.push d)

/-- The mask of the word `pos` of a row of `nw` words: zero beyond the last word, the bits `lo` of
`c ≥ -H` in the first, the bits `hi` of `c ≤ H` in the last. -/
def edgeMask (nw : Nat) (lo hi : UInt64) (pos : Nat) : UInt64 :=
  if pos < nw then (if pos = 0 then lo else ones) &&& (if pos + 1 = nw then hi else ones) else 0

/-- The odd primes `p ≤ 61` with `p ≤ max 7 (2 H)` with their tables, in increasing order, for the
curve with the coefficient list `cs` of degree `deg`; the word primes, the best `tu.words` of them
by their rates (ten by default) with `p³ ≤ H² / 2` (or `p = 3`), so that their tables cost less
than the rows, in the order of their rates; and the other primes, in the order of their rates. -/
def wordChoice (cs : List Int) (deg H : Nat) (tu : Tuning) :
    List PrimeData × List PrimeData × List Nat :=
  let small := (oddPrimes.filter fun p ↦ p ≤ 61 && p ≤ max 7 (2 * H)).map (primeData cs deg)
  let sorted := small.mergeSort fun d e ↦ d.count * e.p ^ 3 ≤ e.count * d.p ^ 3
  let wsel := (sorted.filter fun d ↦ d.p ^ 3 ≤ max 27 (H * H / 2)).take (tu.words.getD 10)
  (small, wsel, (sorted.filter fun d ↦ !wsel.any (·.p == d.p)).map (·.p))

/-- The table of the condition at 2 of the curve with the coefficient list `cs`
(`JPoints.twoadicTable`) when `use2` is set, and otherwise empty arrays and the count of a table
that admits every triple. -/
def twoadicFor (cs : List Int) (use2 : Bool) : TwoadicTable :=
  let coeffs := ((List.range 7).map (cs.getD · 0)).toArray
  if use2 then
    (twoadicTable coeffs (kummerInit coeffs) (.replicate 4096 0) (.replicate 4096 false)).run
  else { masks := #[], alive := #[], empty := 0, count := 7 * 32 * 32 * 32 }

/-- The number of the blocks of a row of `nb` blocks with the bit offset `cOff` inside the cut
`[lo, hi]`, as `JPoints.Fast.writeBlocks` takes them. -/
@[inline] def blocksInCut (H cOff nb lo hi : Int64) : Int64 :=
  let jl := if lo ≤ -H then (0 : UInt64).toInt64
    else min nb ((lo + cOff + (511 : UInt64).toInt64) >>> (9 : UInt64).toInt64)
  let je := if H ≤ hi then nb
    else max (0 : UInt64).toInt64 ((hi + cOff + (1 : UInt64).toInt64) >>> (9 : UInt64).toInt64)
  max (0 : UInt64).toInt64 (je - jl)

/-- Whether the real region `rs` pays on the rows of `nb` blocks with the bit offset `cOff`, `w`
word primes and only square `a` when `sq` is set: on a sample of `16 × 33` rows `(a, b)` of the
search, the blocks inside the cuts (`JPoints.Fast.blocksInCut`, an interval at a time), each
worth `3 w + 5` units of the sieve, outweigh the `8 (4 |rs| - 1)` units per row of the cuts and of
the runs between their ranges. -/
def regionPays (rs : Array RegionEnds) (H cOff nb w : Nat) (sq : Bool) : Bool :=
  let as := (List.range 16).map fun i ↦ if sq then (H.sqrt * (i + 1) / 16) ^ 2 else H * (i + 1) / 16
  let skipped := as.foldl (fun acc a ↦ (List.range 33).foldl (fun acc j ↦
    let b : Int := (2 * H * j / 32 : Nat) - H
    rs.foldl (fun acc r ↦ acc + (blocksInCut (.ofNat H) (.ofNat cOff) (.ofNat nb)
      (r.cutLo (.ofNat a) (.ofInt b)) (r.cutHi (.ofNat a) (.ofInt b))).toInt) acc) acc) 0
  8 * (4 * rs.size - 1) * (16 * 33) < skipped * (3 * w + 5)

/-- Whether `f₆ = 0` and `f₅ = ±1` for the coefficient list `cs`: for a curve of degree at least
`5`, a quintic with `f₅ = ±1`, the first coordinate of whose points is a square
(`JPoints.Fast.isSquare_of_hasPointOver`), so that the search takes only the square first
coordinates (`JPoints.Fast.mainAs`). -/
def isUnitQuintic (cs : List Int) : Bool := cs.getD 6 0 == 0 && (cs.getD 5 0).natAbs == 1

/-- The intervals of the real region of the curve with the coefficient list `cs` for the height
bound `H` (`JPoints.Fast.negIntervals`), their ends in `Int64` (`JPoints.Fast.RegionEnds`), for
rows of `nb` blocks with the bit offset `cOff` and `w` word primes: all of them when `tu.region`
is `some true` or, by default, when they pay (`JPoints.Fast.regionPays`), and none otherwise. -/
def regionFor (cs : List Int) (H cOff nb w : Nat) (tu : Tuning) : Array RegionEnds :=
  let rs := ((negIntervals cs H).map RegionEnds.ofNegInterval).toArray
  if tu.region.getD (regionPays rs H cOff nb w (isUnitQuintic cs)) then rs else #[]

/-- The number of the blocks of eight words of a chunk of a row of `nb` blocks for chunks of at
most `lmax` words: the row cut into `⌈nb / c⌉` chunks of about equal length, with
`c = max 1 (min 128 (lmax / 8))` blocks at most each, so that a chunk has at most `1024` words. -/
def chunkBlocks (nb lmax : Nat) : Nat :=
  let c := max 1 (min 128 (lmax / 8))
  let nch := (nb + c - 1) / c
  max 1 ((nb + nch - 1) / nch)

/-- The phase deltas of the `nch` chunks of `L` words of a row at the word primes `wps`: at the
index `c K + k`, for the `K` primes, the difference `8 ((f + c L) mod p) - 8 f` modulo `2 ^ 32` of
the bytes of the phase of the chunk `c` and of the row, for `p = wps[k].p` and `f = wps[k].f`. -/
def chunkPhases (wps : Array WordPrime) (L nch : Nat) : Array UInt32 :=
  (Array.range (nch * wps.size)).map fun i ↦
    let q := wps[i % wps.size]!
    (8 * ((q.f.toNat + i / wps.size * L) % q.p.toNat)).toUInt32 - (8 * q.f.toNat).toUInt32

/-- The long table of the word primes `wsel` for the rows of `nb` blocks of the height bound `H`,
cut into chunks of at most `lmax` words: the number `cb` of the blocks of a chunk
(`JPoints.Fast.chunkBlocks`), the word primes of the long table for the rows whose first word has
the index `-⌈H / 64⌉` (`JPoints.Fast.wordPrimes`), the long table for chunks of `8 cb` words
(`JPoints.Fast.longTable`), and the phase deltas of the chunks (`JPoints.Fast.chunkPhases`). -/
def wordTables (wsel : List PrimeData) (H nb lmax : Nat) :
    Nat × Array WordPrime × ByteArray × Array UInt32 :=
  let cb := chunkBlocks nb lmax
  let wps := wordPrimes wsel (8 * cb) (-(((H + 63) / 64 : Nat) : Int)) H
  (cb, wps, longTable wsel (8 * cb), chunkPhases wps (8 * cb) ((nb + cb - 1) / cb))

/-- The context of the rows of the search for the curve with the coefficient list `cs` of degree
`deg`, the bounds `H`, `all`, `W`, the number `rows` of the rows and the tuning `tu`: the word
primes of `JPoints.Fast.wordChoice`, with their long table for chunks of at most `tu.chunk` words,
`256` by default (`JPoints.Fast.wordTables`); the condition at 2 when the rows have at least
`4 · 10⁹` words of the word primes in all, about twenty times the cost of its table; the bit
primes, the other primes up to `61` by their rates and then the larger ones in increasing order,
by `JPoints.Fast.pickBits` for the expected number of the triples after the words; the intervals
of the real region (`JPoints.Fast.regionFor`). -/
def mkCtx (cs : List Int) (deg H rows : Nat) (all : Bool) (W : Option Nat) (tu : Tuning) : Ctx :=
  let (small, wsel, rest) := wordChoice cs deg H tu
  let nw := H / 64 + (H + 63) / 64 + 1
  let nb := (nw + 7) / 8
  let t2 := twoadicFor cs (tu.twoadic.getD (4000000000 ≤ rows * nb * 8 * wsel.length))
  let S := (rows * (2 * H + 1)).toFloat * 0.6 *
    (t2.count.toFloat / (7 * 32 * 32 * 32 : Nat).toFloat) * wsel.foldl (· * ·.rate) 1
  let bps := pickBits cs deg small tu.bits (rest ++ oddPrimes.filter (61 < ·)) S #[]
  let cOff := 64 * ((H + 63) / 64)
  let e := edgeMask nw (ones <<< (cOff - H).toUInt64) (ones >>> (63 - H % 64).toUInt64)
  let l := 8 * (nb - 1)
  let (cb, wps, tab, dph) := wordTables wsel H nb (tu.chunk.getD 256)
  { cs, H, all, W, bps, bres := bps.map (bitResidues H cOff), cOff, nb := nb.toUSize
    hU := H.toUSize, use2 := !t2.masks.isEmpty, wps, tab
    steps := ((wsel.filter (·.dead0)).map (·.p)).toArray ++ (bps.filter (·.dead0)).map (·.p)
    h64 := ((64 - H % 64) % 64).toUSize, mask2 := t2.masks, alive2 := t2.alive,
    m₀ := e 0, m₁ := e 1, m₂ := e 2, m₃ := e 3, m₄ := e 4, m₅ := e 5, m₆ := e 6, m₇ := e 7,
    l₀ := e l, l₁ := e (l + 1), l₂ := e (l + 2), l₃ := e (l + 3), l₄ := e (l + 4),
    l₅ := e (l + 5), l₆ := e (l + 6), l₇ := e (l + 7), wl := l.toUSize
    region := regionFor cs H cOff nb wsel.length tu, hI := .ofNat H, cI := .ofNat cOff
    nbI := .ofNat nb, cb := cb.toUSize, dph }

/-! ### The bits of a row -/

/-- Whether the triple `(a, b, c)` passes the tests of the bit primes from the index `k`. -/
def bitPass (bps : Array PrimeData) (a b c : Int) (k : Nat) : Bool :=
  if h : k < bps.size then bps[k].admits a b c && bitPass bps a b c (k + 1) else true
termination_by bps.size - k

/-- Whether the class of the triple `(a, b, c)` with `a ≥ 0` modulo the prime `p = r.p` is
admitted, computed in words from `aU = a`, `bh = b + H`, the bit position `n = c + cOff` and the
residues `r = JPoints.Fast.bitResidues H cOff d`: for `p ∤ a` the entry of `d.t1` at
`(b / a, c / a)`, for `p ∣ a`, `p ∤ b` the entry of `d.t0` at `c / b`, every class for `p ∣ a`,
`p ∣ b`, each quotient modulo `p` by one multiplication with an inverse and one remainder. It equals
`d.admits a b c` (`JPoints.Fast.PrimeData.admits`, the same entries) when `a`, `b + H` and `n` are
below `2 ^ 32` and `0 < p < 256`, so that the products stay below `2 ^ 64`. -/
@[inline] def PrimeData.admitsWords (d : PrimeData) (r : BitResidues) (aU bh n : UInt64) :
    Bool :=
  let ra := aU % r.p
  if ra == 0 then
    let rb := (bh + r.rb) % r.p
    rb == 0 || d.t0.get! ((n + r.rc) * (d.inv.get! rb.toNat).toUInt64 % r.p).toNat != 0
  else
    let i := (d.inv.get! ra.toNat).toUInt64
    d.t1.get! ((bh + r.rb) * i % r.p * r.p + (n + r.rc) * i % r.p).toNat != 0

/-- Whether the triple `(a, b, c)` with `a ≥ 0` passes the tests of the bit primes `bps` from the
index `k`, computed in words from `aU = a`, `bh = b + H` and `n = c + cOff` with the data `rs` of
the primes (`JPoints.Fast.PrimeData.admitsWords`). It equals `JPoints.Fast.bitPass bps a b c k`
when `rs = bps.map (JPoints.Fast.bitResidues H cOff)`, `a`, `b + H` and `n` are below `2 ^ 32` and
the primes are below `256`. -/
def bitPassWords (bps : Array PrimeData) (rs : Array BitResidues) (aU bh n : UInt64) (k : Nat) :
    Bool :=
  if h : k < bps.size ∧ k < rs.size then
    bps[k].admitsWords rs[k] aU bh n && bitPassWords bps rs aU bh n (k + 1)
  else true
termination_by bps.size - k

/-- The array `out` with the points over the triple of the bit position `n` of the row `(a, b)`
pushed, if the triple passes the tests of the bit primes (`JPoints.Fast.bitPassWords`, in words),
is not on the conic `b² = 4ac` and is coprime. -/
@[noinline] def survivor (ctx : Ctx) (a b : Int) (n : USize) (out : Array Point) : Array Point :=
  let c : Int := (n.toNat : Int) - ctx.cOff
  if bitPassWords ctx.bps ctx.bres a.toNat.toUInt64 (b + ctx.H).toNat.toUInt64 n.toUInt64 0 &&
      b * b != 4 * a * c && natGcd (natGcd a.natAbs b.natAbs) c.natAbs == 1 then
    pushPoints ctx.cs ctx.H ctx.all ctx.W a b c out
  else out

/-- The array `out` with the points of the set bits of `x`, the word of the bit positions from
`base`, pushed in increasing order (`JPoints.Fast.survivor`), for at most `fuel` bits; with `first`
set, only as long as `out` is empty. -/
@[specialize first] def bitsLoop (ctx : Ctx) (first : Bool) (a b : Int) (base : USize)
    (x : UInt64) (out : Array Point) : Nat → Array Point
  | 0 => out
  | fuel + 1 =>
    if x == 0 || first && !out.isEmpty then out
    else
      bitsLoop ctx first a b base (x &&& (x - 1)) (survivor ctx a b (base + (ctz x).toUSize) out)
        fuel

/-- The array `out` with the points of the set bits of the eight words `x₀, …, x₇` of the bit
positions from `base` pushed in increasing order; with `first` set, only as long as `out` is empty
(`JPoints.Fast.bitsLoop`). -/
@[noinline, specialize first] def blockBits (ctx : Ctx) (first : Bool) (a b : Int) (base : USize)
    (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64) (out : Array Point) : Array Point :=
  let out := bitsLoop ctx first a b base x₀ out 64
  let out := bitsLoop ctx first a b (base + 64) x₁ out 64
  let out := bitsLoop ctx first a b (base + 128) x₂ out 64
  let out := bitsLoop ctx first a b (base + 192) x₃ out 64
  let out := bitsLoop ctx first a b (base + 256) x₄ out 64
  let out := bitsLoop ctx first a b (base + 320) x₅ out 64
  let out := bitsLoop ctx first a b (base + 384) x₆ out 64
  bitsLoop ctx first a b (base + 448) x₇ out 64

/-! ### The words of a row -/

/-- The sieve of the row `(a, b)` from the block of the words `w, …, w + 7` on, with `nb` blocks
left: the words `x₀, …, x₇` of the block ANDed with the eight words of the class of the row of
the word primes from the index `k` on, of the `K` of them, read from the long table `tab` at the
offset of the prime in the chunk (`co`) plus the byte `wo` of the block in the chunk, then the
points of their set bits pushed onto `out` (`JPoints.Fast.blockBits`), then the next block, eight
words and `64` bytes on, from the fill word `fill`, cut to the row when it is the last block of
the row (`w + 8 = ctx.wl`); with `first` set, the points of a block only as long as `out` is
empty (`JPoints.Fast.blockBits`). The search calls it with `tab = ctx.tab` and
`K = ctx.wps.usize`, which are parameters so that the prime loop reads nothing of `ctx`; it has no
test of `out` of its own, which would cost registers in the prime loop. -/
-- lint: allow long-proof: the hot loop stays one function, since a call inside it spills the words
@[specialize first] def blockLoop (ctx : Ctx) (first : Bool) (tab : ByteArray) (K : USize)
    (co : Array UInt32) (hco : K ≤ co.usize) (a b : Int) (fill : UInt64) (w wo nb k : USize)
    (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64) (out : Array Point) : Array Point :=
  if hk : k < K then
    let o :=
      (co.uget k (Array.toNat_lt_size_of_lt_usize (USize.lt_of_lt_of_le hk hco))).toUSize + wo
    if h : 64 ≤ tab.usize ∧ o < tab.usize - 64 then
      blockLoop ctx first tab K co hco a b fill w wo nb (k + 1)
        (x₀ &&& rd64 tab o (toNat_add_le_of_lt h))
        (x₁ &&& rd64 tab (o + 8) (toNat_add_add_le (by decide) h))
        (x₂ &&& rd64 tab (o + 16) (toNat_add_add_le (by decide) h))
        (x₃ &&& rd64 tab (o + 24) (toNat_add_add_le (by decide) h))
        (x₄ &&& rd64 tab (o + 32) (toNat_add_add_le (by decide) h))
        (x₅ &&& rd64 tab (o + 40) (toNat_add_add_le (by decide) h))
        (x₆ &&& rd64 tab (o + 48) (toNat_add_add_le (by decide) h))
        (x₇ &&& rd64 tab (o + 56) (toNat_add_add_le (by decide) h)) out
    else blockLoop ctx first tab K co hco a b fill w wo nb (k + 1) x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out
  else
    let out := if x₀ ||| x₁ ||| x₂ ||| x₃ ||| x₄ ||| x₅ ||| x₆ ||| x₇ == 0 then out
      else blockBits ctx first a b (64 * w) x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out
    if hb : nb ≤ 1 then out
    else if w + 8 == ctx.wl then
      blockLoop ctx first tab K co hco a b fill (w + 8) (wo + 64) (nb - 1) 0 (fill &&& ctx.l₀)
        (fill &&& ctx.l₁) (fill &&& ctx.l₂) (fill &&& ctx.l₃) (fill &&& ctx.l₄) (fill &&& ctx.l₅)
        (fill &&& ctx.l₆) (fill &&& ctx.l₇) out
    else
      blockLoop ctx first tab K co hco a b fill (w + 8) (wo + 64) (nb - 1) 0 fill fill fill fill
        fill fill fill fill out
termination_by (nb.toNat, K.toNat - k.toNat)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (USize.toNat_sub_one_lt hb)
    | exact Prod.Lex.right _ (USize.toNat_sub_toNat_add_one_lt hk)

/-- The entry `i` of `xs`, or `0` beyond its end, by a test in `USize`. -/
@[inline] def get32 (xs : Array UInt32) (i : USize) : UInt32 :=
  if h : i < xs.usize then xs.uget i (Array.toNat_lt_size_of_lt_usize h) else 0

/-- The class offsets `co` of the row `(a, b)` (`aU = a`, `bh = b + H`) at the word primes from
the index `k`: for the word prime `q` of the prime `p = q.p`, the byte
`q.base + ((a mod p) p + (b mod p)) q.stride + 8 q.f` of the long table, the word of the phase
`q.f` of the first word of the row in the class block of `(a mod p, b mod p)`, where
`b mod p = (b + H + q.hp) mod p`. -/
def rowOffsets (wps : Array WordPrime) (aU bh k : USize) (co : Array UInt32)
    (hco : wps.usize ≤ co.usize) : { co : Array UInt32 // wps.usize ≤ co.usize } :=
  if h : k < wps.usize then
    let q := wps.uget k (Array.toNat_lt_size_of_lt_usize h)
    let o := q.base + (aU % q.p * q.p + (bh + q.hp) % q.p) * q.stride + 8 * q.f
    rowOffsets wps aU bh (k + 1)
      (co.uset k o.toUInt32 (Array.toNat_lt_size_of_lt_usize (USize.lt_of_lt_of_le h hco)))
      (by rwa [Array.usize_uset])
  else ⟨co, hco⟩
termination_by wps.usize.toNat - k.toNat
decreasing_by exact USize.toNat_sub_toNat_add_one_lt h

/-- The increments `aux` of the class offsets of the rows `(a, b), (a, b + m), …` (`aU = a`) at
the word primes from the index `k`, written by `Array.set!`: for the word prime `q` of the prime
`p = q.p`, at the index `3 k` the increment `(m mod p) q.stride`, at `3 k + 1` the end
`q.base + ((a mod p) p + p) q.stride + 8 q.f` of the class blocks of `a mod p`, shifted by the
phase, and at `3 k + 2` their span `p q.stride`, each modulo `2 ^ 32`. -/
def offsetIncrements (wps : Array WordPrime) (aU m k : USize) (aux : Array UInt32) : Array UInt32 :=
  if h : k < wps.usize then
    let q := wps.uget k (Array.toNat_lt_size_of_lt_usize h)
    let i := 3 * k.toNat
    let aux := aux.set! i (m % q.p * q.stride).toUInt32
    let aux := aux.set! (i + 1) (q.base + (aU % q.p * q.p + q.p) * q.stride + 8 * q.f).toUInt32
    offsetIncrements wps aU m (k + 1) (aux.set! (i + 2) (q.p * q.stride).toUInt32)
  else aux
termination_by wps.usize.toNat - k.toNat
decreasing_by exact USize.toNat_sub_toNat_add_one_lt h

/-- The class offsets `co` of the row `(a, b + m)` from those of the row `(a, b)` at the word
primes from the index `k`, by the increments `aux` of the step `m`
(`JPoints.Fast.offsetIncrements`): each offset plus the increment, less the span when the sum
reaches the end, so that the offset of the class `(a mod p, b mod p)` becomes that of
`(a mod p, (b + m) mod p)` at the same phase; all in `UInt32`, read from `aux` by
`JPoints.Fast.get32`. -/
def nextOffsets (wps : Array WordPrime) (aux : Array UInt32) (k : USize) (co : Array UInt32)
    (hco : wps.usize ≤ co.usize) : { co : Array UInt32 // wps.usize ≤ co.usize } :=
  if h : k < wps.usize then
    let hk := Array.toNat_lt_size_of_lt_usize (USize.lt_of_lt_of_le h hco)
    let o := co.uget k hk + get32 aux (3 * k)
    let o := if get32 aux (3 * k + 1) ≤ o then o - get32 aux (3 * k + 2) else o
    nextOffsets wps aux (k + 1) (co.uset k o hk) (by rwa [Array.usize_uset])
  else ⟨co, hco⟩
termination_by wps.usize.toNat - k.toNat
decreasing_by exact USize.toNat_sub_toNat_add_one_lt h

/-- The offsets `cw` of the chunk `c` of the row whose class offsets are `co`, at the word primes
from the index `k`: each class offset plus the phase delta of the chunk, the entry `c K + k` of
`ctx.dph` for the `K` word primes (`JPoints.Fast.chunkPhases`), in `UInt32`, so that the offset of
the prime `p` is that of the phase `(f + c L) mod p` in the class block of the row. -/
def chunkOffsets (ctx : Ctx) (co : Array UInt32) (hco : ctx.wps.usize ≤ co.usize) (c k : USize)
    (cw : Array UInt32) (hcw : ctx.wps.usize ≤ cw.usize) :
    { cw : Array UInt32 // ctx.wps.usize ≤ cw.usize } :=
  if h : k < ctx.wps.usize then
    let o := co.uget k (Array.toNat_lt_size_of_lt_usize (USize.lt_of_lt_of_le h hco)) +
      get32 ctx.dph (c * ctx.wps.usize + k)
    chunkOffsets ctx co hco c (k + 1)
      (cw.uset k o (Array.toNat_lt_size_of_lt_usize (USize.lt_of_lt_of_le h hcw)))
      (by rwa [Array.usize_uset])
  else ⟨cw, hcw⟩
termination_by ctx.wps.usize.toNat - k.toNat
decreasing_by exact USize.toNat_sub_toNat_add_one_lt h

/-! ### The real region of a row -/

/-- The array `co` with the range `[jl, je)` written at the indices `k` and `k + 1` (by
`Array.set!`), or `[0, 0)` when it is empty. -/
@[inline] def writeRange (co : Array UInt32) (k : Nat) (jl je : Int64) : Array UInt32 :=
  if jl < je then (co.set! k jl.toUInt64.toUInt32).set! (k + 1) je.toUInt64.toUInt32
  else (co.set! k 0).set! (k + 1) 0

theorem size_writeRange (co : Array UInt32) (k : Nat) (jl je : Int64) :
    (writeRange co k jl je).size = co.size := by
  simp only [writeRange]
  split <;> simp only [Array.size_set!]

/-- The array `co` with the range `[jl, je)` of the blocks of a row inside the cut `[lo, hi]`
written at the indices `k` and `k + 1` (`JPoints.Fast.writeRange`): `jl = 0` if `lo ≤ -H` and
`jl = ⌈(lo + cOff) / 512⌉` otherwise, `je = nb` if `hi ≥ H` and `je = ⌊(hi + cOff + 1) / 512⌋`
otherwise, both clamped to `[0, nb]`, so that every `c ∈ [-H, H]` of a block `j ∈ [jl, je)` (the
bit positions `512 j` to `512 j + 511`, `c = n - cOff`) lies in `[lo, hi]`. -/
@[inline] def writeBlocks (ctx : Ctx) (co : Array UInt32) (k : Nat) (lo hi : Int64) :
    Array UInt32 :=
  let jl := if lo ≤ -ctx.hI then (0 : UInt64).toInt64
    else min ctx.nbI ((lo + ctx.cI + (511 : UInt64).toInt64) >>> (9 : UInt64).toInt64)
  let je := if ctx.hI ≤ hi then ctx.nbI
    else max (0 : UInt64).toInt64 ((hi + ctx.cI + (1 : UInt64).toInt64) >>> (9 : UInt64).toInt64)
  writeRange co k jl je

theorem size_writeBlocks (ctx : Ctx) (co : Array UInt32) (k : Nat) (lo hi : Int64) :
    (writeBlocks ctx co k lo hi).size = co.size :=
  size_writeRange ..

/-- The array `co` with the range of the blocks of the row `(a, b)` inside the cut of the interval
of `r` written at the indices `k` and `k + 1`: `JPoints.Fast.writeBlocks` of the cut `[lo, hi]` of
`JPoints.Fast.RegionEnds.cutLo` and `JPoints.Fast.RegionEnds.cutHi`, taken by their cases, so that
the products of the case `a > 0` are shared. -/
@[inline] def writeCut (ctx : Ctx) (r : RegionEnds) (a b : Int64) (co : Array UInt32) (k : Nat) :
    Array UInt32 :=
  if (0 : UInt64).toInt64 < a then writeBlocks ctx co k (r.loPos a b) (r.hiPos a b)
  else if a == (0 : UInt64).toInt64 && (0 : UInt64).toInt64 < b then
    writeBlocks ctx co k (r.loZero b) (r.hiZero b)
  else writeBlocks ctx co k (1 : UInt64).toInt64 (0 : UInt64).toInt64

theorem writeCut_eq_writeBlocks (ctx : Ctx) (r : RegionEnds) (a b : Int64) (co : Array UInt32)
    (k : Nat) : writeCut ctx r a b co k = writeBlocks ctx co k (r.cutLo a b) (r.cutHi a b) := by
  simp only [writeCut, RegionEnds.cutLo, RegionEnds.cutHi]
  split
  · rfl
  · split <;> rfl

theorem size_writeCut (ctx : Ctx) (r : RegionEnds) (a b : Int64) (co : Array UInt32) (k : Nat) :
    (writeCut ctx r a b co k).size = co.size := by
  rw [writeCut_eq_writeBlocks, size_writeBlocks]

/-- The array `co` with the ranges of the blocks of the row `(a, b)` inside the cuts of the
intervals `i, i + 1, …` of the region written (`JPoints.Fast.writeCut`), the range of the
interval `i` at the indices `ctx.wps.size + 2 i` and `ctx.wps.size + 2 i + 1`; a write beyond the
end of `co` is dropped (`Array.set!`). -/
def regionRanges (ctx : Ctx) (a b : Int64) (co : Array UInt32) (i : USize) : Array UInt32 :=
  if h : i < ctx.region.usize then
    regionRanges ctx a b
      (writeCut ctx (ctx.region.uget i (Array.toNat_lt_size_of_lt_usize h)) a b co
        (ctx.wps.size + 2 * i.toNat)) (i + 1)
  else co
termination_by ctx.region.usize.toNat - i.toNat
decreasing_by exact USize.toNat_sub_toNat_add_one_lt h

theorem size_regionRanges (ctx : Ctx) (a b : Int64) (co : Array UInt32) (i : USize) :
    (regionRanges ctx a b co i).size = co.size := by
  fun_induction regionRanges ctx a b co i <;> simp_all only [size_writeCut]

theorem usize_regionRanges (ctx : Ctx) (a b : Int64) (co : Array UInt32) (i : USize) :
    (regionRanges ctx a b co i).usize = co.usize := by
  simp only [Array.usize, size_regionRanges]

/-- The array `out` with the points of the `m` blocks from the block `j` of the row `(a, b)`
pushed, in the chunk that starts at the block `cj` and whose offsets are `co`: by
`JPoints.Fast.blockLoop` from the word `8 j` and the byte `64 (j - cj)` of the chunk, with the
masks of the block `j`: those of the first block for `j = 0`, those of the last block for
`j = nb - 1`, and the fill word for the blocks between; with `first` set, nothing when `out` is
not empty. -/
@[inline] def runBlocks (ctx : Ctx) (first : Bool) (co : Array UInt32)
    (hco : ctx.wps.usize ≤ co.usize) (a b : Int) (fill : UInt64) (cj j m : USize)
    (out : Array Point) : Array Point :=
  if first && !out.isEmpty then out
  else if j == 0 then
    blockLoop ctx first ctx.tab ctx.wps.usize co hco a b fill 0 0 m 0 (fill &&& ctx.m₀)
      (fill &&& ctx.m₁) (fill &&& ctx.m₂) (fill &&& ctx.m₃) (fill &&& ctx.m₄) (fill &&& ctx.m₅)
      (fill &&& ctx.m₆) (fill &&& ctx.m₇) out
  else if j + 1 == ctx.nb then
    blockLoop ctx first ctx.tab ctx.wps.usize co hco a b fill (8 * j) (64 * (j - cj)) m 0
      (fill &&& ctx.l₀) (fill &&& ctx.l₁) (fill &&& ctx.l₂) (fill &&& ctx.l₃) (fill &&& ctx.l₄)
      (fill &&& ctx.l₅) (fill &&& ctx.l₆) (fill &&& ctx.l₇) out
  else
    blockLoop ctx first ctx.tab ctx.wps.usize co hco a b fill (8 * j) (64 * (j - cj)) m 0 fill
      fill fill fill fill fill fill fill out

/-- The start of the range `[l, h)` of the interval `i` of the region that the row wrote into `co`
after the class offsets (`JPoints.Fast.regionRanges`), clamped to the run `[j, je]`. -/
@[inline] def rangeLo (ctx : Ctx) (co : Array UInt32) (i : Nat) (j je : USize) : USize :=
  let l := (co[ctx.wps.size + 2 * i]!).toUSize
  if l < j then j else if je < l then je else l

/-- The end of the range `[l, h)` of the interval `i` of the region that the row wrote into `co`
after the class offsets (`JPoints.Fast.regionRanges`), clamped to `[JPoints.Fast.rangeLo, je]`. -/
@[inline] def rangeHi (ctx : Ctx) (co : Array UInt32) (i : Nat) (j je : USize) : USize :=
  let l := rangeLo ctx co i j je
  let h := (co[ctx.wps.size + 2 * i + 1]!).toUSize
  if h < l then l else if je < h then je else h

/-- The array `out` with the points of the blocks `j, …, je - 1` of the chunk of the row `(a, b)`
that starts at the block `cj` and whose offsets are `cw` pushed, without those in the range of the
interval `i` of the region that the row wrote into `co` (`JPoints.Fast.regionRanges`): the blocks
below the range and those above it, its ends clamped to the run (`JPoints.Fast.rangeLo`,
`JPoints.Fast.rangeHi`), each part sieved by `JPoints.Fast.runBlocks`, with `first` passed on. -/
@[inline] def runLast (ctx : Ctx) (first : Bool) (co cw : Array UInt32)
    (hcw : ctx.wps.usize ≤ cw.usize) (a b : Int) (fill : UInt64) (cj : USize) (i : Nat)
    (j je : USize) (out : Array Point) : Array Point :=
  let l := rangeLo ctx co i j je
  let h := rangeHi ctx co i j je
  let out := if j < l then runBlocks ctx first cw hcw a b fill cj j (l - j) out else out
  if h < je then runBlocks ctx first cw hcw a b fill cj h (je - h) out else out

/-- The array `out` with the points of the blocks `j, …, je - 1` of the chunk of the row `(a, b)`
that starts at the block `cj` and whose offsets are `cw` pushed, without those in the ranges of the
intervals `i, i + 1, …` of the region that the row wrote into `co`
(`JPoints.Fast.regionRanges`): the run is cut by the range of the interval `i`
(`JPoints.Fast.rangeLo`, `JPoints.Fast.rangeHi`), and the parts below and above it by the ranges of
the next intervals, those of the last interval by `JPoints.Fast.runLast`, with `first` passed on. -/
@[specialize first] def runRanges (ctx : Ctx) (first : Bool) (co cw : Array UInt32)
    (hcw : ctx.wps.usize ≤ cw.usize) (a b : Int) (fill : UInt64) (cj : USize) (i : Nat)
    (j je : USize) (out : Array Point) : Array Point :=
  if i + 1 < ctx.region.size then
    let l := rangeLo ctx co i j je
    let h := rangeHi ctx co i j je
    let out := if j < l then runRanges ctx first co cw hcw a b fill cj (i + 1) j l out else out
    if h < je then runRanges ctx first co cw hcw a b fill cj (i + 1) h je out else out
  else runLast ctx first co cw hcw a b fill cj i j je out
termination_by ctx.region.size - i

/-- The end of the blocks from the block `j` on that lie in the ranges of the region that a row
wrote into `co` after its class offsets (`JPoints.Fast.regionRanges`), by the ranges of the
intervals `i, i + 1, …` in turn, the range of the interval `i` at the indices `k` and `k + 1`
(`JPoints.Fast.chunkLoop` calls it with `i = 0` and `k = ctx.wps.size`): `j` moved to the end of
each range that contains it, up to the last interval or the end of `co`, so that every block from
`j` up to the result lies in a range. -/
def coverEnd (ctx : Ctx) (co : Array UInt32) (i k j : USize) : USize :=
  if h : i < ctx.region.usize ∧ k < co.usize ∧ k + 1 < co.usize then
    let e := (co.uget (k + 1) (Array.toNat_lt_size_of_lt_usize h.2.2)).toUSize
    coverEnd ctx co (i + 1) (k + 2)
      (if (co.uget k (Array.toNat_lt_size_of_lt_usize h.2.1)).toUSize ≤ j ∧ j < e then e else j)
  else j
termination_by ctx.region.usize.toNat - i.toNat
decreasing_by exact USize.toNat_sub_toNat_add_one_lt h.1

/-- The end of the chunk of a row of `nb` blocks that starts at the block `j`, for chunks of `cb`
blocks: `j + cb`, or `nb` for the last chunk. -/
@[inline] def chunkEnd (nb cb j : USize) : USize :=
  if 0 < cb ∧ cb < nb - j then j + cb else nb

theorem toNat_lt_toNat_chunkEnd {nb cb j : USize} (h : j < nb) :
    j.toNat < (chunkEnd nb cb j).toNat := by
  rw [chunkEnd]
  split
  · next hc =>
    have h2 := USize.lt_iff_toNat_lt.1 hc.2
    rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt h)] at h2
    rw [USize.toNat_add, Nat.mod_eq_of_lt (by lia [USize.toNat_lt_two_pow_numBits nb])]
    lia [USize.lt_iff_toNat_lt.1 hc.1, USize.toNat_zero]
  · exact USize.lt_iff_toNat_lt.1 h

/-- The array `out` with the points of the blocks `j, …, je - 1` of a chunk of the row `(a, b)`
pushed, the chunk starting at the block `j` and its offsets `cw`: all of them
(`JPoints.Fast.runBlocks`) when the region has no intervals, otherwise those outside the ranges of
the region in `co`, by `JPoints.Fast.runLast` for one interval and by `JPoints.Fast.runRanges` for
more, with `first` passed on. -/
@[inline] def sieveChunk (ctx : Ctx) (first : Bool) (co cw : Array UInt32)
    (hcw : ctx.wps.usize ≤ cw.usize) (a b : Int) (fill : UInt64) (j je : USize)
    (out : Array Point) : Array Point :=
  if ctx.region.size = 0 then runBlocks ctx first cw hcw a b fill j j (je - j) out
  else if ctx.region.size = 1 then runLast ctx first co cw hcw a b fill j 0 j je out
  else runRanges ctx first co cw hcw a b fill j 0 j je out

/-- The array `out` with the points of the chunks of the row `(a, b)` from the chunk `c` on,
whose first block is `j`, pushed (`JPoints.Fast.sieveChunk`), and the offsets `cw` of the last of
them: a chunk has `ctx.cb` blocks, the last one those up to the end of the row
(`JPoints.Fast.chunkEnd`); the offsets of the chunk `0` are the class offsets `co`, those of a
chunk `c ≥ 1` are computed into `cw` (`JPoints.Fast.chunkOffsets`). A chunk whose blocks come before
the block `e` that `JPoints.Fast.coverEnd` reaches from its first block, by the ranges of the region
in `co` taken in turn, lies in the ranges and is skipped without its offsets, together with the
chunks after it before the one that contains `e`: the loop goes on from the first block of the chunk
`e / ctx.cb` (from the next chunk, should that block not lie after the chunk), or ends when `e`
reaches the end of the row. With `first` set, the loop ends at the first chunk that it reaches with
`out` not empty, and the sieve of a chunk reads no bit and starts no run once `out` is not empty
(`JPoints.Fast.sieveChunk`). -/
@[specialize first] def chunkLoop (ctx : Ctx) (first : Bool) (co : Array UInt32)
    (hco : ctx.wps.usize ≤ co.usize) (a b : Int) (fill : UInt64) (c j : USize) (out : Array Point)
    (cw : { cw : Array UInt32 // ctx.wps.usize ≤ cw.usize }) :
    Array Point × { cw : Array UInt32 // ctx.wps.usize ≤ cw.usize } :=
  if j < ctx.nb ∧ (first && !out.isEmpty) = false then
    let je := chunkEnd ctx.nb ctx.cb j
    let e := coverEnd ctx co 0 ctx.wps.usize j
    if je ≤ e then
      if e < ctx.nb then
        let c' := e / ctx.cb
        if je ≤ c' * ctx.cb then chunkLoop ctx first co hco a b fill c' (c' * ctx.cb) out cw
        else chunkLoop ctx first co hco a b fill (c + 1) je out cw
      else (out, cw)
    else if c = 0 then
      chunkLoop ctx first co hco a b fill 1 je (sieveChunk ctx first co co hco a b fill j je out) cw
    else
      let ⟨cw, hcw⟩ := chunkOffsets ctx co hco c 0 cw.1 cw.2
      chunkLoop ctx first co hco a b fill (c + 1) je
        (sieveChunk ctx first co cw hcw a b fill j je out) ⟨cw, hcw⟩
  else (out, cw)
termination_by ctx.nb.toNat - j.toNat
decreasing_by all_goals lia [toNat_lt_toNat_chunkEnd (cb := ctx.cb) ‹j < ctx.nb ∧ _›.1]

/-- The array `out` with the points of the row `(a, b)` pushed (`aU = a`, `bh = b + H`), the class
offsets `co` of the row and the chunk offsets `cw`: the row is skipped when the condition at 2
admits no `c`; otherwise the fill word is that of the condition at 2 for `a ≠ 0` (all ones without
it), with only the odd `c` when `a` and `b` are even, and the blocks of the row are sieved by
`JPoints.Fast.blockLoop` from the offsets `co`, chunk by chunk when the row has more than one
(`JPoints.Fast.chunkLoop`); when the region has intervals, the ranges of the blocks inside their
cuts are written after the class offsets (`JPoints.Fast.regionRanges`), and only the other blocks
are sieved (`JPoints.Fast.sieveChunk`). With `first` set, once `out` is not empty no bit is read
and no further run or chunk is sieved, so that a row that starts with `out` empty lists only the
points of its first triple with points. -/
@[inline] def row (ctx : Ctx) (first : Bool) (a : Int) (aU : USize) (b : Int) (bh : USize)
    (out : Array Point) (co cw : { co : Array UInt32 // ctx.wps.usize ≤ co.usize }) :
    Array Point × { co : Array UInt32 // ctx.wps.usize ≤ co.usize } ×
      { cw : Array UInt32 // ctx.wps.usize ≤ cw.usize } :=
  let i₂ := (aU % 64 * 64 + (bh + ctx.h64) % 64).toNat
  if ctx.use2 && aU != 0 && !ctx.alive2[i₂]! then (out, co, cw)
  else
    let fill := if ctx.use2 && aU != 0 then ctx.mask2[i₂]! else ones
    let fill := if aU % 2 == 0 && (bh + ctx.hU) % 2 == 0 then fill &&& oddMask else fill
    if ctx.region.size = 0 then
      if ctx.nb ≤ ctx.cb then (runBlocks ctx first co.1 co.2 a b fill 0 0 ctx.nb out, co, cw)
      else
        let (out, cw) := chunkLoop ctx first co.1 co.2 a b fill 0 0 out cw
        (out, co, cw)
    else
      let cr := regionRanges ctx (.ofInt a) (.ofInt b) co.1 0
      have hcr : ctx.wps.usize ≤ cr.usize := by rw [usize_regionRanges]; exact co.2
      if ctx.nb ≤ ctx.cb then (sieveChunk ctx first cr cr hcr a b fill 0 ctx.nb out, ⟨cr, hcr⟩, cw)
      else
        let (out, cw) := chunkLoop ctx first cr hcr a b fill 0 0 out cw
        (out, ⟨cr, hcr⟩, cw)

/-- The array `out` with the points of the `n` rows `(a, b), (a, b + m), (a, b + 2 m), …` pushed
(`aU = a`, `bh = b + H`, by `JPoints.Fast.row`), and the offsets: the class offsets `co` of the
row `(a, b)` moved to those of the next row after each row (`JPoints.Fast.nextOffsets`, by the
increments `aux` of the step `m`), and the chunk offsets `cw`. -/
def rowsLoop (ctx : Ctx) (a : Int) (aU : USize) (b : Int) (bh : USize) (m : Nat)
    (aux : Array UInt32) (out : Array Point)
    (co cw : { co : Array UInt32 // ctx.wps.usize ≤ co.usize }) :
    Nat → Array Point × { co : Array UInt32 // ctx.wps.usize ≤ co.usize } ×
      { cw : Array UInt32 // ctx.wps.usize ≤ cw.usize }
  | 0 => (out, co, cw)
  | n + 1 =>
    let (out, co, cw) := row ctx false a aU b bh out co cw
    rowsLoop ctx a aU (b + m) (bh + m.toUSize) m aux out (nextOffsets ctx.wps aux 0 co.1 co.2) cw
      n

/-- The first coordinates of the rows of the search: `0, …, H`, or only the squares among them
when `sq` is set. -/
def mainAs (H : Nat) (sq : Bool) : List Nat :=
  if sq then (List.range (H.sqrt + 1)).map fun k ↦ k * k else List.range (H + 1)

/-- The step of the rows of the first coordinate `a`: the product of the primes of `steps` that
divide `a`, so that only the rows `(a, b)` with `b` a multiple of it are searched. -/
def rowStep (steps : Array Nat) (a : Nat) : Nat :=
  steps.foldl (fun m p ↦ if a % p == 0 then m * p else m) 1

/-- The first row `(a, b)` of the first coordinate `a` with the step `m`, with `b + H`, and the
number of the rows: `b = m` and `⌊H / m⌋` rows for `a = 0`, `b = -⌊H / m⌋ m` and `2 ⌊H / m⌋ + 1`
rows for `a > 0`, the multiples `b` of `m` with `0 < b ≤ H` for `a = 0` and `|b| ≤ H` for
`a > 0`. -/
def firstRow (H a m : Nat) : Int × Nat × Nat :=
  if a = 0 then (m, H + m, H / m) else (-((H / m * m : Nat) : Int), H - H / m * m, 2 * (H / m) + 1)

/-- The array `out` with the points of the rows of the first coordinates `as` pushed, each `a`
with its rows `(a, b)` for the multiples `b` of the step `m` (`JPoints.Fast.rowStep`) from the
first row of `JPoints.Fast.firstRow`, by `JPoints.Fast.rowsLoop`: for each `a` the increments
of the class offsets (`JPoints.Fast.offsetIncrements`) and the class offsets of its first row
(`JPoints.Fast.rowOffsets`) are computed into `aux` and `co`, the arrays threaded through the
rows with the chunk offsets `cw`. -/
def mainPass (ctx : Ctx) (as : List Nat) (out : Array Point) (aux : Array UInt32)
    (co cw : { co : Array UInt32 // ctx.wps.usize ≤ co.usize }) : Array Point :=
  (as.foldl (fun (out, aux, co, cw) a ↦
    let m := rowStep ctx.steps a
    let (b, bh, n) := firstRow ctx.H a m
    let aux := offsetIncrements ctx.wps a.toUSize m.toUSize 0 aux
    let co := rowOffsets ctx.wps a.toUSize bh.toUSize 0 co.1 co.2
    let (out, co, cw) := rowsLoop ctx a a.toUSize b bh.toUSize m aux out co cw n
    (out, aux, co, cw))
    (out, aux, co, cw)).1

/-- The rows of `JPoints.Fast.rowsLoop` up to the first after which `out` is not empty: the array
`out` with the points of at most `n` rows `(a, b), (a, b + m), (a, b + 2 m), …` pushed
(`aU = a`, `bh = b + H`, by `JPoints.Fast.row` with `first` set, so that a row that starts with
`out` empty lists only the points of its first triple with points), and the offsets, stepped as in
`JPoints.Fast.rowsLoop`. -/
def rowsFirst (ctx : Ctx) (a : Int) (aU : USize) (b : Int) (bh : USize) (m : Nat)
    (aux : Array UInt32) (out : Array Point)
    (co cw : { co : Array UInt32 // ctx.wps.usize ≤ co.usize }) :
    Nat → Array Point × { co : Array UInt32 // ctx.wps.usize ≤ co.usize } ×
      { cw : Array UInt32 // ctx.wps.usize ≤ cw.usize }
  | 0 => (out, co, cw)
  | n + 1 =>
    let (out, co, cw) := row ctx true a aU b bh out co cw
    if out.isEmpty then
      rowsFirst ctx a aU (b + m) (bh + m.toUSize) m aux out (nextOffsets ctx.wps aux 0 co.1 co.2)
        cw n
    else (out, co, cw)

/-- The rows of `JPoints.Fast.mainPass` up to the first after which `out` is not empty: the array
`out` with the points of the rows of the first coordinates `as` pushed, those of each `a` as
`JPoints.Fast.mainPass` takes them, by `JPoints.Fast.rowsFirst`. -/
def mainFirst (ctx : Ctx) : List Nat → Array Point → Array UInt32 →
    { co : Array UInt32 // ctx.wps.usize ≤ co.usize } →
    { cw : Array UInt32 // ctx.wps.usize ≤ cw.usize } → Array Point
  | [], out, _, _, _ => out
  | a :: as, out, aux, co, cw =>
    let m := rowStep ctx.steps a
    let (b, bh, n) := firstRow ctx.H a m
    let aux := offsetIncrements ctx.wps a.toUSize m.toUSize 0 aux
    let co := rowOffsets ctx.wps a.toUSize bh.toUSize 0 co.1 co.2
    let (out, co, cw) := rowsFirst ctx a a.toUSize b bh.toUSize m aux out co cw n
    if out.isEmpty then mainFirst ctx as out aux co cw else out

/-- The arrays of the offsets of the rows of the context `ctx`, marked linear: the class offsets
with room for the ranges of the region after them, the chunk offsets, and the increments of the
class offsets, of `K + 2 R`, `K` and `3 K` entries for the `K` word primes and the `R` intervals
of the region. -/
def rowArrays (ctx : Ctx) : { co : Array UInt32 // ctx.wps.usize ≤ co.usize } ×
    { cw : Array UInt32 // ctx.wps.usize ≤ cw.usize } × Array UInt32 :=
  let K := ctx.wps.size
  let cw := (Array.replicate K (0 : UInt32)).markLinear
  let aux := (Array.replicate (3 * K) (0 : UInt32)).markLinear
  let co := (Array.replicate (K + 2 * ctx.region.size) (0 : UInt32)).markLinear
  if h : ctx.wps.usize ≤ co.usize then (⟨co, h⟩, ⟨cw, by simp [cw, K, Array.usize]⟩, aux)
  else
    let co := (Array.replicate K (0 : UInt32)).markLinear
    (⟨co, by simp [co, K, Array.usize]⟩, ⟨cw, by simp [cw, K, Array.usize]⟩, aux)

/-- The points of the search for the curve with the coefficient list `cs` and the bounds `H`,
`all` and `W`, with the tuning `tu`: those over the triples on the conic
(`JPoints.Fast.conicPass`), then those of the rows, pushed in this order onto an array. -/
def search (cs : List Int) (H : Nat) (all : Bool) (W : Option Nat) (tu : Tuning) :
    Array Point :=
  let out := conicPass cs H all W false (#[] : Array Point).markLinear
  let as := mainAs H (isUnitQuintic cs)
  let ctx := mkCtx cs (degree cs) H (as.length * (2 * H + 1)) all W tu
  let (co, cw, aux) := rowArrays ctx
  mainPass ctx as out aux co cw

/-- The first point of `JPoints.Fast.search cs H all W tu`, by its passes with an early exit: the
conic pass stops at the first triple over which a point lies (`JPoints.Fast.conicPass` with
`first` set), and the rows are searched only when it finds none, up to the first row that pushes
a point (`JPoints.Fast.mainFirst`), with the condition at 2 only when `tu` asks for it, since its
table costs more than the few rows that the search usually needs before its first point. -/
def searchFirst (cs : List Int) (H : Nat) (all : Bool) (W : Option Nat) (tu : Tuning) :
    Option Point :=
  match (conicPass cs H all W true (#[] : Array Point).markLinear)[0]? with
  | some p => some p
  | none =>
    let as := mainAs H (isUnitQuintic cs)
    let ctx := mkCtx cs (degree cs) H (as.length * (2 * H + 1)) all W
      { tu with twoadic := some (tu.twoadic.getD false) }
    let (co, cw, aux) := rowArrays ctx
    (mainFirst ctx as (#[] : Array Point).markLinear aux co cw)[0]?

/-- The points of `JPoints.bruteForce cs H all W` by the search with the tuning `tu`, for at most
seven coefficients, the degree at least `5` and `H ≤ JPoints.maxSearchHeight` (`2 ^ 26`); otherwise
by the brute force. -/
def fastPointsWith (tu : Tuning) (cs : List Int) (H : Nat) (all : Bool) (W : Option Nat) :
    List Point :=
  if cs.length ≤ 7 ∧ 5 ≤ degree cs ∧ H ≤ maxSearchHeight then (search cs H all W tu).toList
  else bruteForce cs H all W

/-- The points of `JPoints.bruteForce cs H all W`, in the same order, by the search with the
choices of its rule (`JPoints.Fast.fastPointsWith`). -/
def fastPoints (cs : List Int) (H : Nat) (all : Bool) (W : Option Nat) : List Point :=
  fastPointsWith {} cs H all W

/-- The first point of `JPoints.Fast.fastPointsWith tu cs H all W`, which is the first of
`JPoints.bruteForce cs H all W`: by the search with the tuning `tu` and an early exit
(`JPoints.Fast.searchFirst`) for at most seven coefficients, the degree at least `5` and
`H ≤ JPoints.maxSearchHeight` (`2 ^ 26`); otherwise by the brute force. -/
def fastFirstWith (tu : Tuning) (cs : List Int) (H : Nat) (all : Bool) (W : Option Nat) :
    Option Point :=
  if cs.length ≤ 7 ∧ 5 ≤ degree cs ∧ H ≤ maxSearchHeight then searchFirst cs H all W tu
  else (bruteForce cs H all W).head?

/-- The first point of `JPoints.bruteForce cs H all W` by the search with the choices of its rule
and an early exit (`JPoints.Fast.fastFirstWith`). -/
def fastFirst (cs : List Int) (H : Nat) (all : Bool) (W : Option Nat) : Option Point :=
  fastFirstWith {} cs H all W

/-! ### Examples

The search against the brute force, on curves with points at small heights, with and without
`-a` and `-w`, with the condition at 2 forced, and on curves with a real region. -/

#guard fastPoints [1, 4, 3, -8, 2, 8, 7] 8 false none ==
  bruteForce [1, 4, 3, -8, 2, 8, 7] 8 false none
#guard fastPoints [9, 4, 6, 5, 1, -4, -2] 6 true none ==
  bruteForce [9, 4, 6, 5, 1, -4, -2] 6 true none
#guard fastPoints [4, -6, 10, 8, -1, -10, 1] 6 true (some 30) ==
  bruteForce [4, -6, 10, 8, -1, -10, 1] 6 true (some 30)
#guard fastPoints [1, 178, 817, -274, 16, 1] 10 false none ==
  bruteForce [1, 178, 817, -274, 16, 1] 10 false none
#guard fastPointsWith { words := some 2, bits := some 3, twoadic := some true }
    [1, 6, 5, 22, 22, 8, 1] 10 true none ==
  bruteForce [1, 6, 5, 22, 22, 8, 1] 10 true none
#guard fastPointsWith { region := some true } [1, 2, -1, 3, 1, 2] 8 true none ==
  bruteForce [1, 2, -1, 3, 1, 2] 8 true none
#guard fastPointsWith { region := some true } [9, 4, 6, 5, 1, -4, -2] 6 true none ==
  bruteForce [9, 4, 6, 5, 1, -4, -2] 6 true none

-- The test of the bit primes in words against `bitPass`, on every triple of the box at `H = 12`
-- with the primes `3, …, 23` and `67, …, 251`.
#guard
  let ctx := mkCtx [1, 6, 5, 22, 22, 8, 1] 6 12 1 false none { words := some 0, bits := some 44 }
  ctx.bps.size == 44 && (List.range 13).all fun a ↦ (intRange 12).all fun b ↦
    (intRange 12).all fun c ↦
      bitPassWords ctx.bps ctx.bres a.toUInt64 (b + 12).toNat.toUInt64
        (c + ctx.cOff).toNat.toUInt64 0 == bitPass ctx.bps a b c 0

-- The first point by the early exit against the brute force: over `(0, 0, 1)`, over a triple of
-- the conic with `a = 1`, in the rows of `a = 0`, of `a = 1` and of `a = 3`, inside the row
-- `(1, 0)` of two even curves, whose triples `(1, 0, c)` with `c ≠ 0` pass every test, and none;
-- also with the real region forced (the rows with the condition at 2 are tested by the guard of
-- `fastPointsWith` with `twoadic := some true`).
#guard [[1, 6, 5, 22, 22, 8, 1], [1, 4, 3, -8, 2, 8, 7], [0, 1, -3, 2, 1, 1], [2, 0, 0, 0, 0, 0, 3],
    [-1, 0, 4, -7, 4, 6, -2], [-10, 8, -3, -6, -9, 6, -7], [-1, 0, 0, 0, 0, 0, -1],
    [-2, 0, 1, 0, 0, 0, -1]].all fun cs ↦
  [(false, none), (true, none), (true, some 3)].all fun (all, W) ↦
    [{}, { region := some true }].all fun tu ↦
      fastFirstWith tu cs 6 all W == (bruteForce cs 6 all W).head?

-- The conic pass skips the `s` divisible by `3` on a curve with `f₆ = -7`, a non-square modulo
-- `3`, which has no points at infinity modulo `3`.
#guard conicSkips (conicPrimes [-10, 8, -3, -6, -9, 6, -7]) 3 &&
  !conicSkips (conicPrimes [-10, 8, -3, -6, -9, 6, -7]) 1

-- The points of the row `(a, b)` of the search with the context `ctx`, from the class offsets of
-- `JPoints.Fast.rowOffsets`: all of them, or with `first` set those of the first triple that has
-- points.
private def rowPoints (ctx : Ctx) (a : Nat) (b : Int) (first : Bool := false) : Array Point :=
  let (co, cw, _) := rowArrays ctx
  let bh := (b + ctx.H).toNat.toUSize
  (row ctx first a a.toUSize b bh #[] (rowOffsets ctx.wps a.toUSize bh 0 co.1 co.2) cw).1

-- The class offsets of the rows `(a, b), (a, b + m), …, (a, b + (n - 1) m)` of the context `ctx`
-- stepped from those of the first row (`JPoints.Fast.nextOffsets`).
private def iteratedOffsets (ctx : Ctx) (a m : Nat) (b : Int) (n : Nat) : List (List UInt32) :=
  let (co, _, aux) := rowArrays ctx
  let aux := offsetIncrements ctx.wps a.toUSize m.toUSize 0 aux
  let co := rowOffsets ctx.wps a.toUSize (b + ctx.H).toNat.toUSize 0 co.1 co.2
  ((List.range n).foldl (fun (acc, co) _ ↦
      ((co.1.extract 0 ctx.wps.size).toList :: acc, nextOffsets ctx.wps aux 0 co.1 co.2))
    ([], co)).1.reverse

-- The class offsets of the rows `(a, b), (a, b + m), …, (a, b + (n - 1) m)` of the context `ctx`,
-- each computed by `JPoints.Fast.rowOffsets`.
private def directOffsets (ctx : Ctx) (a m : Nat) (b : Int) (n : Nat) : List (List UInt32) :=
  let (co, _, _) := rowArrays ctx
  (List.range n).map fun i ↦
    ((rowOffsets ctx.wps a.toUSize (b + (i * m : Nat) + ctx.H).toNat.toUSize 0 co.1 co.2).1.extract
      0 ctx.wps.size).toList

-- The class offsets stepped from row to row are those computed for each row, for steps below,
-- equal to and above the word primes, and the offsets are those of the layout: the class block
-- of `(a mod p, b mod p)` at the phase `f` of the row.
#guard
  let ctx := mkCtx [1, 6, 5, 22, 22, 8, 1] 6 300 1 false none { words := some 4 }
  ctx.wps.size == 4 && [(0, 1), (1, 3), (12, 7), (5, 13), (30, 1), (2, 105)].all fun (a, m) ↦
    iteratedOffsets ctx a m (-300) 40 == directOffsets ctx a m (-300) 40
#guard
  let ctx := mkCtx [1, 6, 5, 22, 22, 8, 1] 6 300 1 false none { words := some 4 }
  [(0, 0), (7, -300), (12, 5), (61, 299)].all fun (a, b) ↦
    (directOffsets ctx a 1 b 1).head! == ctx.wps.toList.map fun q ↦
      (q.base.toNat + ((a % q.p.toNat) * q.p.toNat + (b % (q.p.toNat : Int)).toNat) *
        q.stride.toNat + 8 * q.f.toNat).toUInt32

-- The offsets of the chunks: the class offsets plus the deltas of the phases `(f + c L) mod p`,
-- for rows of `20` blocks in chunks of `3` blocks (`L = 24`).
#guard
  let ctx := mkCtx [1, 6, 5, 22, 22, 8, 1] 6 5000 1 false none
    { words := some 3, bits := some 0, chunk := some 24 }
  let (co, cw, _) := rowArrays ctx
  let co := rowOffsets ctx.wps 7 (5000 - 4321) 0 co.1 co.2
  ctx.cb == 3 && ctx.nb == 20 && ctx.dph.size == 7 * ctx.wps.size &&
    (List.range 7).all fun c ↦
      ((chunkOffsets ctx co.1 co.2 c.toUSize 0 cw.1 cw.2).1.extract 0 ctx.wps.size).toList ==
        ctx.wps.toList.map fun q ↦
          (q.base.toNat + ((7 % q.p.toNat) * q.p.toNat + ((-4321 : Int) % (q.p.toNat : Int)).toNat)
            * q.stride.toNat + 8 * ((q.f.toNat + 24 * c) % q.p.toNat)).toUInt32

-- Rows of three blocks at `H = 600` in which the real region skips the first block (also for
-- `a = 0`), the middle one, the last one, and none, against the rows without the region.
#guard
  let ctx := mkCtx [1, 6, 5, 22, 22, 8, 1] 6 600 1 true none
    { words := some 1, bits := some 0, region := some true }
  [(1, 600), (0, 600), (220, -600), (3, -600), (1, -1)].all fun (a, b) ↦
    rowPoints ctx a b == rowPoints { ctx with region := #[] } a b

-- Rows of three blocks at `H = 600` cut into three chunks of one block and into two chunks of two
-- and one blocks, with and without the region, against the rows of one chunk.
#guard [some true, some false].all fun r ↦
  let ctx₀ := mkCtx [1, 6, 5, 22, 22, 8, 1] 6 600 1 true none
    { words := some 2, bits := some 0, region := r }
  [8, 16].all fun L ↦
    let ctx := mkCtx [1, 6, 5, 22, 22, 8, 1] 6 600 1 true none
      { words := some 2, bits := some 0, region := r, chunk := some L }
    ctx.cb == (L / 8).toUSize && ctx₀.cb == 3 &&
      [(1, 600), (0, 600), (220, -600), (3, -600), (1, -1), (5, 77)].all fun (a, b) ↦
        rowPoints ctx a b == rowPoints ctx₀ a b

-- Rows of three blocks at `H = 600` in chunks of one block on a curve with `f < 0` on the whole
-- line, whose region cuts the rows of `a = 0` and some rows of `a > 0` whole and others from their
-- first block up to the first, the second or the third block, so that the chunk loop ends or
-- jumps over the chunks in the cut, against the rows of one chunk.
#guard
  let ctx₀ := mkCtx [-3, 0, 1, 0, 0, 0, -2] 6 600 1 true none
    { words := some 2, bits := some 0, region := some true }
  let ctx := mkCtx [-3, 0, 1, 0, 0, 0, -2] 6 600 1 true none
    { words := some 2, bits := some 0, region := some true, chunk := some 8 }
  ctx.cb == 1 && ctx.region.size == 1 &&
    [(0, 5), (1, -1), (1, -40), (1, -60), (3, -40), (0, 0)].all fun (a, b) ↦
      rowPoints ctx a b == rowPoints ctx₀ a b

-- Rows of three blocks at `H = 600` of a sextic whose region is an interval open below and one
-- open above, in one chunk and in chunks of one block, against the rows without the region: the
-- ranges of the two intervals are the first and the last block in the row `(0, 1)`, the first
-- block and the first two in the row `(1, 48)` and the other way round in the row `(1, -48)`; the
-- row `(2, -2)`, whose first block lies in both ranges, has the only point of the search.
#guard [none, some 8].all fun L ↦
  let ctx := mkCtx [3, 2, -1, 4, 1, -2, -1] 6 600 1 true none
    { words := some 2, bits := some 0, region := some true, chunk := L }
  ctx.region.size == 2 &&
    [(0, 1), (1, 48), (1, -48), (2, -2), (3, -600), (0, 600)].all fun (a, b) ↦
      rowPoints ctx a b == rowPoints { ctx with region := #[] } a b

-- Rows of three blocks at `H = 600` of the even curve `f = -x⁶ - 1`, whose region is the whole
-- line, and of a sextic with `f < 0` on one bounded interval, with and without the region, in
-- one chunk and in chunks of one block: with `first` set the points of a row start the points of
-- the whole row and are empty only when those are.
#guard [some true, some false].all fun r ↦ [none, some 8].all fun L ↦
  [[-1, 0, 0, 0, 0, 0, -1], [1, 6, 5, 22, 22, 8, 1]].all fun cs ↦
    let ctx := mkCtx cs 6 600 1 true none { words := some 2, region := r, chunk := L }
    [(1, 0), (0, 1), (2, 0), (1, -1), (3, -5), (5, 77)].all fun (a, b) ↦
      let p := rowPoints ctx a b
      let q := rowPoints ctx a b true
      q.size ≤ p.size && q == p.extract 0 q.size && p.isEmpty == q.isEmpty

-- The row `(0, 1)` of the sextic has points over `(0, 1, -3)` and over `(0, 1, 0)`, and lists
-- fewer with `first` set, with and without the region, in one chunk and in chunks of one block.
#guard [some true, some false].all fun r ↦ [none, some 8].all fun L ↦
  let ctx := mkCtx [1, 6, 5, 22, 22, 8, 1] 6 600 1 true none
    { words := some 2, region := r, chunk := L }
  (rowPoints ctx 0 1 true).size < (rowPoints ctx 0 1).size

-- The search with rows of two blocks in chunks of one block, with the region, against the search
-- with rows of one chunk.
#guard fastPointsWith { words := some 3, region := some true, chunk := some 8 }
    [1, 178, 817, -274, 16, 1] 300 false none ==
  fastPointsWith { words := some 3, region := some true } [1, 178, 817, -274, 16, 1] 300 false none

end JPoints.Fast

end
