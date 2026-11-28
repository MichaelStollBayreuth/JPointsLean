/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Words

-- The `#guard` examples run code of the imported module at compile time.
meta import JPoints.Fast.Words

/-!
# The tables of the odd primes

At an odd prime `p` the fast search keeps the triples `(a, b, c)` whose class modulo `p` the test
of the sieve of `j-points` admits: for `p ∣ a` and `p ∣ b` every class; for `p ∣ a` and `p ∤ b`
those with points at infinity modulo `p` and `f(c / b)` a square; for `p ∤ a` those with
`(1, b / a, c / a)` admitted by the test of `point_on_j` or on the diagonal `c ≡ b² / 4`. Every
triple over which a point lies passes it, at every odd prime. The conic pass keeps the pairs
`(s, t)` of the triples `(s², 2 s t, t²)` whose classes modulo `p` it admits: for `p ∤ s` those with
`f(t / s)` a square modulo `p`, for `p ∣ s` those of a curve with points at infinity modulo `p`.

## Main definitions

* `JPoints.Fast.oddPrimes`: the odd primes up to `251`.
* `JPoints.Fast.degree`: the degree of a coefficient list.
* `JPoints.Fast.PrimeData`: the tables of the classes `(1, b, c)` and `(0, 1, c)` modulo a prime,
  with the inverses, built by `JPoints.Fast.primeData`.
* `JPoints.Fast.PrimeData.admits`: whether the class of a triple is admitted.
* `JPoints.Fast.ConicPrime`: the table of the classes of the pairs `(s, t)` of the conic pass
  modulo a prime, built by `JPoints.Fast.conicPrime` (`JPoints.Fast.squareValues`,
  `JPoints.Fast.conicTable`).
* `JPoints.Fast.longTable`: the words of every class `(a, b)` modulo the word primes `p < 64` in
  one table, the class blocks of each prime (`JPoints.Fast.classBlocks`) one after the other.
* `JPoints.Fast.WordPrime`: the position of the class blocks of a word prime in the long table,
  built by `JPoints.Fast.wordPrimes`.

## Implementation notes

The test is a copy in core Lean of the reference `JPoints.refAdmits12` of the proofs (in
`JPoints.Proof.Admits`), with tables for the functions that it calls on residues:
`JPoints.Fast.sqrtTable` for `JPoints.refSquareRoot`, `JPoints.Fast.invTable` for
`JPoints.refInverse`, `JPoints.Fast.remLoop` for the fold of `JPoints.refRemainder` (the same
steps, counted down), `JPoints.Fast.pointOnJ` and `JPoints.Fast.isPointOnJ` for
`JPoints.refPointOnJ` and `JPoints.refIsPointOnJ` (the same expressions in natural numbers, which
are nonnegative there), `JPoints.Fast.evalMod` for `JPoints.sexticForm` at `(x, 1)` reduced modulo
`p` (Horner's rule on the reduced coefficients), the table `t0` for `JPoints.refHasInfinity` and
`JPoints.refIsFSquare`, and the table `t1` for `JPoints.refIsPointOnJ`. The tables use the
homogeneity of the test, as the reference does: the class `(a, b, c)` with `p ∤ a` is that of
`(1, b / a, c / a)`, and the class with `p ∣ a`, `p ∤ b` that of `(0, 1, c / b)`. The table of the
conic pass (`JPoints.Fast.conicTable`) holds the test of every class `(i, j)` of a pair `(s, t)`,
read from the values `f(u)`, `u < p` (`JPoints.Fast.squareValues`), at `u = j i⁻¹`, so that the
test of a pair reads one byte per prime.

The long table has, for each word prime `p` and each class `(a, b)` modulo `p`, a class block of
the words `j = 0, …, p + L - 1` whose bit `k` says whether `(a, b, 64 j + k)` is admitted, `L` the
words of a chunk of a row, so that the `L` consecutive words of a chunk from any phase `t < p` are
in the block; the words come from the pattern of the `p` bits of the class, rotated to the phase of
the word and repeated by a multiplication with the word whose bits `0, p, 2p, …` are set
(`JPoints.Fast.combWord`), which has no carries since the pattern has `p` bits.

The pattern of a class `(a, b)` with `a ≠ 0` reads the row `b / a` of the table `t1` at the columns
`c / a`, which `JPoints.Fast.patternLoop` steps by the inverse of `a`, taking no remainder per bit,
and it sets each bit without a branch; a class `(0, b)` reads `t0` in the same way. The bytes of a
class block repeat with the period `p`, as its bits do (the bit `k` of the byte `y` is the bit
`(8 y + k) mod p` of the pattern), so that the block is written from its first `ℓ = p ⌊64 / p⌋`
bytes, computed as words into a small scratch array and repeated by copies
(`JPoints.Fast.copyRepeated`, by `ByteArray.copySlice`) to `ℓ ⌊256 / ℓ⌋` bytes in a second scratch
array and from there to the block: most bytes are copied, and only a few words per class are written
by the eight byte stores of `JPoints.Fast.wr64u`. The scratch arrays are not the long table, so that
every copy writes in place. The long table starts empty, with the capacity of all its bytes, and its
blocks are written in their order, so that every copy into it appends its bytes, in place.
-/

@[expose] public section

namespace JPoints.Fast

/-- The odd primes up to `251`, the sieving primes of the fast search. -/
def oddPrimes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

/-- The degree of the polynomial `∑ cᵢ Xⁱ` with the coefficient list `cs`: the largest index of a
nonzero entry of `cs`, or `0` if there is none (the specification's `JPoints.degree`). -/
def degree (cs : List Int) : Nat := (cs.reverse.dropWhile (· == 0)).length - 1

/-! ### The tables of the curve modulo a prime -/

/-- The coefficients `f₀, …, f₆` of the coefficient list `cs` reduced modulo `p`. -/
def coeffsMod (cs : List Int) (p : Nat) : Array Nat :=
  ((List.range 7).map fun k ↦ (cs.getD k 0 % (p : Int)).toNat).toArray

/-- The square roots modulo `p < 256`: at `x < p`, the last even `y < p` with `y² ≡ x (mod p)`, or
`p` when there is none (`JPoints.refSquareRoot`). -/
def sqrtTable (p : Nat) : ByteArray :=
  (List.range p).foldl (fun t y ↦ if y % 2 = 0 then t.set! (y * y % p) y.toUInt8 else t)
    (ByteArray.mk (Array.replicate p p.toUInt8))

/-- The inverses modulo `p < 256`: at `a < p`, `a ^ (p - 2)` reduced modulo `p`
(`JPoints.refInverse`). -/
def invTable (p : Nat) : ByteArray :=
  ByteArray.mk ((Array.range p).map fun a ↦ (a ^ (p - 2) % p).toUInt8)

/-- Whether `x` is a square modulo `p`, `0` included, by the table `sq` of the square roots
(`JPoints.refIsSquare`). -/
@[inline] def isSq (sq : ByteArray) (p x : Nat) : Bool := (sq.get! (x % p)).toNat != p

/-- The remainder `s₁ X + s₂` of `f` modulo `X² - b X + c` and `p` after `n` further steps of
Horner's rule from `(s₁, s₂)`, each the pair `(s₁ b + s₂, f_m + (p - c) s₁)` reduced modulo `p`
with the index `m` counted down from `n - 1` (the steps of `JPoints.refRemainder`), for the
reduced coefficients `cm`. -/
def remLoop (cm : Array Nat) (p b c : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, s₁, s₂ => (s₁, s₂)
  | n + 1, s₁, s₂ => remLoop cm p b c n ((s₁ * b + s₂) % p) ((cm[n]! + (p - c) * s₁) % p)

/-- Whether the test of `point_on_j` admits the class `(1, b, c)` modulo `p`, for `b, c < p`, the
reduced coefficients `cm` of a curve of degree `deg` and the square roots `sq`
(`JPoints.refPointOnJ`). -/
def pointOnJ (cm : Array Nat) (sq : ByteArray) (deg p b c : Nat) : Bool :=
  let (s₁, s₂) := remLoop cm p b c (deg - 1) cm[deg]! cm[deg - 1]!
  let t := (sq.get! ((s₂ * s₂ + b * s₁ % p * s₂ + c * s₁ % p * s₁) % p)).toNat
  t != p && (isSq sq p (2 * s₂ + b * s₁ + 2 * t) ||
    isSq sq p ((2 * s₂ + b * s₁ + 2 * t) % p + 4 * (p - t)))

/-- Whether the class `(1, b, c)` modulo `p` is admitted, for `b, c < p`: on the diagonal
`c ≡ b² / 4`, or by `JPoints.Fast.pointOnJ` (`JPoints.refIsPointOnJ`). -/
def isPointOnJ (cm : Array Nat) (sq : ByteArray) (deg p b c : Nat) : Bool :=
  c == (1 + p * (3 - (p &&& 2))) / 4 * b * b % p || pointOnJ cm sq deg p b c

/-- The value `f(x)` reduced modulo `p`, by Horner's rule on the reduced coefficients `cm`. -/
def evalMod (cm : Array Nat) (p x : Nat) : Nat :=
  (List.range 7).foldr (fun k s ↦ (cm[k]! + x * s) % p) 0

/-- The table of the `u < p` with `f(u)` a square modulo `p`, `0` included: at `u`, the byte `1`
when `f(u)` is a square and `0` otherwise, for the reduced coefficients `cm` of `f` and the square
roots `sq` modulo `p`. -/
def squareValues (cm : Array Nat) (sq : ByteArray) (p : Nat) : ByteArray :=
  Nat.fold p (fun u _ t ↦ if isSq sq p (evalMod cm p u) then t.set! u 1 else t) (zeroBytes p)

/-- The tables of the curve modulo an odd prime `p < 256`. -/
structure PrimeData where
  /-- The prime. -/
  p : Nat
  /-- At `a < p`, the inverse of `a` modulo `p` (`JPoints.Fast.invTable`). -/
  inv : ByteArray
  /-- At `b * p + c`, for `b, c < p`, whether the class `(1, b, c)` is admitted. -/
  t1 : ByteArray
  /-- At `c < p`, whether the class `(0, 1, c)` is admitted: the points at infinity modulo `p` and
  `f(c)` a square modulo `p`. -/
  t0 : ByteArray
  /-- The number of the admitted classes `(a, b, c)` modulo `p`, `(p - 1)` times those of `t1` and
  `t0` and the `p` classes `(0, 0, c)`, by which the search ranks the primes
  (`JPoints.Fast.PrimeData.rate`). -/
  count : Nat
  /-- Whether `t0` admits no `c`, so that the classes `(0, b, c)` with `b ≠ 0` admit none. -/
  dead0 : Bool

/-- The number of the nonzero bytes of `t`. -/
def countOnes (t : ByteArray) : Nat := t.foldl (fun n x ↦ if x == 0 then n else n + 1) 0

/-- The tables of the curve with the coefficient list `cs` of degree `deg` modulo the odd prime
`p < 256`. -/
def primeData (cs : List Int) (deg p : Nat) : PrimeData :=
  let cm := coeffsMod cs p
  let sq := sqrtTable p
  let t1 := Nat.fold (p * p) (fun i _ t ↦
    if isPointOnJ cm sq deg p (i / p) (i % p) then t.set! i 1 else t) (zeroBytes (p * p))
  let hasInf := isSq sq p cm[6]!
  let t0 := if hasInf then squareValues cm sq p else zeroBytes p
  { p, inv := invTable p, t1, t0, count := (p - 1) * (countOnes t1 + countOnes t0) + p
    dead0 := countOnes t0 == 0 }

/-- Whether the class of the residues `a, b, c < p` is admitted: every class with `a = b = 0`; for
`a = 0 ≠ b`, the class `(0, 1, c / b)`; for `a ≠ 0`, the class `(1, b / a, c / a)`. -/
@[inline] def PrimeData.classAdmits (d : PrimeData) (a b c : Nat) : Bool :=
  let p := d.p
  if a = 0 then b == 0 || d.t0.get! (c * (d.inv.get! b).toNat % p) != 0
  else
    let i := (d.inv.get! a).toNat
    d.t1.get! (b * i % p * p + c * i % p) != 0

/-- Whether the class of `(a, b, c)` modulo `p` is admitted (`JPoints.refAdmits12`). -/
def PrimeData.admits (d : PrimeData) (a b c : Int) : Bool :=
  d.classAdmits (a % (d.p : Int)).toNat (b % (d.p : Int)).toNat (c % (d.p : Int)).toNat

/-! ### The tables of the conic -/

/-- The tables of the sieve of the conic pass modulo an odd prime `p < 256`, for the pairs `(s, t)`
of the triples `(s², 2 s t, t²)`. -/
structure ConicPrime where
  /-- The prime. -/
  p : Nat
  /-- Whether the curve has points at infinity modulo `p`: `f₆` is a square modulo `p`. -/
  hasInf : Bool
  /-- At `i p + j`, for `i, j < p`, whether the pairs with `s ≡ i` and `t ≡ j` modulo `p` pass: for
  `i = 0` the points at infinity modulo `p`, otherwise `f(j / i)` a square modulo `p`. -/
  tab : ByteArray
  /-- The number of the nonzero bytes of `tab`, by which the conic pass ranks the primes. -/
  count : Nat

/-- The table of the classes of the pairs `(s, t)` modulo `p` that the sieve of the conic pass
admits: at `i p + j`, for `i, j < p`, the byte `1` when `i = 0` and `hasInf` is set, or when
`i ≠ 0` and the table `fsq` has a nonzero byte at `j i⁻¹ mod p` for the inverse `i⁻¹` of the table
`inv`; the byte `0` otherwise. -/
def conicTable (p : Nat) (hasInf : Bool) (fsq inv : ByteArray) : ByteArray :=
  Nat.fold (p * p) (fun k _ t ↦
    if (if k / p = 0 then hasInf else fsq.get! (k % p * (inv.get! (k / p)).toNat % p) != 0) then
      t.set! k 1
    else t) (zeroBytes (p * p))

/-- The tables of the sieve of the conic pass of the curve with the coefficient list `cs` modulo
the odd prime `p < 256` (`JPoints.Fast.conicTable`, from `JPoints.Fast.squareValues`). -/
def conicPrime (cs : List Int) (p : Nat) : ConicPrime :=
  let cm := coeffsMod cs p
  let sq := sqrtTable p
  let hasInf := isSq sq p cm[6]!
  let tab := conicTable p hasInf (squareValues cm sq p) (invTable p)
  { p, hasInf, tab, count := countOnes tab }

/-! ### The words of a class -/

/-- The word whose bits `0, p, 2 p, …` below `64` are set, for `0 < p < 64`. -/
def combWord (p : Nat) : UInt64 :=
  Nat.fold (63 / p + 1) (fun i _ w ↦ w ||| (1 : UInt64) <<< (i * p).toUInt64) 0

/-- The word of the bits `(t + k) mod p`, `k < 64`, of the pattern `pat` of `p` bits, for `t < p`:
the pattern rotated by `t` within its `p` bits and repeated by the multiplication with
`JPoints.Fast.combWord p`. -/
@[inline] def patternWord (pat comb : UInt64) (p t : Nat) : UInt64 :=
  let m : UInt64 := ((1 : UInt64) <<< p.toUInt64) - 1
  let r := if t = 0 then pat else ((pat >>> t.toUInt64) ||| (pat <<< (p - t).toUInt64)) &&& m
  r * comb

/-- The word `w` with the bit `k` set for each `k` with `c ≤ k < p` at which the byte
`row + (k s mod p)` of the table `t` is nonzero (`JPoints.Fast.rd8`), the index `col = c s mod p`
stepped by `s < p` from bit to bit, so that no remainder is taken, and the bit set without a
branch. -/
def patternLoop (t : ByteArray) (p s row c col : USize) (w : UInt64) : UInt64 :=
  if c < p then
    patternLoop t p s row (c + 1) (if col + s < p then col + s else col + s - p)
      (w ||| (rd8 t (row + col) != 0).toUInt64 <<< c.toUInt64)
  else w
termination_by p.toNat - c.toNat
decreasing_by exact USize.toNat_sub_toNat_add_one_lt ‹c < p›

/-- The pattern of the class `(a, b)` modulo `p < 64`: the word whose bit `c < p` says whether the
class `(a, b, c)` is admitted (`JPoints.Fast.PrimeData.classAdmits`), by `JPoints.Fast.patternLoop`:
for `a ≠ 0` the bit `c` is the byte `(b i mod p) p + (c i mod p)` of the table `t1`, `i` the inverse
of `a`, and for `a = 0 ≠ b` the byte `c i mod p` of `t0`, `i` the inverse of `b`. -/
def classPattern (d : PrimeData) (a b : Nat) : UInt64 :=
  let p := d.p
  if a = 0 then
    if b = 0 then ((1 : UInt64) <<< p.toUInt64) - 1
    else patternLoop d.t0 p.toUSize ((d.inv.get! b).toNat % p).toUSize 0 0 0 0
  else
    let i := (d.inv.get! a).toNat % p
    patternLoop d.t1 p.toUSize i.toUSize (b * i % p * p).toUSize 0 0 0

/-! ### The long table of the words -/

/-- The bytes `p² · 8 (p + L)` of the class blocks of a word prime `p` for chunks of `L` words
(`JPoints.Fast.classBlocks`). -/
def blocksSize (p L : Nat) : Nat := p * p * (8 * (p + L))

/-- The table `tab` with the words `j, j + 1, …, n - 1` of a class block written from the byte `o`,
for the pattern `pat` of the class modulo `p < 64` and `comb = JPoints.Fast.combWord p`: at the byte
`o + 8 j` the word `JPoints.Fast.patternWord pat comb p t` of the phase `t = 64 j mod p`
(`JPoints.Fast.wr64u`, a word that does not fit skipped), the phase stepped by `s = 64 mod p` from
word to word, so that no remainder is taken (for `t = 64 j mod p` at the first word). -/
def classWords (pat comb : UInt64) (p s : Nat) (o n j : USize) (t : Nat) (tab : ByteArray) :
    ByteArray :=
  if j < n then
    let x := o + 8 * j
    let tab := if h : 8 ≤ tab.usize ∧ x ≤ tab.usize - 8 then
        wr64u tab x (patternWord pat comb p t) (toNat_add_le_of_le_sub h)
      else tab
    classWords pat comb p s o n (j + 1) (if t + s < p then t + s else t + s - p) tab
  else tab
termination_by n.toNat - j.toNat
decreasing_by exact USize.toNat_sub_toNat_add_one_lt ‹j < n›

/-- The table `tab` with the `n` bytes from its byte `o` written as the first `ℓ` bytes of `src`
repeated, the byte `o + i` as the byte `i mod ℓ` of `src`, by copies of `ℓ` bytes
(`ByteArray.copySlice`), the last one cut to the bytes that are left; a table that ends at `o`
grows by them. -/
def copyRepeated (src : ByteArray) (ℓ o n : Nat) (tab : ByteArray) : ByteArray :=
  if 0 < ℓ ∧ ℓ < n then copyRepeated src ℓ (o + ℓ) (n - ℓ) (src.copySlice 0 tab o ℓ)
  else src.copySlice 0 tab o n
termination_by n
decreasing_by lia

/-- The table `tab` with the class blocks of the classes `c = ci, ci + 1, …, n - 1` of the word
prime `p = d.p`, each of `stride` bytes, written at the bytes `base + c · stride`, for
`comb = JPoints.Fast.combWord p`: the first `nw` words of the block of a class written into the
scratch array `sc` (`JPoints.Fast.classWords`), their first `ℓ` bytes, a multiple of the period `p`
of the bytes of the block, repeated to the first `ℓ₂` bytes of the scratch array `sc₂`, and these
repeated to the block (`JPoints.Fast.copyRepeated`), so that most bytes are copied, not computed. -/
def classBlocksLoop (d : PrimeData) (comb : UInt64) (nw : USize) (ℓ ℓ₂ stride base n ci : Nat)
    (sc sc₂ tab : ByteArray) : ByteArray :=
  if ci < n then
    let p := d.p
    let sc := classWords (classPattern d (ci / p) (ci % p)) comb p (64 % p) 0 nw 0 0 sc
    let sc₂ := copyRepeated sc ℓ 0 ℓ₂ sc₂
    classBlocksLoop d comb nw ℓ ℓ₂ stride base n (ci + 1) sc sc₂
      (copyRepeated sc₂ ℓ₂ (base + ci * stride) stride tab)
  else tab
termination_by n - ci

/-- The table `tab` with the class blocks of the word prime `p = d.p < 64` written from the byte
`base`, for the rows cut into chunks of `L` words: at the byte `base + ci · 8 (p + L) + 8 j`, for
the class `ci = a p + b` with `a, b < p` and `j < p + L`, the little-endian word of the pattern of
the class `(a, b)` (`JPoints.Fast.classPattern`) at the phase `64 j mod p`
(`JPoints.Fast.patternWord`), whose bit `k` says whether the class `(a, b, 64 j + k)` is admitted.
The words of a block repeat with the period `p`, so that the `L` words of a chunk are consecutive in
it from every phase `t < p`, and so do its bytes: the block is written by
`JPoints.Fast.classBlocksLoop` from its first `ℓ = p ⌊64 / p⌋` bytes, repeated to a second scratch
array of `ℓ₂ = ℓ ⌊256 / ℓ⌋` bytes and from there to the block, so that every copy into the table
has all its bytes, and a table that ends at `base` grows by the blocks. -/
def classBlocks (d : PrimeData) (L base : Nat) (tab : ByteArray) : ByteArray :=
  let ℓ := d.p * max 1 (64 / d.p)
  let ℓ₂ := ℓ * max 1 (256 / ℓ)
  classBlocksLoop d (combWord d.p) ((ℓ + 7) / 8).toUSize ℓ ℓ₂ (8 * (d.p + L)) base (d.p * d.p) 0
    (zeroBytes 512) ⟨Array.replicate ℓ₂ 0⟩ tab

/-- The long table of the word primes `ds`, each below `64`, for the rows cut into chunks of `L`
words: the class blocks of each prime (`JPoints.Fast.classBlocks`), one prime after the other,
those of the prime `ds[k]` from the byte `∑_{i < k} blocksSize ds[i].p L`, appended to a table that
starts empty, with the capacity of its `∑_i blocksSize ds[i].p L` bytes. -/
def longTable (ds : List PrimeData) (L : Nat) : ByteArray :=
  (ds.foldl (fun (tab, base) d ↦ (classBlocks d L base tab, base + blocksSize d.p L))
    (ByteArray.emptyWithCapacity (ds.foldl (fun n d ↦ n + blocksSize d.p L) 0), 0)).1

/-- A word prime of the search: the position of its class blocks in the long table
(`JPoints.Fast.longTable`) and the data that the loops over the rows read. -/
structure WordPrime where
  /-- The prime. -/
  p : USize
  /-- The phase `i₀ mod p` of the first word `i₀` of a row, so that the word `w` of a row is the
  word `f + w` of its class block. -/
  f : USize
  /-- The residue `(-H) mod p`, which turns `b + H` into `b` modulo `p`. -/
  hp : USize
  /-- The byte of the long table at which the class blocks of the prime start. -/
  base : USize
  /-- The bytes `8 (p + L)` of a class block. -/
  stride : USize
deriving Inhabited

/-- The word prime `d.p` whose class blocks start at the byte `base` of the long table, for the
rows cut into chunks of `L` words whose first word has the index `i₀`, and the height bound `H`. -/
def wordPrime (d : PrimeData) (L base : Nat) (i₀ : Int) (H : Nat) : WordPrime :=
  { p := d.p.toUSize, f := (i₀ % (d.p : Int)).toNat.toUSize
    hp := ((d.p - H % d.p) % d.p).toUSize, base := base.toUSize
    stride := (8 * (d.p + L)).toUSize }

/-- The word primes `ds` of the long table `JPoints.Fast.longTable ds L` (`JPoints.Fast.wordPrime`),
in their order, the base of `ds[k]` the sum `∑_{i < k} blocksSize ds[i].p L`. -/
def wordPrimes (ds : List PrimeData) (L : Nat) (i₀ : Int) (H : Nat) : Array WordPrime :=
  (ds.foldl (fun (wps, base) d ↦ (wps.push (wordPrime d L base i₀ H), base + blocksSize d.p L))
    (#[], 0)).1

/-! ### Examples -/

-- The tables admit the classes of the points: modulo `3` the class of `(1, -2, 1)`, a triple of
-- `y² = 7 x⁶ + 8 x⁵ + 2 x⁴ - 8 x³ + 3 x² + 4 x + 1` over which a point lies.
#guard (primeData [1, 4, 3, -8, 2, 8, 7] 6 3).admits 1 (-2) 1
#guard (oddPrimes.take 6).all fun p ↦ (primeData [1, 4, 3, -8, 2, 8, 7] 6 p).admits 7 6 3

-- The tables of the conic admit the pairs of the double points with a point over them: `(1, -2)`
-- and `(1, -1)`, of the triples `(1, -4, 4)` and `(1, -2, 1)` of
-- `y² = -2 x⁶ - 4 x⁵ + x⁴ + 5 x³ + 6 x² + 4 x + 9`, at every prime of the conic pass.
#guard ((oddPrimes.filter (· ≤ 61)).map (conicPrime [9, 4, 6, 5, 1, -4, -2])).all fun d ↦
  [(-2 : Int), -1].all fun t ↦ d.tab.get! (1 % d.p * d.p + (t % (d.p : Int)).toNat) != 0

-- The row `i = 0` of the tables of the conic is the test of the points at infinity: `f₆ = -2` is
-- a square modulo `3` and not modulo `5`.
#guard [(3, true), (5, false)].all fun (p, b) ↦
  let d := conicPrime [9, 4, 6, 5, 1, -4, -2] p
  d.hasInf == b && (List.range p).all fun j ↦ (d.tab.get! j != 0) == b

-- The long table of the primes `13` and `5` for chunks of `16` words: the class blocks of `5`
-- after those of `13`, the bit `k` of the word `j` of the class `(a, b)` the bit
-- `(64 j + k) mod p` of its pattern, for every class of `5` and some of `13`.
#guard
  let ds := [primeData [1, 4, 3, -8, 2, 8, 7] 6 13, primeData [1, 4, 3, -8, 2, 8, 7] 6 5]
  let tab := longTable ds 16
  let wps := wordPrimes ds 16 (-1) 30
  tab.size == 13 * 13 * 8 * 29 + 5 * 5 * 8 * 21 && wps.size == 2 &&
    ([([0, 1, 14, 79, 168], 0), (List.range 25, 13 * 13 * 8 * 29)].zip (ds.zip wps.toList)).all
      fun ((cis, base), d, q) ↦
        q.base.toNat == base && q.p.toNat == d.p && q.stride.toNat == 8 * (d.p + 16) &&
          cis.all fun ci ↦ (List.range (d.p + 16)).all fun j ↦ (List.range 64).all fun kk ↦
            let o := q.base.toNat + ci * q.stride.toNat + 8 * j
            let w := (List.range 8).foldl (fun w i ↦
              w ||| (tab.get! (o + i)).toUInt64 <<< (8 * i).toUInt64) (0 : UInt64)
            ((w >>> kk.toUInt64) &&& 1 == 1) ==
              d.classAdmits (ci / d.p) (ci % d.p) ((64 * j + kk) % d.p)

end JPoints.Fast

end
