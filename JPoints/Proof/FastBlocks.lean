/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Search

import JPoints.Proof.Bits
import JPoints.Proof.Containers
import JPoints.Proof.FastWords
import Mathlib.Tactic.IntervalCases

/-!
# The blocks of the rows of the fast search

The points of the set bits of a word and of a block (`JPoints.Fast.toList_bitsLoop`,
`JPoints.Fast.toList_blockBits`), the sieve of the blocks of a run (`JPoints.Fast.toList_blockLoop`
for the offsets of a chunk that meet `JPoints.Fast.BlockSieve` and the edges of
`JPoints.Fast.RowEdges`), the blocks of a run with the masks of its first block
(`JPoints.Fast.toList_runBlocks`), the runs of a chunk between the ranges of the region
(`JPoints.Fast.toList_runLast` for the range of one interval, `JPoints.Fast.toList_runRanges` for
those of the intervals from the `i`-th on, `JPoints.Fast.toList_sieveChunk` for all of them) and
the chunks of a row (`JPoints.Fast.toList_chunkLoop`), the blocks that it skips in the ranges of
the region (`JPoints.Fast.inRanges_eq_true_of_le_of_lt_coverEnd`).

## Main definitions

* `JPoints.Fast.survivorPoints`: the points that `JPoints.Fast.survivor` pushes for a bit position
  of a row.
* `JPoints.Fast.BlockSieve`: the reads of the word primes in the long table for the blocks of a
  chunk, and the bits `P k` that the first `k` of them keep.
* `JPoints.Fast.RowEdges`: the edge masks of the rows, which keep the bits `E` of their positions.
* `JPoints.Fast.inRange`, `JPoints.Fast.inRanges`: whether a block lies in the range of an
  interval, or in one of the ranges, of the region that a row wrote after its class offsets.

## Main statements

* `JPoints.Fast.toList_blockLoop`, `JPoints.Fast.toList_sieveChunk`,
  `JPoints.Fast.toList_chunkLoop`: the points of the blocks, the runs and the chunks of a row.

## Implementation notes

The bit position `n` of a row is the bit `n mod 64` of its word `n / 64`, and the block `j` holds
the positions `512 j` to `512 j + 511`. The statements give the points of a part of a row as the
positions of a `List.range'` that the fill word, the edge masks `E` and the word primes `P` keep,
mapped to `JPoints.Fast.survivorPoints`, and the eight words of a block, which are parameters of
`JPoints.Fast.blockLoop`, as the list `[x₀, …, x₇]` read by `getElem!`, so that one hypothesis
`∀ i < 8, ∀ kk < 64, …` covers all of them. The ranges of the region that a row writes after the
`K` class offsets lie at the indices `K + 2 i` and `K + 2 i + 1`. A run cut by the range of an
interval, clamped to the run (`JPoints.Fast.rangeLo`, `JPoints.Fast.rangeHi`), falls into the part
below the range, the range and the part above it, and a block of the run lies in the range exactly
when it lies in the middle part. The chunk loop skips only blocks from `j` up to
`JPoints.Fast.coverEnd`, which lie in the ranges, so that the filter keeps none of their positions.
-/

@[expose] public section

namespace JPoints.Fast

/-! ### The bits of a row -/

/-- The points that `JPoints.Fast.survivor` pushes for the bit position `n` of the row `(a, b)`:
those over the triple `(a, b, n - cOff)`, `cOff` the offset of the bit positions, if it passes the
tests of the bit primes in words, is off the conic `b² = 4ac` and is coprime. -/
def survivorPoints (ctx : Ctx) (a b : ℤ) (n : ℕ) : List Point :=
  if bitPassWords ctx.bps ctx.bres a.toNat.toUInt64 (b + ctx.H).toNat.toUInt64 n.toUInt64 0 &&
      b * b != 4 * a * ((n : ℤ) - ctx.cOff) &&
      natGcd (natGcd a.natAbs b.natAbs) ((n : ℤ) - ctx.cOff).natAbs == 1 then
    exactPoints ctx.cs ctx.H ctx.all ctx.W a b ((n : ℤ) - ctx.cOff)
  else []

private theorem toList_survivor (ctx : Ctx) (a b : ℤ) (n : USize) (out : Array Point) :
    (survivor ctx a b n out).toList = out.toList ++ survivorPoints ctx a b n.toNat := by
  rw [survivor, survivorPoints, USize.toUInt64_eq_toNat_toUInt64]
  split_ifs <;> simp [pushPoints]

/-- `JPoints.Fast.bitsLoop` pushes the points of the set bits of a word in increasing order. -/
theorem toList_bitsLoop (ctx : Ctx) (a b : ℤ) {base : USize} (hbase : base.toNat + 64 < 2 ^ 32)
    (fuel : ℕ) (x : UInt64) (out : Array Point)
    (hx : ((List.range 64).filter (x.toBitVec.getLsbD ·)).length ≤ fuel) :
    (bitsLoop ctx a b base x out fuel).toList = out.toList ++
      ((List.range 64).filter (x.toBitVec.getLsbD ·)).flatMap
        (fun t ↦ survivorPoints ctx a b (base.toNat + t)) := by
  induction fuel generalizing x out with
  | zero => simp [bitsLoop, List.length_eq_zero_iff.1 (Nat.le_zero.1 hx)]
  | succ fuel ih =>
    rw [bitsLoop]
    split_ifs with h0
    · simp [beq_iff_eq.1 h0]
    · obtain ⟨t, rest, h⟩ := List.exists_cons_of_ne_nil fun h ↦ h0 (by
        simpa using UInt64.eq_zero_of_filter_getLsbD_eq_nil h)
      obtain ⟨hc, hr⟩ := filter_getLsbD_and_sub_one h
      have ht : t < 64 := List.mem_range.1 (List.mem_filter.1 (h ▸ List.mem_cons_self)).1
      rw [ih _ _ (by rw [hr]; rw [h] at hx; simpa using hx), toList_survivor, hr, h,
        USize.toNat_add_of_lt (by rw [UInt64.toNat_toUSize_of_lt (by lia), hc]; lia),
        UInt64.toNat_toUSize_of_lt (by lia), hc]
      simp

private theorem filter_getLsbD_getElem!_div (xs : List UInt64) (j : ℕ) :
    (List.range 64).filter (fun t ↦ (xs[(64 * j + t) / 64]!).toBitVec.getLsbD ((64 * j + t) % 64)) =
      (List.range 64).filter (fun t ↦ (xs[j]!).toBitVec.getLsbD t) :=
  List.filter_congr fun t ht ↦ by
    rw [List.mem_range] at ht
    rw [show (64 * j + t) / 64 = j by lia, show (64 * j + t) % 64 = t by lia]

/-- `JPoints.Fast.blockBits` pushes the points of the set bits of its eight words in increasing
order. -/
theorem toList_blockBits (ctx : Ctx) (a b : ℤ) {base : USize} (hbase : base.toNat + 512 < 2 ^ 32)
    (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64) (out : Array Point) :
    (blockBits ctx a b base x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out).toList = out.toList ++
      ((List.range 512).filter fun t ↦
        ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇][t / 64]!).toBitVec.getLsbD (t % 64)).flatMap
          fun t ↦ survivorPoints ctx a b (base.toNat + t) := by
  have hl (x : UInt64) : ((List.range 64).filter (x.toBitVec.getLsbD ·)).length ≤ 64 :=
    (List.length_filter_le _ _).trans List.length_range.le
  have ho (n : ℕ) (hn : n ≤ 448) : (base + OfNat.ofNat n).toNat = base.toNat + n :=
    USize.toNat_add_ofNat_of_lt (by lia)
  simp only [blockBits]
  rw [toList_bitsLoop ctx a b (by rw [ho 448 (by lia)]; lia) _ _ _ (hl _),
    toList_bitsLoop ctx a b (by rw [ho 384 (by lia)]; lia) _ _ _ (hl _),
    toList_bitsLoop ctx a b (by rw [ho 320 (by lia)]; lia) _ _ _ (hl _),
    toList_bitsLoop ctx a b (by rw [ho 256 (by lia)]; lia) _ _ _ (hl _),
    toList_bitsLoop ctx a b (by rw [ho 192 (by lia)]; lia) _ _ _ (hl _),
    toList_bitsLoop ctx a b (by rw [ho 128 (by lia)]; lia) _ _ _ (hl _),
    toList_bitsLoop ctx a b (by rw [ho 64 (by lia)]; lia) _ _ _ (hl _),
    toList_bitsLoop ctx a b (by lia) _ _ _ (hl _), ho 448 (by lia), ho 384 (by lia),
    ho 320 (by lia), ho 256 (by lia), ho 192 (by lia), ho 128 (by lia), ho 64 (by lia),
    show 512 = 64 * 8 from rfl, List.flatMap_filter_range_mul]
  simp only [filter_getLsbD_getElem!_div, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, Nat.add_assoc]
  simp

/-- The points of a block of eight words, pushed when one of the words is nonzero. -/
private theorem toList_ite_blockBits (ctx : Ctx) (a b : ℤ) {w : USize}
    (hw : 64 * w.toNat + 512 < 2 ^ 32) {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64} (out : Array Point)
    {B : ℕ → Bool}
    (hx : ∀ j < 8, ∀ kk < 64, ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇][j]!).toBitVec.getLsbD kk =
      B (64 * (w.toNat + j) + kk)) :
    (if (x₀ ||| x₁ ||| x₂ ||| x₃ ||| x₄ ||| x₅ ||| x₆ ||| x₇ == 0) = true then out
      else blockBits ctx a b (64 * w) x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out).toList =
      out.toList ++
        ((List.range' (64 * w.toNat) 512).filter B).flatMap (survivorPoints ctx a b) := by
  have hB (t : ℕ) (ht : t < 512) : B (64 * w.toNat + t) =
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇][t / 64]!).toBitVec.getLsbD (t % 64) := by
    rw [hx _ (by lia) _ (by lia)]
    congr 1
    lia
  rw [List.range'_eq_map_range, List.filter_map, List.flatMap_map]
  split_ifs with h
  · have h0 (kk : ℕ) := congr($(beq_iff_eq.1 h).toBitVec.getLsbD kk)
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero,
      BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h0
    rw [List.filter_eq_nil_iff.2 fun t ht ↦ ?_, List.flatMap_nil, List.append_nil]
    have ht' := List.mem_range.1 ht
    simp only [Function.comp, hB t ht']
    have : t / 64 < 8 := by lia
    interval_cases (t / 64) <;> simp [h0]
  · rw [toList_blockBits ctx a b (by rw [USize.toNat_ofNat_mul_of_lt (by lia)]; lia),
      USize.toNat_ofNat_mul_of_lt (by lia)]
    simp only [Function.comp_def]
    rw [List.filter_congr fun t ht ↦ hB t (List.mem_range.1 ht)]

private theorem getElem!_and_eight {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : UInt64}
    {j : ℕ} (hj : j < 8) :
    [x₀ &&& y₀, x₁ &&& y₁, x₂ &&& y₂, x₃ &&& y₃, x₄ &&& y₄, x₅ &&& y₅, x₆ &&& y₆, x₇ &&& y₇][j]! =
      [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇][j]! &&& [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇][j]! := by
  interval_cases j <;> rfl

private theorem getElem!_replicate_eight {x : UInt64} {j : ℕ} (hj : j < 8) :
    [x, x, x, x, x, x, x, x][j]! = x := by
  interval_cases j <;> rfl

private theorem getLsbD_getElem!_and_eight {fill y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : UInt64} {i : ℕ}
    (hi : i < 8) (kk : ℕ) :
    ([fill &&& y₀, fill &&& y₁, fill &&& y₂, fill &&& y₃, fill &&& y₄, fill &&& y₅, fill &&& y₆,
      fill &&& y₇][i]!).toBitVec.getLsbD kk =
      (fill.toBitVec.getLsbD kk && ([y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇][i]!).toBitVec.getLsbD kk) := by
  rw [getElem!_and_eight hi, getElem!_replicate_eight hi, UInt64.toBitVec_and, BitVec.getLsbD_and]

/-- The bits of the eight words that `JPoints.Fast.blockLoop` reads from a table at an offset that
passes its test. -/
private theorem getLsbD_getElem!_rd64 {tab : ByteArray} {o : USize}
    (h : 64 ≤ tab.usize ∧ o < tab.usize - 64) {j kk : ℕ} (hj : j < 8) (hkk : kk < 64) :
    ([rd64 tab o (toNat_add_le_of_lt h), rd64 tab (o + 8) (toNat_add_add_le (by decide) h),
      rd64 tab (o + 16) (toNat_add_add_le (by decide) h),
      rd64 tab (o + 24) (toNat_add_add_le (by decide) h),
      rd64 tab (o + 32) (toNat_add_add_le (by decide) h),
      rd64 tab (o + 40) (toNat_add_add_le (by decide) h),
      rd64 tab (o + 48) (toNat_add_add_le (by decide) h),
      rd64 tab (o + 56) (toNat_add_add_le (by decide) h)][j]!).toBitVec.getLsbD kk =
      (tab[o.toNat + 8 * j + kk / 8]!).toBitVec.getLsbD (kk % 8) := by
  interval_cases j <;> simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] <;>
    rw [getLsbD_rd64 _ _ _ hkk]
  all_goals first | rfl | rw [toNat_add_of_lt_sub (by decide) h]

/-! ### The blocks of a row -/

/-- The hypotheses of `JPoints.Fast.toList_blockLoop` on the words of the word primes: the offsets
`X` of the chunk of a row that starts at the block `cj` and ends before the block `je`, and the bits
`P k` that the first `k` word primes keep. -/
structure BlockSieve (ctx : Ctx) (X : Array UInt32) (cj je : ℕ) (P : ℕ → ℕ → Bool) : Prop where
  /-- There are fewer than `2 ^ 32` word primes. -/
  size_wps_lt : ctx.wps.size < 2 ^ 32
  /-- The long table has fewer than `2 ^ 32` bytes. -/
  size_tab_lt : ctx.tab.size < 2 ^ 32
  /-- The eight words that the word prime `k` reads for the block `j` lie in the long table, with a
  byte to spare, as the test of `JPoints.Fast.blockLoop` asks. -/
  test (k : ℕ) (hk : k < ctx.wps.size) (j : ℕ) (hcj : cj ≤ j) (hje : j < je) :
    (X[k]!).toNat + 64 * (j - cj) + 64 < ctx.tab.size
  /-- The bits read from the long table at the word prime `k` are those that it adds to `P k`. -/
  step (k : ℕ) (hk : k < ctx.wps.size) (j : ℕ) (hcj : cj ≤ j) (hje : j < je) :
    ∀ i < 8, ∀ kk < 64, P (k + 1) (64 * (8 * j + i) + kk) = (P k (64 * (8 * j + i) + kk) &&
      (ctx.tab[(X[k]!).toNat + 64 * (j - cj) + 8 * i + kk / 8]!).toBitVec.getLsbD (kk % 8))
  /-- Before the first word prime every bit is kept. -/
  zero (n : ℕ) : P 0 n = true

/-- The edge masks of the rows of `ctx`, of `NB` blocks each: the bits `E` of the bit positions
of the row. -/
structure RowEdges (ctx : Ctx) (NB : ℕ) (E : ℕ → Bool) : Prop where
  /-- The number of the blocks of a row. -/
  nb_eq : ctx.nb.toNat = NB
  /-- The index of the first word of the last block. -/
  wl_eq : ctx.wl.toNat = 8 * (NB - 1)
  /-- There are fewer than `2 ^ 32` bit positions. -/
  blocks_lt : 512 * NB < 2 ^ 32
  /-- The masks of the first block. -/
  first : ∀ i < 8, ∀ kk < 64,
    ([ctx.m₀, ctx.m₁, ctx.m₂, ctx.m₃, ctx.m₄, ctx.m₅, ctx.m₆, ctx.m₇][i]!).toBitVec.getLsbD kk =
      E (64 * i + kk)
  /-- The masks of the last block. -/
  last : ∀ i < 8, ∀ kk < 64,
    ([ctx.l₀, ctx.l₁, ctx.l₂, ctx.l₃, ctx.l₄, ctx.l₅, ctx.l₆, ctx.l₇][i]!).toBitVec.getLsbD kk =
      E (64 * (8 * (NB - 1) + i) + kk)
  /-- The blocks between the first and the last lie within the edges. -/
  mid : ∀ n ≥ 512, n < 512 * (NB - 1) → E n = true

private theorem toNat_uget_add {X : Array UInt32} {k : USize} (hk : k.toNat < X.size) {wo : USize}
    (h : (X[k.toNat]!).toNat + wo.toNat < 2 ^ 32) :
    ((X.uget k hk).toUSize + wo).toNat = (X[k.toNat]!).toNat + wo.toNat := by
  rw [Array.uget_eq_getElem!,
    USize.toNat_add_of_lt (by rwa [UInt32.toNat_toUSize]), UInt32.toNat_toUSize]

/-- The points of a block followed by those of the blocks after it. -/
private theorem flatMap_filter_range'_succ {α : Type} (B : ℕ → Bool) (g : ℕ → List α) (w m : ℕ) :
    ((List.range' (64 * w) 512).filter B).flatMap g ++
        ((List.range' (64 * (w + 8)) (512 * m)).filter B).flatMap g =
      ((List.range' (64 * w) (512 * (m + 1))).filter B).flatMap g := by
  rw [← List.flatMap_append, ← List.filter_append, show 64 * (w + 8) = 64 * w + 512 by lia,
    List.range'_append_1, show 512 + 512 * m = 512 * (m + 1) by lia]

/-- The points of the block of the words `x₀, …, x₇` from the word `w`, which hold the bits that
the fill word and the predicates `E` and `Q` keep, followed by those of the `m` blocks after it,
are those of the `m + 1` blocks from the word `w`. -/
private theorem toList_ite_blockBits_append (ctx : Ctx) (a b : ℤ) (fill : UInt64) {E Q : ℕ → Bool}
    {w : USize} (hw : 64 * w.toNat + 512 < 2 ^ 32) {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64}
    (out : Array Point) (m : ℕ)
    (hx : ∀ i < 8, ∀ kk < 64, ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇][i]!).toBitVec.getLsbD kk =
      (fill.toBitVec.getLsbD kk && E (64 * (w.toNat + i) + kk) && Q (64 * (w.toNat + i) + kk))) :
    (if (x₀ ||| x₁ ||| x₂ ||| x₃ ||| x₄ ||| x₅ ||| x₆ ||| x₇ == 0) = true then out
      else blockBits ctx a b (64 * w) x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out).toList ++
        ((List.range' (64 * (w.toNat + 8)) (512 * m)).filter fun n ↦
          fill.toBitVec.getLsbD (n % 64) && E n && Q n).flatMap (survivorPoints ctx a b) =
      out.toList ++ ((List.range' (64 * w.toNat) (512 * (m + 1))).filter fun n ↦
        fill.toBitVec.getLsbD (n % 64) && E n && Q n).flatMap (survivorPoints ctx a b) := by
  rw [toList_ite_blockBits ctx a b hw out fun i hi kk hkk ↦ ?_, List.append_assoc,
    flatMap_filter_range'_succ]
  rw [hx i hi kk hkk, show (64 * (w.toNat + i) + kk) % 64 = kk by lia]

/-- The sieve of the blocks of a row from the block `j` (the word `w = 8 j`), with `nb` blocks left
and the word primes from the index `k`, lists the points of the positions whose bits the fill word,
the edge masks and all word primes keep, when the words `x₀, …, x₇` hold the bits of the fill
word, the edge masks and the first `k` word primes, the blocks lie in the chunk of the offsets `X`
and the byte `wo` is that of the block in the chunk. -/
-- lint: allow long-proof: one case per branch of `JPoints.Fast.blockLoop`, by its induction
theorem toList_blockLoop {ctx : Ctx} {X : Array UInt32} (hX : ctx.wps.usize ≤ X.usize) (a b : ℤ)
    (fill : UInt64) {cj je NB : ℕ} {E : ℕ → Bool} {P : ℕ → ℕ → Bool}
    (hS : BlockSieve ctx X cj je P) (hE : RowEdges ctx NB E) (hje : je ≤ NB)
    (w wo nb k : USize) (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64) (out : Array Point) {j : ℕ}
    (hk : k.toNat ≤ ctx.wps.size) (hw : w.toNat = 8 * j) (hcj : cj ≤ j)
    (hwo : wo.toNat = 64 * (j - cj)) (hend : j + nb.toNat ≤ je) (hnb : 0 < nb.toNat)
    (hx : ∀ i < 8, ∀ kk < 64, ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇][i]!).toBitVec.getLsbD kk =
      (fill.toBitVec.getLsbD kk && E (64 * (w.toNat + i) + kk) &&
        P k.toNat (64 * (w.toNat + i) + kk))) :
    (blockLoop ctx ctx.tab ctx.wps.usize X hX a b fill w wo nb k x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇
      out).toList = out.toList ++
      ((List.range' (64 * w.toNat) (512 * nb.toNat)).filter fun n ↦
        fill.toBitVec.getLsbD (n % 64) && E n && P ctx.wps.size n).flatMap
          (survivorPoints ctx a b) := by
  obtain ⟨hK, htab, htest, hstep, hP0⟩ := hS
  obtain ⟨hNB, hwl, hblk, -, hlast, hmid⟩ := hE
  induction w, wo, nb, k, x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, out using blockLoop.induct (ctx := ctx)
    (tab := ctx.tab) (K := ctx.wps.usize) (co := X) (hco := hX) (a := a) (b := b) (fill := fill)
    generalizing j with
  | case1 w wo nb k x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out h o htest' ih =>
    rw [blockLoop, dite_eq_left h]
    dsimp only
    rw [dite_eq_left htest']
    have hkK := Array.toNat_lt_size_of_lt_usize h
    have ho : o.toNat = (X[k.toNat]!).toNat + 64 * (j - cj) := by
      rw [← hwo]
      exact toNat_uget_add _ (by have := htest k.toNat hkK j hcj (by lia); lia)
    refine ih (by rw [USize.toNat_add_one_of_lt h]; lia) hw hcj hwo hend hnb fun i hi kk hkk ↦ ?_
    rw [getElem!_and_eight hi, UInt64.toBitVec_and, BitVec.getLsbD_and, hx i hi kk hkk,
      getLsbD_getElem!_rd64 htest' hi hkk, USize.toNat_add_one_of_lt h, hw,
      hstep k.toNat hkK j hcj (by lia) i hi kk hkk, ho, Bool.and_assoc]
  | case2 w wo nb k x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out h o htest' ih =>
    have hkK := Array.toNat_lt_size_of_lt_usize h
    have h1 := htest k.toNat hkK j hcj (by lia)
    exact absurd (test_blockLoop htab (by rw [toNat_uget_add _ (by lia), hwo]; lia)) htest'
  | case3 w wo nb k x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out h hb =>
    rw [blockLoop, dite_eq_right h]
    dsimp only
    have hnb1 : nb.toNat = 1 := by rw [USize.le_iff_toNat_le, USize.toNat_one] at hb; lia
    rw [dite_eq_left hb, hnb1]
    simpa using toList_ite_blockBits_append ctx a b fill (by lia) out 0
      (Array.toNat_eq_size_of_not_lt_usize hK hk h ▸ hx)
  | case4 w wo nb k x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out h out₁ hb h2 ih =>
    rw [blockLoop, dite_eq_right h]
    dsimp only
    rw [dite_eq_right hb, ite_eq_left h2]
    have hw8 := USize.toNat_add_ofNat_of_lt (w := w) (n := 8) (by lia)
    have hwl8 : w.toNat + 8 = 8 * (NB - 1) := by rw [← hw8, ← hwl, beq_iff_eq.1 h2]
    have hnb' := USize.toNat_sub_one_of_not_le hb
    have hnb2 := USize.one_lt_toNat_of_not_le hb
    refine (ih (j := j + 1) (by simp) (by rw [hw8, hw]; lia) (by lia)
      (by rw [USize.toNat_add_ofNat_of_lt (by lia), hwo]; lia) (by rw [hnb']; lia)
      (by rw [hnb']; lia) fun i hi kk hkk ↦ ?_).trans ?_
    · rw [getLsbD_getElem!_and_eight hi, hlast i hi kk hkk, USize.toNat_zero, hP0, Bool.and_true,
        hw8, hwl8]
    · simp only [out₁, dite_eq_ite]
      rw [hw8, hnb', toList_ite_blockBits_append ctx a b fill (by lia) out _
        (Array.toNat_eq_size_of_not_lt_usize hK hk h ▸ hx), Nat.sub_add_cancel (by lia)]
  | case5 w wo nb k x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ out h out₁ hb h2 ih =>
    rw [blockLoop, dite_eq_right h]
    dsimp only
    rw [dite_eq_right hb, ite_eq_right h2]
    have hw8 := USize.toNat_add_ofNat_of_lt (w := w) (n := 8) (by lia)
    have hwl8 : w.toNat + 8 ≠ 8 * (NB - 1) := fun h' ↦
      h2 (beq_iff_eq.2 (USize.toNat_inj.1 (by rw [hw8, hwl, h'])))
    have hnb' := USize.toNat_sub_one_of_not_le hb
    have hnb2 := USize.one_lt_toNat_of_not_le hb
    refine (ih (j := j + 1) (by simp) (by rw [hw8, hw]; lia) (by lia)
      (by rw [USize.toNat_add_ofNat_of_lt (by lia), hwo]; lia) (by rw [hnb']; lia)
      (by rw [hnb']; lia) fun i hi kk hkk ↦ ?_).trans ?_
    · rw [getElem!_replicate_eight hi, USize.toNat_zero, hP0, Bool.and_true, hw8,
        hmid _ (by lia) (by lia), Bool.and_true]
    · simp only [out₁, dite_eq_ite]
      rw [hw8, hnb', toList_ite_blockBits_append ctx a b fill (by lia) out _
        (Array.toNat_eq_size_of_not_lt_usize hK hk h ▸ hx), Nat.sub_add_cancel (by lia)]

/-- The sieve of the `m` blocks from the block `j` of a chunk from the first word prime on, when
the words `x₀, …, x₇` hold the bits of the fill word and the edge masks of the block `j`. -/
private theorem toList_blockLoop_zero {ctx : Ctx} {X : Array UInt32} (hX : ctx.wps.usize ≤ X.usize)
    (a b : ℤ) (fill : UInt64) {cj je NB : ℕ} {E : ℕ → Bool} {P : ℕ → ℕ → Bool}
    (hS : BlockSieve ctx X cj je P) (hE : RowEdges ctx NB E) (hje : je ≤ NB) {w wo m : USize}
    {j : ℕ} (hw : w.toNat = 8 * j) (hcj : cj ≤ j) (hwo : wo.toNat = 64 * (j - cj))
    (hend : j + m.toNat ≤ je) (hm : 0 < m.toNat) {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64}
    (out : Array Point)
    (hx : ∀ i < 8, ∀ kk < 64, ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇][i]!).toBitVec.getLsbD kk =
      (fill.toBitVec.getLsbD kk && E (64 * (8 * j + i) + kk))) :
    (blockLoop ctx ctx.tab ctx.wps.usize X hX a b fill w wo m 0 x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇
      out).toList = out.toList ++
      ((List.range' (512 * j) (512 * m.toNat)).filter fun n ↦
        fill.toBitVec.getLsbD (n % 64) && E n && P ctx.wps.size n).flatMap
          (survivorPoints ctx a b) := by
  rw [toList_blockLoop hX a b fill hS hE hje w wo m 0 _ _ _ _ _ _ _ _ out (by simp) hw hcj hwo
    hend hm fun i hi kk hkk ↦ by rw [hx i hi kk hkk, hw, USize.toNat_zero, hS.zero, Bool.and_true],
    hw, ← Nat.mul_assoc]

private theorem add_one_beq_nb {ctx : Ctx} {NB : ℕ} {E : ℕ → Bool} (hE : RowEdges ctx NB E)
    {j : USize} (hj : j.toNat < NB) : (j + 1 == ctx.nb) = decide (j.toNat + 1 = NB) := by
  have := hE.blocks_lt
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← hE.nb_eq, ← USize.toNat_inj,
    USize.toNat_add_ofNat_of_lt (by lia)]

private theorem toNat_sixtyFour_mul_sub {cj j : USize} (h : cj.toNat ≤ j.toNat)
    (hj : 64 * j.toNat < 2 ^ 32) : (64 * (j - cj)).toNat = 64 * (j.toNat - cj.toNat) := by
  have hsub := USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 h)
  rw [USize.toNat_ofNat_mul_of_lt (by rw [hsub]; lia), hsub]

/-- The sieve of the `m` blocks from the block `j` of a chunk, with the masks of the block `j`. -/
theorem toList_runBlocks {ctx : Ctx} {X : Array UInt32} (hX : ctx.wps.usize ≤ X.usize) (a b : ℤ)
    (fill : UInt64) {cj' je NB : ℕ} {E : ℕ → Bool} {P : ℕ → ℕ → Bool}
    (hS : BlockSieve ctx X cj' je P) (hE : RowEdges ctx NB E) (hje : je ≤ NB) {cj j m : USize}
    (hcj : cj.toNat = cj') (hj : cj' ≤ j.toNat) (hm : 0 < m.toNat) (hend : j.toNat + m.toNat ≤ je)
    (out : Array Point) :
    (runBlocks ctx X hX a b fill cj j m out).toList = out.toList ++
      ((List.range' (512 * j.toNat) (512 * m.toNat)).filter fun n ↦
        fill.toBitVec.getLsbD (n % 64) && E n && P ctx.wps.size n).flatMap
          (survivorPoints ctx a b) := by
  have hblk := hE.blocks_lt
  have h8 : (8 * j).toNat = 8 * j.toNat := USize.toNat_ofNat_mul_of_lt (by lia)
  have h64 := toNat_sixtyFour_mul_sub (cj := cj) (j := j) (by lia) (by lia)
  rw [hcj] at h64
  rw [runBlocks, add_one_beq_nb hE (by lia)]
  split_ifs with h0 h1
  · have hj0 : j.toNat = 0 := by rw [beq_iff_eq.1 h0]; rfl
    rw [hj0]
    exact toList_blockLoop_zero hX a b fill hS hE hje (j := 0) (by simp) (by lia) (by simp)
      (by lia) hm out fun i hi kk hkk ↦ by
        rw [getLsbD_getElem!_and_eight hi, hE.first i hi kk hkk, Nat.mul_zero, Nat.zero_add]
  · exact toList_blockLoop_zero hX a b fill hS hE hje h8 hj h64 hend hm out fun i hi kk hkk ↦ by
      rw [getLsbD_getElem!_and_eight hi, hE.last i hi kk hkk, show NB - 1 = j.toNat by lia]
  · have hj0 : j.toNat ≠ 0 := fun h ↦ h0 (beq_iff_eq.2 (USize.toNat_inj.1 h))
    exact toList_blockLoop_zero hX a b fill hS hE hje h8 hj h64 hend hm out fun i hi kk hkk ↦ by
      rw [getElem!_replicate_eight hi, hE.mid _ (by lia) (by lia), Bool.and_true]

/-! ### The runs of a chunk -/

/-- Whether the block `j` lies in the range of the interval `i` of the region that a row wrote
into `co` (`JPoints.Fast.regionRanges`), at the indices `K + 2 i` and `K + 2 i + 1` for the `K`
word primes. -/
def inRange (ctx : Ctx) (co : Array UInt32) (i j : ℕ) : Bool :=
  (co[ctx.wps.size + 2 * i]!).toNat ≤ j && j < (co[ctx.wps.size + 2 * i + 1]!).toNat

/-- Whether the block `j` lies in one of the ranges of the blocks in the cuts of the region that
the row wrote into `co` (`JPoints.Fast.regionRanges`), the range of the interval `i` at the
indices `K + 2 i` and `K + 2 i + 1` for the `K` word primes (`JPoints.Fast.inRange`). -/
def inRanges (ctx : Ctx) (co : Array UInt32) (j : ℕ) : Bool :=
  (List.range ctx.region.size).any (inRange ctx co · j)

theorem inRanges_eq_true_iff (ctx : Ctx) (co : Array UInt32) (j : ℕ) :
    inRanges ctx co j = true ↔ ∃ i < ctx.region.size,
      (co[ctx.wps.size + 2 * i]!).toNat ≤ j ∧ j < (co[ctx.wps.size + 2 * i + 1]!).toNat := by
  simp [inRanges, inRange]

/-- The range of the interval `i` clamped to the run `[j, je]` lies in it. -/
private theorem rangeLo_rangeHi_le (ctx : Ctx) (co : Array UInt32) (i : ℕ) {j je : USize}
    (h : j ≤ je) :
    j.toNat ≤ (rangeLo ctx co i j je).toNat ∧
      (rangeLo ctx co i j je).toNat ≤ (rangeHi ctx co i j je).toNat ∧
      (rangeHi ctx co i j je).toNat ≤ je.toNat := by
  rw [USize.le_iff_toNat_le] at h
  simp only [rangeHi, rangeLo]
  split_ifs <;> simp only [USize.lt_iff_toNat_lt, Nat.not_lt] at * <;> lia

/-- A block of the run `[j, je)` lies in the range of the interval `i` exactly when it lies in the
range clamped to the run. -/
private theorem inRange_eq_of_le_of_lt (ctx : Ctx) (co : Array UInt32) (i : ℕ) {j je : USize}
    {x : ℕ} (hj : j.toNat ≤ x) (hje : x < je.toNat) :
    inRange ctx co i x = (decide ((rangeLo ctx co i j je).toNat ≤ x) &&
      decide (x < (rangeHi ctx co i j je).toNat)) := by
  simp only [inRange, rangeHi, rangeLo]
  split_ifs <;> simp only [USize.lt_iff_toNat_lt, Nat.not_lt, UInt32.toNat_toUSize] at * <;>
    grind

/-- The points of the blocks `j, …, je - 1` split at the block `n`. -/
private theorem flatMap_filter_range'_eq_append {α : Type} (B : ℕ → Bool) (g : ℕ → List α)
    {j n je : ℕ} (h1 : j ≤ n) (h2 : n ≤ je) :
    ((List.range' (512 * j) (512 * (je - j))).filter B).flatMap g =
      ((List.range' (512 * j) (512 * (n - j))).filter B).flatMap g ++
        ((List.range' (512 * n) (512 * (je - n))).filter B).flatMap g := by
  rw [← List.flatMap_append, ← List.filter_append, show 512 * n = 512 * j + 512 * (n - j) by lia,
    List.range'_append_1, show 512 * (n - j) + 512 * (je - n) = 512 * (je - j) by lia]

/-- The filter of the positions of the blocks `j, …, je - 1` by a test that agrees with another on
them. -/
private theorem filter_range'_congr {B B' : ℕ → Bool} {j je : ℕ}
    (h : ∀ n, j ≤ n / 512 → n / 512 < je → B n = B' n) :
    (List.range' (512 * j) (512 * (je - j))).filter B =
      (List.range' (512 * j) (512 * (je - j))).filter B' :=
  List.filter_congr fun n hn ↦ by
    rw [List.mem_range'_1] at hn
    exact h n (by lia) (by lia)

/-- The filter of the positions of the blocks `j, …, je - 1` by a test that fails on them. -/
private theorem filter_range'_eq_nil {B : ℕ → Bool} {j je : ℕ}
    (h : ∀ n, j ≤ n / 512 → n / 512 < je → B n = false) :
    (List.range' (512 * j) (512 * (je - j))).filter B = [] :=
  List.filter_eq_nil_iff.2 fun n hn ↦ by
    rw [List.mem_range'_1] at hn
    simp [h n (by lia) (by lia)]

/-- A run that is sieved only when it is not empty. -/
private theorem toList_ite_lt {F : ℕ → Bool} {g : ℕ → List Point} {j je : USize}
    {f : Array Point → Array Point}
    (hf : j < je → ∀ out, (f out).toList = out.toList ++
      ((List.range' (512 * j.toNat) (512 * (je.toNat - j.toNat))).filter F).flatMap g)
    (out : Array Point) :
    (if j < je then f out else out).toList = out.toList ++
      ((List.range' (512 * j.toNat) (512 * (je.toNat - j.toNat))).filter F).flatMap g := by
  split_ifs with h
  · exact hf h out
  · rw [Nat.sub_eq_zero_of_le (by rw [USize.lt_iff_toNat_lt] at h; lia)]
    simp

/-- The run `[j, je)` cut by the range of the interval `i`: the parts below and above the range,
sieved by `f` for the blocks outside `B`, are the blocks of the run outside the range and `B`. -/
private theorem toList_rangeSplit {ctx : Ctx} (co : Array UInt32) (i : ℕ) {j je : USize}
    (hjje : j ≤ je) {B F : ℕ → Bool} {g : ℕ → List Point}
    {f : USize → USize → Array Point → Array Point}
    (hf : ∀ j' je', j.toNat ≤ j'.toNat → je'.toNat ≤ je.toNat → j' < je' → ∀ out,
      (f j' je' out).toList = out.toList ++
        ((List.range' (512 * j'.toNat) (512 * (je'.toNat - j'.toNat))).filter fun n ↦
          !B (n / 512) && F n).flatMap g)
    (out : Array Point) :
    (let out := if j < rangeLo ctx co i j je then f j (rangeLo ctx co i j je) out else out
      if rangeHi ctx co i j je < je then f (rangeHi ctx co i j je) je out else out).toList =
      out.toList ++ ((List.range' (512 * j.toNat) (512 * (je.toNat - j.toNat))).filter fun n ↦
        !(inRange ctx co i (n / 512) || B (n / 512)) && F n).flatMap g := by
  obtain ⟨h1, h2, h3⟩ := rangeLo_rangeHi_le ctx co i hjje
  have e (x : ℕ) (hx : j.toNat ≤ x) (hx' : x < je.toNat) := inRange_eq_of_le_of_lt ctx co i hx hx'
  dsimp only
  rw [toList_ite_lt (hf _ _ (by lia) le_rfl), toList_ite_lt (hf _ _ le_rfl (by lia)),
    List.append_assoc, flatMap_filter_range'_eq_append _ _ h1 (h2.trans h3),
    flatMap_filter_range'_eq_append _ _ h2 h3,
    filter_range'_eq_nil (j := (rangeLo ctx co i j je).toNat) fun n hn hn' ↦ by
      simp [e (n / 512) (by lia) (by lia), hn, hn'],
    List.flatMap_nil, List.nil_append,
    filter_range'_congr (j := j.toNat) (je := (rangeLo ctx co i j je).toNat)
      (B := fun n ↦ !(inRange ctx co i (n / 512) || B (n / 512)) && F n)
      (B' := fun n ↦ !B (n / 512) && F n) fun n hn hn' ↦ by
        simp [e (n / 512) (by lia) (by lia), Nat.not_le.2 hn'],
    filter_range'_congr (j := (rangeHi ctx co i j je).toNat)
      (B := fun n ↦ !(inRange ctx co i (n / 512) || B (n / 512)) && F n)
      (B' := fun n ↦ !B (n / 512) && F n) fun n hn hn' ↦ by
        simp [e (n / 512) (by lia) (by lia), Nat.not_lt.2 hn]]

/-- The sieve of the blocks `j, …, je - 1` of a chunk, those in the range of the interval `i` of the
region in `co` skipped. -/
theorem toList_runLast {ctx : Ctx} (co : Array UInt32) {X : Array UInt32}
    (hX : ctx.wps.usize ≤ X.usize) (a b : ℤ) (fill : UInt64) {cj' JE NB : ℕ} {E : ℕ → Bool}
    {P : ℕ → ℕ → Bool} (hS : BlockSieve ctx X cj' JE P) (hE : RowEdges ctx NB E) (hJE : JE ≤ NB)
    {cj : USize} (hcj : cj.toNat = cj') (i : ℕ) {j je : USize} (hj : cj' ≤ j.toNat)
    (hjje : j ≤ je) (hje : je.toNat ≤ JE) (out : Array Point) :
    (runLast ctx co X hX a b fill cj i j je out).toList = out.toList ++
      ((List.range' (512 * j.toNat) (512 * (je.toNat - j.toNat))).filter fun n ↦
        !inRange ctx co i (n / 512) &&
          (fill.toBitVec.getLsbD (n % 64) && E n && P ctx.wps.size n)).flatMap
        (survivorPoints ctx a b) :=
  (toList_rangeSplit co i hjje (B := fun _ ↦ false)
    (F := fun n ↦ fill.toBitVec.getLsbD (n % 64) && E n && P ctx.wps.size n)
    (g := survivorPoints ctx a b)
    (f := fun j' je' out ↦ runBlocks ctx X hX a b fill cj j' (je' - j') out)
    (fun j' je' h1 h2 h3 out ↦ by
      have hsub := USize.toNat_sub_of_le _ _ (USize.le_of_lt h3)
      have h3' := USize.lt_iff_toNat_lt.1 h3
      rw [toList_runBlocks hX a b fill hS hE hJE hcj (by lia) (by rw [hsub]; lia)
        (by rw [hsub]; lia), hsub, Bool.not_false]
      simp only [Bool.true_and]) out).trans (by simp only [Bool.or_false])

/-- The sieve of the blocks `j, …, je - 1` of a chunk, those in the ranges of the intervals
`i, i + 1, …` of the region in `co` skipped. -/
theorem toList_runRanges {ctx : Ctx} (co : Array UInt32) {X : Array UInt32}
    (hX : ctx.wps.usize ≤ X.usize) (a b : ℤ) (fill : UInt64) {cj' JE NB : ℕ} {E : ℕ → Bool}
    {P : ℕ → ℕ → Bool} (hS : BlockSieve ctx X cj' JE P) (hE : RowEdges ctx NB E) (hJE : JE ≤ NB)
    {cj : USize} (hcj : cj.toNat = cj') {i : ℕ} (hi : i < ctx.region.size) {j je : USize}
    (hj : cj' ≤ j.toNat) (hjje : j ≤ je) (hje : je.toNat ≤ JE) (out : Array Point) :
    (runRanges ctx co X hX a b fill cj i j je out).toList = out.toList ++
      ((List.range' (512 * j.toNat) (512 * (je.toNat - j.toNat))).filter fun n ↦
        !(List.range' i (ctx.region.size - i)).any (inRange ctx co · (n / 512)) &&
          (fill.toBitVec.getLsbD (n % 64) && E n && P ctx.wps.size n)).flatMap
        (survivorPoints ctx a b) := by
  rw [runRanges]
  by_cases h : i + 1 < ctx.region.size
  · simp only [h, ↓reduceIte]
    rw [show ctx.region.size - i = ctx.region.size - (i + 1) + 1 by lia, List.range'_succ]
    simp only [List.any_cons]
    exact toList_rangeSplit co i hjje
      (B := fun x ↦ (List.range' (i + 1) (ctx.region.size - (i + 1))).any (inRange ctx co · x))
      (F := fun n ↦ fill.toBitVec.getLsbD (n % 64) && E n && P ctx.wps.size n)
      (fun j' je' h1 h2 h3 out ↦ toList_runRanges co hX a b fill hS hE hJE hcj h (by lia)
        (USize.le_of_lt h3) (by lia) out) out
  · simp only [h, ↓reduceIte]
    rw [show ctx.region.size - i = 1 by lia,
      toList_runLast co hX a b fill hS hE hJE hcj i hj hjje hje]
    simp
termination_by ctx.region.size - i

theorem inRanges_eq_false_of_size_eq_zero {ctx : Ctx} (h : ctx.region.size = 0)
    (co : Array UInt32) (j : ℕ) : inRanges ctx co j = false := by
  simp [inRanges, h]

/-- The sieve of the blocks `j, …, je - 1` of the chunk that starts at the block `j`, those in the
ranges of the region in `co` skipped. -/
theorem toList_sieveChunk {ctx : Ctx} (co : Array UInt32) {X : Array UInt32}
    (hX : ctx.wps.usize ≤ X.usize) (a b : ℤ) (fill : UInt64) {JE NB : ℕ} {E : ℕ → Bool}
    {P : ℕ → ℕ → Bool} {j je : USize} (hS : BlockSieve ctx X j.toNat JE P)
    (hE : RowEdges ctx NB E) (hJE : JE ≤ NB) (hj : j < je) (hje : je.toNat ≤ JE)
    (out : Array Point) :
    (sieveChunk ctx co X hX a b fill j je out).toList = out.toList ++
      ((List.range' (512 * j.toNat) (512 * (je.toNat - j.toNat))).filter fun n ↦
        !inRanges ctx co (n / 512) && fill.toBitVec.getLsbD (n % 64) && E n &&
          P ctx.wps.size n).flatMap (survivorPoints ctx a b) := by
  have hj' := USize.lt_iff_toNat_lt.1 hj
  have hsub := USize.toNat_sub_of_le _ _ (USize.le_of_lt hj)
  rw [sieveChunk]
  split_ifs with h0 h1
  · rw [toList_runBlocks hX a b fill hS hE hJE rfl le_rfl (by rw [hsub]; lia) (by rw [hsub]; lia),
      hsub]
    simp only [inRanges_eq_false_of_size_eq_zero h0, Bool.not_false, Bool.true_and]
  · rw [toList_runLast co hX a b fill hS hE hJE rfl 0 le_rfl (USize.le_of_lt hj) hje]
    simp [inRanges, h1, Bool.and_assoc]
  · rw [toList_runRanges co hX a b fill hS hE hJE rfl (i := 0) (by lia) le_rfl (USize.le_of_lt hj)
      hje]
    simp [inRanges, List.range_eq_range', Bool.and_assoc]

/-! ### The chunks of a row -/

/-- The blocks from `j` up to `JPoints.Fast.coverEnd ctx co i k j` lie in the ranges of the region
in `co`, when `k` is the index of the range of the interval `i`. -/
theorem inRanges_eq_true_of_le_of_lt_coverEnd {ctx : Ctx} {co : Array UInt32} {i k j : USize}
    {x : ℕ} (hk : k.toNat = ctx.wps.size + 2 * i.toNat) (hj : j.toNat ≤ x)
    (hx : x < (coverEnd ctx co i k j).toNat) : inRanges ctx co x = true := by
  fun_induction coverEnd ctx co i k j with
  | case1 i k j h e ih =>
    have hk1 := USize.toNat_add_one_of_lt h.2.1
    have hk2 : (k + 2).toNat = k.toNat + 2 := by
      rw [show k + 2 = k + 1 + 1 by grind, USize.toNat_add_one_of_lt h.2.2, hk1]
    have hk' : (k + 2).toNat = ctx.wps.size + 2 * (i + 1).toNat := by
      rw [hk2, USize.toNat_add_one_of_lt h.1]; lia
    split_ifs at ih hx with hm
    · by_cases hxe : x < e.toNat
      · refine (inRanges_eq_true_iff ..).2 ⟨i.toNat, Array.toNat_lt_size_of_lt_usize h.1, ?_, ?_⟩
        · have := USize.le_iff_toNat_le.1 hm.1
          rw [UInt32.toNat_toUSize, Array.uget_eq_getElem!, hk] at this
          lia
        · rw [UInt32.toNat_toUSize, Array.uget_eq_getElem!, hk1, hk] at hxe
          exact hxe
      · exact ih hk' (by lia) hx
    · exact ih hk' hj hx
  | case2 => lia

/-- The points of the positions from the block `j'` on that a filter keeps, after `ys`, are those
from the block `j` on, when the filter keeps no position of a block in the ranges of the region in
`co` and the blocks from `j` to `j'` lie in them (`JPoints.Fast.coverEnd`). -/
private theorem eq_append_flatMap_filter_of_le_coverEnd (ctx : Ctx) (co : Array UInt32) {α : Type}
    {B : ℕ → Bool} {g : ℕ → List α} {xs ys : List α} (hK : ctx.wps.size < 2 ^ 32)
    (hB : ∀ n, inRanges ctx co (n / 512) = true → B n = false) {j : USize} {j' NB : ℕ}
    (h1 : j.toNat ≤ j') (h2 : j' ≤ (coverEnd ctx co 0 ctx.wps.usize j).toNat) (h3 : j' ≤ NB)
    (h : xs = ys ++ ((List.range' (512 * j') (512 * (NB - j'))).filter B).flatMap g) :
    xs = ys ++ ((List.range' (512 * j.toNat) (512 * (NB - j.toNat))).filter B).flatMap g := by
  have hk : ctx.wps.usize.toNat = ctx.wps.size + 2 * (0 : USize).toNat := by
    rw [Array.toNat_usize_of_lt hK, USize.toNat_zero, Nat.mul_zero, Nat.add_zero]
  rw [h, flatMap_filter_range'_eq_append B g h1 h3, filter_range'_eq_nil fun n hn hn' ↦
    hB n (inRanges_eq_true_of_le_of_lt_coverEnd hk hn (by lia)), List.flatMap_nil,
    List.nil_append]

private theorem toNat_chunkEnd {nb cb j : USize} (hcb : 0 < cb.toNat) (hj : j < nb)
    (h : nb.toNat + cb.toNat < 2 ^ 32) :
    (chunkEnd nb cb j).toNat = min (j.toNat + cb.toNat) nb.toNat := by
  have hj' := USize.lt_iff_toNat_lt.1 hj
  rw [chunkEnd]
  split_ifs with hc
  · have := USize.lt_iff_toNat_lt.1 hc.2
    rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt hj)] at this
    rw [USize.toNat_add_of_lt (by lia)]
    lia
  · have : ¬cb.toNat < nb.toNat - j.toNat := fun h' ↦ hc ⟨USize.lt_iff_toNat_lt.2 hcb,
      USize.lt_iff_toNat_lt.2 (by rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt hj)]; exact h')⟩
    lia

private theorem toNat_chunkEnd_of_rowEdges {ctx : Ctx} {NB : ℕ} {E : ℕ → Bool}
    (hE : RowEdges ctx NB E) (hcb : 0 < ctx.cb.toNat) (hcb' : ctx.cb.toNat < 2 ^ 31) {j : USize}
    (hj : j < ctx.nb) :
    (chunkEnd ctx.nb ctx.cb j).toNat = min (j.toNat + ctx.cb.toNat) NB := by
  have := hE.blocks_lt
  rw [← hE.nb_eq]
  exact toNat_chunkEnd hcb hj (by rw [hE.nb_eq]; lia)

/-- The points of the chunk of a row from its first block `j` to its end `je`, followed by those of
the blocks after it up to the end of the row, are those of the blocks from `j` on. -/
private theorem toList_sieveChunk_append {ctx : Ctx} (co : Array UInt32) {X : Array UInt32}
    (hX : ctx.wps.usize ≤ X.usize) (a b : ℤ) (fill : UInt64) {NB : ℕ} {E : ℕ → Bool}
    {P : ℕ → ℕ → Bool} (hE : RowEdges ctx NB E) {j je : USize}
    (hS : BlockSieve ctx X j.toNat (min (j.toNat + ctx.cb.toNat) NB) P) (hcb : 0 < ctx.cb.toNat)
    (hj : j.toNat < NB) (hje : je.toNat = min (j.toNat + ctx.cb.toNat) NB) (out : Array Point) :
    (sieveChunk ctx co X hX a b fill j je out).toList ++
        ((List.range' (512 * je.toNat) (512 * (NB - je.toNat))).filter fun n ↦
          !inRanges ctx co (n / 512) && fill.toBitVec.getLsbD (n % 64) && E n &&
            P ctx.wps.size n).flatMap (survivorPoints ctx a b) =
      out.toList ++ ((List.range' (512 * j.toNat) (512 * (NB - j.toNat))).filter fun n ↦
        !inRanges ctx co (n / 512) && fill.toBitVec.getLsbD (n % 64) && E n &&
          P ctx.wps.size n).flatMap (survivorPoints ctx a b) := by
  rw [toList_sieveChunk co hX a b fill hS hE (min_le_right _ _)
    (USize.lt_iff_toNat_lt.2 (by rw [hje]; lia)) hje.le, List.append_assoc,
    ← flatMap_filter_range'_eq_append _ _ (by rw [hje]; lia) (by rw [hje]; lia)]

/-- The sieve of the chunks of a row from the chunk `c` on, whose first block is `j`, lists the
points of the positions from the block `j` on, outside the ranges of the region in `co`, whose bits
the fill word, the edge masks and all word primes keep, when the chunks have `ctx.cb` blocks each
and offsets that satisfy `Q`, for which the reads of the word primes are those of `P`. -/
-- lint: allow long-proof: one case per branch of `JPoints.Fast.chunkLoop`, by its induction
theorem toList_chunkLoop {ctx : Ctx} (co : Array UInt32) (hco : ctx.wps.usize ≤ co.usize)
    (a b : ℤ) (fill : UInt64) {NB : ℕ} {E : ℕ → Bool} {P : ℕ → ℕ → Bool}
    (hE : RowEdges ctx NB E) (hcb : 0 < ctx.cb.toNat) (hcb' : ctx.cb.toNat < 2 ^ 31)
    {Q : ℕ → Array UInt32 → Prop}
    (hB : ∀ c X, c * ctx.cb.toNat < NB → Q c X →
      BlockSieve ctx X (c * ctx.cb.toNat) (min (c * ctx.cb.toNat + ctx.cb.toNat) NB) P)
    (hQ0 : Q 0 co) (hQ : ∀ c : USize, c ≠ 0 → ∀ cw hcw,
      Q c.toNat (chunkOffsets ctx co hco c 0 cw hcw).1)
    (c j : USize) (hj : j.toNat < NB → j.toNat = c.toNat * ctx.cb.toNat) (hc : c.toNat ≤ NB)
    (out : Array Point) (cw : { cw : Array UInt32 // ctx.wps.usize ≤ cw.usize }) :
    (chunkLoop ctx co hco a b fill c j out cw).1.toList = out.toList ++
      ((List.range' (512 * j.toNat) (512 * (NB - j.toNat))).filter fun n ↦
        !inRanges ctx co (n / 512) && fill.toBitVec.getLsbD (n % 64) && E n &&
          P ctx.wps.size n).flatMap (survivorPoints ctx a b) := by
  have hblk := hE.blocks_lt
  have hK (h : 0 < NB) : ctx.wps.size < 2 ^ 32 := (hB 0 co (by lia) hQ0).size_wps_lt
  fun_induction chunkLoop ctx co hco a b fill c j out cw with
  | case1 c j out cw hjn je e hje he c' hc' ih =>
    have he' : e.toNat < NB := hE.nb_eq ▸ USize.lt_iff_toNat_lt.1 he
    have hm : (c' * ctx.cb).toNat = e.toNat / ctx.cb.toNat * ctx.cb.toNat := USize.toNat_div_mul ..
    have hme := Nat.div_mul_le_self e.toNat ctx.cb.toNat
    exact eq_append_flatMap_filter_of_le_coverEnd ctx co (hK (by lia)) (fun n hn ↦ by simp [hn])
      (by lia [toNat_lt_toNat_chunkEnd (cb := ctx.cb) hjn]) (by lia) (by lia)
      (ih (fun _ ↦ by rw [hm, USize.toNat_div])
        (by rw [USize.toNat_div]; lia [Nat.div_le_self e.toNat ctx.cb.toNat]))
  | case2 c j out cw hjn je e hje he c' hc' ih =>
    have hjn' : j.toNat < NB := hE.nb_eq ▸ USize.lt_iff_toNat_lt.1 hjn
    have he' : e.toNat < NB := hE.nb_eq ▸ USize.lt_iff_toNat_lt.1 he
    have hje' := toNat_chunkEnd_of_rowEdges hE hcb hcb' hjn
    have hjc := hj hjn'
    have hc1 : (c + 1).toNat = c.toNat + 1 := USize.toNat_add_ofNat_of_lt (by lia)
    exact eq_append_flatMap_filter_of_le_coverEnd ctx co (hK (by lia)) (fun n hn ↦ by simp [hn])
      (by lia) (USize.le_iff_toNat_le.1 hje) (by lia) (ih (by rw [hje', hc1, Nat.succ_mul]; lia)
        (by rw [hc1]; lia [Nat.le_mul_of_pos_right c.toNat hcb]))
  | case3 c j out cw hjn je e hje he =>
    have hjn' : j.toNat < NB := hE.nb_eq ▸ USize.lt_iff_toNat_lt.1 hjn
    exact eq_append_flatMap_filter_of_le_coverEnd ctx co (hK (by lia)) (fun n hn ↦ by simp [hn])
      hjn'.le (hE.nb_eq ▸ Nat.not_lt.1 (mt USize.lt_iff_toNat_lt.2 he)) le_rfl (by simp)
  | case4 j out cw hjn je e hje ih =>
    have hjn' : j.toNat < NB := hE.nb_eq ▸ USize.lt_iff_toNat_lt.1 hjn
    have hje := toNat_chunkEnd_of_rowEdges hE hcb hcb' hjn
    have hj0 : j.toNat = 0 := by rw [hj hjn', USize.toNat_zero, Nat.zero_mul]
    have hS := hB 0 co (by lia) hQ0
    rw [Nat.zero_mul, ← hj0] at hS
    rw [ih (by rw [hje, USize.toNat_one]; lia) (by rw [USize.toNat_one]; lia),
      toList_sieveChunk_append co hco a b fill hE hS hcb hjn' hje]
  | case5 c j out cw hjn je e hje hc0 cw' hcw' heq ih =>
    have hjn' : j.toNat < NB := hE.nb_eq ▸ USize.lt_iff_toNat_lt.1 hjn
    have hje := toNat_chunkEnd_of_rowEdges hE hcb hcb' hjn
    have hjc := hj hjn'
    have hc' : (c + 1).toNat = c.toNat + 1 := USize.toNat_add_ofNat_of_lt (by lia)
    have hS := hB c.toNat cw' (by lia) (by simpa only [heq] using hQ c hc0 cw.1 cw.2)
    rw [← hjc] at hS
    rw [ih (by rw [hje, hc', Nat.succ_mul]; lia)
      (by rw [hc']; lia [Nat.le_mul_of_pos_right c.toNat hcb]),
      toList_sieveChunk_append co hcw' a b fill hE hS hcb hjn' hje]
  | case6 c j out cw hj' =>
    simp [Nat.sub_eq_zero_of_le (hE.nb_eq ▸ Nat.not_lt.1 (mt USize.lt_iff_toNat_lt.2 hj'))]

end JPoints.Fast

end
