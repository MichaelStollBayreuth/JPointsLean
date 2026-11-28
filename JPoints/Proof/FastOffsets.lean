/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Proof.FastBlocks
public import Mathlib.Algebra.Order.Ring.Abs

import JPoints.Mathlib.Algebra.Order.BigOperators.Group.List
import JPoints.Proof.Bits
import JPoints.Proof.Constants
import JPoints.Proof.Containers
import JPoints.Proof.FastTables
import Mathlib.Data.Int.ModEq

/-!
# The offsets of the word primes in the rows of the fast search

The sieve of a row `(a, b)` reads the words of the word prime `q` of the prime `p = q.p` from the
long table at an offset: the class offset of the row (`JPoints.Fast.classOffset`), the byte of the
word of the phase `q.f` in the class block of `(a mod p, b mod p)`, for the first chunk of the row,
and for a later chunk the byte of the word of its phase (`JPoints.Fast.ChunkOffsets`).
`JPoints.Fast.rowOffsets` computes the class offsets of a row (`JPoints.Fast.rowOffsets_mkCtx`),
`JPoints.Fast.nextOffsets` moves them from the row `(a, b)` to the row `(a, b + m)` by the
increments of `JPoints.Fast.offsetIncrements` (`JPoints.Fast.nextOffsets_mkCtx`), and
`JPoints.Fast.chunkOffsets` adds the phase deltas of `JPoints.Fast.chunkPhases`
(`JPoints.Fast.chunkOffsets_mkCtx`). The reads of the word primes at the offsets of a chunk pass
the bound test of `JPoints.Fast.blockLoop` and give the classes of the triples of the chunk
(`JPoints.Fast.blockSieve_mkCtx`).

## Main definitions

* `JPoints.Fast.classOffset`: the byte of the word of the phase of a row in its class block.
* `JPoints.Fast.RowOffsets`, `JPoints.Fast.ChunkOffsets`: the offsets of a row and of a chunk.
* `JPoints.Fast.WordPrimeBounds`: the bounds of a word prime that keep the offsets below
  `2 ^ 32`.

## Main statements

* `JPoints.Fast.rowOffsets_mkCtx`, `JPoints.Fast.nextOffsets_mkCtx`: the class offsets of the
  first row of a first coordinate and of the next row.
* `JPoints.Fast.chunkOffsets_mkCtx`: the offsets of a chunk.
* `JPoints.Fast.blockSieve_mkCtx`: the reads of the word primes at the offsets of a chunk.

## Implementation notes

The word primes of the context are within the bounds of `JPoints.Fast.WordPrimeBounds`
(`JPoints.Fast.wordPrimeBounds_mkCtx`): the long table has fewer than `2 ^ 31` bytes, so that no
offset wraps around in `UInt32` or `USize`. The increments of `JPoints.Fast.nextOffsets` are read
by `JPoints.Fast.get32`, whose test compares with the size of the array modulo `USize.size`, so
that `JPoints.Fast.nextOffsets_mkCtx` asks for an array of fewer than `2 ^ 32` entries.
-/

@[expose] public section

namespace JPoints.Fast

/-- The byte, in the long table, of the word of the phase `q.f` in the block of the class
`(a mod p, b mod p)` of the word prime `q` of the prime `p = q.p`. -/
def classOffset (q : WordPrime) (a : ℕ) (b : ℤ) : ℕ :=
  q.base.toNat + (a % q.p.toNat * q.p.toNat + (b % (q.p.toNat : ℤ)).toNat) * q.stride.toNat +
    8 * q.f.toNat

/-- The first entries of `co` are the class offsets of the row `(a, b)` at the word primes of
`ctx`. -/
def RowOffsets (ctx : Ctx) (a : ℕ) (b : ℤ) (co : Array UInt32) : Prop :=
  ∀ k (hk : k < ctx.wps.size), (co[k]!).toNat = classOffset ctx.wps[k] a b

/-! ### The class offsets of a row -/

private theorem getElem!_rowOffsets (wps : Array WordPrime) (hw : wps.size < 2 ^ 32) (aU bh : USize)
    {i : ℕ} (hi : i < wps.size) (k : USize) (co : Array UInt32) (hco : wps.usize ≤ co.usize) :
    (rowOffsets wps aU bh k co hco).1[i]! = if i < k.toNat then co[i]! else
      (wps[i].base + (aU % wps[i].p * wps[i].p + (bh + wps[i].hp) % wps[i].p) * wps[i].stride +
        8 * wps[i].f).toUInt32 := by
  induction k, co, hco using rowOffsets.induct (wps := wps) (aU := aU) (bh := bh) with
  | case1 k co hco h q o ih =>
    rw [rowOffsets, dite_eq_left h]
    dsimp only
    rw [ih, USize.toNat_add_one_of_lt h, Array.getElem!_uset]
    rcases Nat.lt_trichotomy i k.toNat with h1 | rfl | h1
    · simp [h1, Nat.lt_succ_of_lt h1, Nat.ne_of_gt h1]
    · simp [q, o]
    · simp [show ¬i < k.toNat + 1 by lia, show ¬i < k.toNat by lia]
  | case2 k co hco h =>
    rw [rowOffsets, dite_eq_right h]
    have : wps.size ≤ k.toNat := by
      rw [USize.lt_iff_toNat_lt, Array.toNat_usize_of_lt hw] at h; lia
    simp [show i < k.toNat by lia]

theorem size_offsetIncrements (wps : Array WordPrime) (aU m k : USize) (aux : Array UInt32) :
    (offsetIncrements wps aU m k aux).size = aux.size := by
  fun_induction offsetIncrements wps aU m k aux with
  | case1 k aux h q i aux₁ aux₂ ih => simp only [ih, aux₂, aux₁, Array.size_set!]
  | case2 => rfl

private theorem getElem!_offsetIncrements_of_lt (wps : Array WordPrime) (aU m k : USize)
    (aux : Array UInt32) {j : ℕ} (hj : j < 3 * k.toNat) :
    (offsetIncrements wps aU m k aux)[j]! = aux[j]! := by
  fun_induction offsetIncrements wps aU m k aux with
  | case1 k aux h q i aux₁ aux₂ ih =>
    rw [ih (by rw [USize.toNat_add_one_of_lt h]; lia)]
    simp only [aux₂, aux₁, i]
    grind
  | case2 => rfl

private theorem getElem!_offsetIncrements (wps : Array WordPrime) (hw : wps.size < 2 ^ 32)
    (aU m : USize) {i : ℕ} (hi : i < wps.size) (k : USize) (hk : k.toNat ≤ i) (aux : Array UInt32)
    (haux : 3 * wps.size ≤ aux.size) :
    (offsetIncrements wps aU m k aux)[3 * i]! = (m % wps[i].p * wps[i].stride).toUInt32 ∧
      (offsetIncrements wps aU m k aux)[3 * i + 1]! =
        (wps[i].base + (aU % wps[i].p * wps[i].p + wps[i].p) * wps[i].stride +
          8 * wps[i].f).toUInt32 ∧
      (offsetIncrements wps aU m k aux)[3 * i + 2]! = (wps[i].p * wps[i].stride).toUInt32 := by
  fun_induction offsetIncrements wps aU m k aux with
  | case1 k aux h q j aux₁ aux₂ ih =>
    have hk1 := USize.toNat_add_one_of_lt h
    rcases Nat.eq_or_lt_of_le hk with rfl | hki
    · have hq : q = wps[k.toNat] := rfl
      refine ⟨?_, ?_, ?_⟩ <;> rw [getElem!_offsetIncrements_of_lt _ _ _ _ _ ?_] <;>
        simp only [aux₂, aux₁, j, q, hk1] <;> grind
    · exact ih (by lia) (by simp only [aux₁, aux₂, Array.size_set!]; lia)
  | case2 k aux h =>
    have : wps.size ≤ k.toNat := by
      rw [USize.lt_iff_toNat_lt, Array.toNat_usize_of_lt hw] at h; lia
    lia

private theorem get32_eq_getElem! (xs : Array UInt32) (hxs : xs.size < 2 ^ 32) {i : USize}
    (h : i.toNat < xs.size) : get32 xs i = xs[i.toNat]! := by
  rw [get32, dite_eq_left (USize.lt_iff_toNat_lt.2 (by rwa [Array.toNat_usize_of_lt hxs]))]
  exact (getElem!_pos xs i.toNat h).symm

private theorem getElem!_nextOffsets (wps : Array WordPrime) (hw : wps.size < 2 ^ 32)
    (aux : Array UInt32) {i : ℕ} (hi : i < wps.size) (k : USize) (co : Array UInt32)
    (hco : wps.usize ≤ co.usize) :
    (nextOffsets wps aux k co hco).1[i]! = if i < k.toNat then co[i]! else
      if get32 aux (3 * i.toUSize + 1) ≤ co[i]! + get32 aux (3 * i.toUSize) then
        co[i]! + get32 aux (3 * i.toUSize) - get32 aux (3 * i.toUSize + 2)
      else co[i]! + get32 aux (3 * i.toUSize) := by
  induction k, co, hco using nextOffsets.induct (wps := wps) (aux := aux) with
  | case1 k co hco h hk o o' ih =>
    rw [nextOffsets, dite_eq_left h]
    simp only [o', o, dite_eq_ite] at ih
    dsimp only
    rw [ih, USize.toNat_add_one_of_lt h, Array.getElem!_uset]
    rcases Nat.lt_trichotomy i k.toNat with h1 | rfl | h1
    · simp [h1, Nat.lt_succ_of_lt h1, Nat.ne_of_gt h1]
    · have hk' : k.toNat.toUSize = k := USize.ofNat_toNat
      simp only [lt_self_iff_false, Nat.lt_add_one, ↓reduceIte, hk', Array.uget_eq_getElem!]
    · simp [show ¬i < k.toNat + 1 by lia, show ¬i < k.toNat by lia, Nat.ne_of_lt h1]
  | case2 k co hco h =>
    rw [nextOffsets, dite_eq_right h]
    have : wps.size ≤ k.toNat := by
      rw [USize.lt_iff_toNat_lt, Array.toNat_usize_of_lt hw] at h; lia
    simp [show i < k.toNat by lia]

/- The class offset of the row `(a, b + m)` from that of the row `(a, b)`, by the increment, the
end of the class blocks of `a mod p` and their span, as `JPoints.Fast.nextOffsets` steps it. -/
private theorem ite_add_mul_le_eq {base X B M p s f : ℕ} (hs : 0 < s) (hB : B < p) (hM : M < p) :
    (if base + (X + p) * s + 8 * f ≤ base + (X + B) * s + 8 * f + M * s then
      base + (X + B) * s + 8 * f + M * s - p * s
    else base + (X + B) * s + 8 * f + M * s) = base + (X + (B + M) % p) * s + 8 * f := by
  rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt hM]
  by_cases h : p ≤ B + M
  · obtain ⟨T, hT⟩ := Nat.exists_eq_add_of_le h
    have e : (B + M) * s = (p + T) * s := by rw [hT]
    rw [ite_eq_left h, show B + M - p = T by lia]
    split_ifs <;> lia
  · have e := Nat.mul_le_mul_right s (show B + M + 1 ≤ p by lia)
    rw [ite_eq_right h]
    split_ifs <;> lia

private theorem toNat_ite_le_add {C D E S : UInt32} (h : C.toNat + D.toNat < 2 ^ 32)
    (hs : E.toNat ≤ C.toNat + D.toNat → S.toNat ≤ C.toNat + D.toNat) :
    (if E ≤ C + D then C + D - S else C + D).toNat =
      if E.toNat ≤ C.toNat + D.toNat then C.toNat + D.toNat - S.toNat else C.toNat + D.toNat := by
  have hCD : (C + D).toNat = C.toNat + D.toNat := by rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]
  by_cases hE : E.toNat ≤ C.toNat + D.toNat
  · rw [ite_eq_left (UInt32.le_iff_toNat_le.2 (by rwa [hCD])), ite_eq_left hE,
      UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (by rw [hCD]; exact hs hE)), hCD]
  · rw [ite_eq_right (fun h' ↦ hE (by rw [← hCD]; exact UInt32.le_iff_toNat_le.1 h')),
      ite_eq_right hE, hCD]

/-! ### The word primes and their bounds -/

/-- The candidates for the word primes are the tables of the odd primes up to `61`. -/
theorem eq_primeData_of_mem_wordChoice_fst {cs : List ℤ} {deg H : ℕ} {tu : Tuning}
    {d : PrimeData} (hd : d ∈ (wordChoice cs deg H tu).1) :
    d.p ∈ oddPrimes ∧ d.p ≤ 61 ∧ d = primeData cs deg d.p := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
  obtain ⟨hp, hp'⟩ := List.mem_filter.1 hp
  exact ⟨hp, of_decide_eq_true (Bool.and_eq_true_iff.1 hp').1, rfl⟩

/-- The word primes are among the candidates. -/
theorem mem_wordChoice_fst_of_mem_snd_fst {cs : List ℤ} {deg H : ℕ} {tu : Tuning}
    {d : PrimeData} (hd : d ∈ (wordChoice cs deg H tu).2.1) : d ∈ (wordChoice cs deg H tu).1 :=
  List.mem_mergeSort.1 (List.mem_of_mem_filter (List.mem_of_mem_take hd))

private theorem length_wordChoice_snd_fst_le (cs : List ℤ) (deg H : ℕ) (tu : Tuning) :
    (wordChoice cs deg H tu).2.1.length ≤ 53 := by
  simp only [wordChoice]
  refine (List.length_take_le' _ _).trans ((List.length_filter_le _ _).trans ?_)
  rw [List.length_mergeSort, List.length_map]
  exact (List.length_filter_le _ _).trans (by decide)

private theorem chunkBlocks_pos (nb lmax : ℕ) : 0 < chunkBlocks nb lmax :=
  Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

private theorem chunkBlocks_le (nb lmax : ℕ) : chunkBlocks nb lmax ≤ 128 := by
  rw [chunkBlocks]
  have hc1 : 1 ≤ max 1 (min 128 (lmax / 8)) := Nat.le_max_left _ _
  have hc2 : max 1 (min 128 (lmax / 8)) ≤ 128 := max_le (by decide) (min_le_left _ _)
  generalize max 1 (min 128 (lmax / 8)) = c at hc1 hc2 ⊢
  refine max_le (by decide) (Nat.le_trans ?_ hc2)
  rcases Nat.eq_zero_or_pos ((nb + c - 1) / c) with h0 | h0
  · rw [h0, Nat.div_zero]; exact Nat.zero_le _
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h0).2
      (by lia [Nat.lt_mul_div_succ (nb + c - 1) (Nat.lt_of_lt_of_le Nat.one_pos hc1)]))

private theorem blocksSize_le {p : ℕ} (hp : p ≤ 61) {L : ℕ} (hL : L ≤ 1024) :
    blocksSize p L ≤ 32298280 :=
  (Nat.mul_le_mul (Nat.mul_le_mul hp hp) (by lia : 8 * (p + L) ≤ 8 * (61 + 1024)) :
    p * p * (8 * (p + L)) ≤ 61 * 61 * (8 * (61 + 1024)))

/-- The bounds of a word prime `q` of a long table of `S < 2 ^ 31` bytes for the rows of the
height bound `H` cut into chunks of `cb ≤ 128` blocks, which keep the offsets of the rows below
`2 ^ 32`. -/
structure WordPrimeBounds (q : WordPrime) (H cb S : ℕ) : Prop where
  /-- The prime is positive. -/
  p_pos : 0 < q.p.toNat
  /-- The prime is at most `61`. -/
  p_le : q.p.toNat ≤ 61
  /-- The phase of the first word of a row is a residue. -/
  f_lt : q.f.toNat < q.p.toNat
  /-- The residue of `-H`. -/
  hp_eq : q.hp.toNat = (q.p.toNat - H % q.p.toNat) % q.p.toNat
  /-- The bytes of a class block for chunks of `8 cb` words. -/
  stride_eq : q.stride.toNat = 8 * (q.p.toNat + 8 * cb)
  /-- At most `128` blocks in a chunk. -/
  cb_le : cb ≤ 128
  /-- The class blocks of the prime lie in the table. -/
  base_le : q.base.toNat + q.p.toNat * q.p.toNat * q.stride.toNat ≤ S
  /-- The table has fewer than `2 ^ 31` bytes. -/
  S_lt : S < 2 ^ 31

/-- A byte `q.base + x q.stride + 8 q.f` of the class blocks of a word prime within its bounds, for
`x ≤ p²`, computed in `USize` and cut to `UInt32`, is exact. -/
private theorem WordPrimeBounds.toNat_toUInt32_add_mul_add {q : WordPrime} {H cb S : ℕ}
    (hq : WordPrimeBounds q H cb S) {x : USize} (hx : x.toNat ≤ q.p.toNat * q.p.toNat) :
    (q.base + x * q.stride + 8 * q.f).toUInt32.toNat =
      q.base.toNat + x.toNat * q.stride.toNat + 8 * q.f.toNat := by
  obtain ⟨hp0, hp, hf, -, hst, hcb, hbase, hS⟩ := hq
  have h1 := Nat.mul_le_mul_right q.stride.toNat hx
  have h8 : (8 * q.f).toNat = 8 * q.f.toNat := USize.toNat_ofNat_mul_of_lt (by lia)
  rw [USize.toNat_toUInt32, USize.toNat_add_mul_add_of_lt (by rw [h8]; lia), h8,
    Nat.mod_eq_of_lt (by lia)]

private theorem toNat_wordPrime_p {d : PrimeData} {L base : ℕ} {i₀ : ℤ} {H : ℕ}
    (hp : d.p < 2 ^ 32) : (wordPrime d L base i₀ H).p.toNat = d.p :=
  USize.toNat_ofNat_of_lt_32 hp

private theorem toNat_wordPrime_f {d : PrimeData} {L base : ℕ} {i₀ : ℤ} {H : ℕ} (hp0 : 0 < d.p)
    (hp : d.p < 2 ^ 32) : (wordPrime d L base i₀ H).f.toNat = (i₀ % (d.p : ℤ)).toNat :=
  USize.toNat_ofNat_of_lt_32 (by lia [Int.toNat_emod_lt i₀ hp0])

private theorem toNat_wordPrime_hp {d : PrimeData} {L base : ℕ} {i₀ : ℤ} {H : ℕ} (hp0 : 0 < d.p)
    (hp : d.p < 2 ^ 32) : (wordPrime d L base i₀ H).hp.toNat = (d.p - H % d.p) % d.p :=
  USize.toNat_ofNat_of_lt_32 ((Nat.mod_lt _ hp0).trans hp)

private theorem toNat_wordPrime_base {d : PrimeData} {L base : ℕ} {i₀ : ℤ} {H : ℕ}
    (h : base < 2 ^ 32) : (wordPrime d L base i₀ H).base.toNat = base :=
  USize.toNat_ofNat_of_lt_32 h

private theorem toNat_wordPrime_stride {d : PrimeData} {L base : ℕ} {i₀ : ℤ} {H : ℕ}
    (h : 8 * (d.p + L) < 2 ^ 32) : (wordPrime d L base i₀ H).stride.toNat = 8 * (d.p + L) :=
  USize.toNat_ofNat_of_lt_32 h

/-- The word prime of a prime `p ≤ 61` whose class blocks for chunks of `8 cb ≤ 1024` words lie in
a table of `S < 2 ^ 31` bytes is within its bounds. -/
private theorem wordPrimeBounds_wordPrime {d : PrimeData} (hp0 : 0 < d.p) (hp : d.p ≤ 61)
    {cb base S : ℕ} (hcb : cb ≤ 128) (hbase : base + blocksSize d.p (8 * cb) ≤ S) (hS : S < 2 ^ 31)
    (i₀ : ℤ) (H : ℕ) : WordPrimeBounds (wordPrime d (8 * cb) base i₀ H) H cb S :=
  have hp' : d.p < 2 ^ 32 := by lia
  { p_pos := by rwa [toNat_wordPrime_p hp']
    p_le := by rwa [toNat_wordPrime_p hp']
    f_lt := by rw [toNat_wordPrime_p hp', toNat_wordPrime_f hp0 hp']; exact Int.toNat_emod_lt _ hp0
    hp_eq := by rw [toNat_wordPrime_p hp', toNat_wordPrime_hp hp0 hp']
    stride_eq := by rw [toNat_wordPrime_p hp', toNat_wordPrime_stride (by lia)]
    cb_le := hcb
    base_le := by
      rw [toNat_wordPrime_p hp', toNat_wordPrime_stride (by lia), toNat_wordPrime_base (by lia)]
      exact hbase
    S_lt := hS }

/-- The class offset that `JPoints.Fast.rowOffsets` computes in `USize` for a word prime within its
bounds, which stays below `2 ^ 31`. -/
private theorem toNat_rowOffset {q : WordPrime} {H cb S : ℕ} (hq : WordPrimeBounds q H cb S)
    (aU : USize) {bh : USize} (hbh : bh.toNat < 2 ^ 28) :
    (q.base + (aU % q.p * q.p + (bh + q.hp) % q.p) * q.stride + 8 * q.f).toUInt32.toNat =
      q.base.toNat + (aU.toNat % q.p.toNat * q.p.toNat + (bh.toNat + q.hp.toNat) % q.p.toNat) *
        q.stride.toNat + 8 * q.f.toNat := by
  have hhp : q.hp.toNat < q.p.toNat := by rw [hq.hp_eq]; exact Nat.mod_lt _ hq.p_pos
  have hc : (aU % q.p * q.p + (bh + q.hp) % q.p).toNat =
      aU.toNat % q.p.toNat * q.p.toNat + (bh.toNat + q.hp.toNat) % q.p.toNat := by
    rw [USize.toNat_mod_mul_add_mod _ _ hq.p_pos (by lia [hq.p_le]),
      USize.toNat_add_of_lt (by lia [hq.p_le])]
  rw [hq.toNat_toUInt32_add_mul_add (by rw [hc]; lia [Nat.mul_add_lt_mul_of_lt
    (Nat.mod_lt aU.toNat hq.p_pos) le_rfl (Nat.mod_lt (bh.toNat + q.hp.toNat) hq.p_pos)]), hc]

/-- The end of the class blocks of `a mod p`, shifted by the phase, that
`JPoints.Fast.offsetIncrements` computes in `USize` for a word prime within its bounds. -/
private theorem toNat_classEnd {q : WordPrime} {H cb S : ℕ} (hq : WordPrimeBounds q H cb S)
    (aU : USize) :
    (q.base + (aU % q.p * q.p + q.p) * q.stride + 8 * q.f).toUInt32.toNat =
      q.base.toNat + (aU.toNat % q.p.toNat * q.p.toNat + q.p.toNat) * q.stride.toNat +
        8 * q.f.toNat := by
  have h1 := Nat.mul_le_mul_right q.p.toNat (Nat.mod_lt aU.toNat hq.p_pos)
  have h3 := Nat.mul_le_mul hq.p_le hq.p_le
  have hm : (aU % q.p * q.p).toNat = aU.toNat % q.p.toNat * q.p.toNat := by
    rw [USize.toNat_mul_of_lt (by rw [USize.toNat_mod]; lia), USize.toNat_mod]
  have hc : (aU % q.p * q.p + q.p).toNat = aU.toNat % q.p.toNat * q.p.toNat + q.p.toNat := by
    rw [USize.toNat_add_of_lt (by rw [hm]; lia), hm]
  rw [hq.toNat_toUInt32_add_mul_add (by rw [hc]; lia), hc]

/-- The class offset of the row `(a, b + m)` that `JPoints.Fast.nextOffsets` computes from that of
the row `(a, b)` and the increments of `JPoints.Fast.offsetIncrements` at a word prime within its
bounds. -/
private theorem toNat_nextOffset {q : WordPrime} {H cb S : ℕ} (hq : WordPrimeBounds q H cb S)
    {C : UInt32} {a m : ℕ} {b : ℤ} (hC : C.toNat = classOffset q a b) (ha : a < 2 ^ 32)
    (hm : m < 2 ^ 32) :
    (if (q.base + (a.toUSize % q.p * q.p + q.p) * q.stride + 8 * q.f).toUInt32 ≤
        C + (m.toUSize % q.p * q.stride).toUInt32 then
      C + (m.toUSize % q.p * q.stride).toUInt32 - (q.p * q.stride).toUInt32
    else C + (m.toUSize % q.p * q.stride).toUInt32).toNat = classOffset q a (b + m) := by
  have hE := toNat_classEnd hq a.toUSize
  obtain ⟨hp0, hp, hf, -, hst, hcb, hbase, hS⟩ := hq
  have haU : a.toUSize.toNat = a := USize.toNat_ofNat_of_lt_32 ha
  have hmU : m.toUSize.toNat = m := USize.toNat_ofNat_of_lt_32 hm
  have hB := Int.toNat_emod_lt b hp0
  have hci := Nat.mul_add_lt_mul_of_lt (Nat.mul_add_lt_mul_of_lt (Nat.mod_lt a hp0) le_rfl hB)
    le_rfl (show 8 * q.f.toNat < q.stride.toNat by rw [hst]; lia)
  have hM := Nat.mul_le_mul_right q.stride.toNat (Nat.mod_lt m hp0).le
  have hpX := Nat.mul_le_mul_right q.stride.toNat
    (Nat.le_add_left q.p.toNat (a % q.p.toNat * q.p.toNat))
  have hpst := Nat.mul_le_mul hp (show q.stride.toNat ≤ 8704 by rw [hst]; lia)
  have hD : (m.toUSize % q.p * q.stride).toUInt32.toNat = m % q.p.toNat * q.stride.toNat := by
    rw [USize.toNat_toUInt32_mul_of_lt (by rw [USize.toNat_mod, hmU]; lia), USize.toNat_mod, hmU]
  have hS' : (q.p * q.stride).toUInt32.toNat = q.p.toNat * q.stride.toNat :=
    USize.toNat_toUInt32_mul_of_lt (by lia)
  rw [toNat_ite_le_add (by rw [hC, hD, classOffset]; lia)
      (by rw [hC, hD, hE, haU, hS', classOffset]; lia), hC, hD, hE, haU, hS', classOffset,
    classOffset, ite_add_mul_le_eq (by lia) hB (Nat.mod_lt m hp0), Nat.add_mod_mod,
    Int.toNat_emod_add_mod b m hp0]

/-! ### The offsets of the chunks -/

/-- The offsets `X` of the chunk of the row `(a, b)` that starts at the block `cj`: at the word
prime `q` of the prime `p`, the byte of the word of the phase `(q.f + 8 cj) mod p` in the block of
the class `(a mod p, b mod p)`. -/
def ChunkOffsets (ctx : Ctx) (a : ℕ) (b : ℤ) (cj : ℕ) (X : Array UInt32) : Prop :=
  ∀ k (hk : k < ctx.wps.size), (X[k]!).toNat =
    classOffset ctx.wps[k] a b - 8 * ctx.wps[k].f.toNat +
      8 * ((ctx.wps[k].f.toNat + 8 * cj) % ctx.wps[k].p.toNat)

private theorem chunkOffsets_zero_of_rowOffsets {ctx : Ctx} {a : ℕ} {b : ℤ} {co : Array UInt32}
    (hf : ∀ k (hk : k < ctx.wps.size), ctx.wps[k].f.toNat < ctx.wps[k].p.toNat)
    (hR : RowOffsets ctx a b co) : ChunkOffsets ctx a b 0 co := fun k hk ↦ by
  rw [hR k hk, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (hf k hk), classOffset]
  lia

private theorem getElem!_chunkOffsets (ctx : Ctx) (hK : ctx.wps.size < 2 ^ 32) (co : Array UInt32)
    (hco : ctx.wps.usize ≤ co.usize) (c : USize) {i : ℕ} (hi : i < ctx.wps.size) (k : USize)
    (cw : Array UInt32) (hcw : ctx.wps.usize ≤ cw.usize) :
    (chunkOffsets ctx co hco c k cw hcw).1[i]! = if i < k.toNat then cw[i]! else
      co[i]! + get32 ctx.dph (c * ctx.wps.usize + i.toUSize) := by
  induction k, cw, hcw using chunkOffsets.induct (ctx := ctx) (co := co) (hco := hco) (c := c) with
  | case1 k cw hcw h o ih =>
    rw [chunkOffsets, dite_eq_left h]
    simp only [o] at ih
    dsimp only
    rw [ih, USize.toNat_add_one_of_lt h, Array.getElem!_uset]
    rcases Nat.lt_trichotomy i k.toNat with h1 | rfl | h1
    · simp [h1, Nat.lt_succ_of_lt h1, Nat.ne_of_gt h1]
    · have hk' : k.toNat.toUSize = k := USize.ofNat_toNat
      simp only [lt_self_iff_false, Nat.lt_add_one, ↓reduceIte, hk', Array.uget_eq_getElem!]
    · simp [show ¬i < k.toNat + 1 by lia, show ¬i < k.toNat by lia]
  | case2 k cw hcw h =>
    rw [chunkOffsets, dite_eq_right h]
    have : ctx.wps.size ≤ k.toNat := by
      rw [USize.lt_iff_toNat_lt, Array.toNat_usize_of_lt hK] at h; lia
    simp [show i < k.toNat by lia]

private theorem getElem!_chunkPhases (wps : Array WordPrime) (L nch : ℕ) {c k : ℕ}
    (hk : k < wps.size) (hc : c < nch) :
    (chunkPhases wps L nch)[c * wps.size + k]! =
      (8 * ((wps[k].f.toNat + c * L) % wps[k].p.toNat)).toUInt32 -
        (8 * wps[k].f.toNat).toUInt32 := by
  have hlt : c * wps.size + k < nch * wps.size :=
    (Nat.add_lt_add_left hk _).trans_le ((Nat.succ_mul c _).symm.trans_le
      (Nat.mul_le_mul_right _ hc))
  have hmod : (c * wps.size + k) % wps.size = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have hdiv : (c * wps.size + k) / wps.size = c := Nat.mul_add_div_of_lt hk
  rw [chunkPhases, getElem!_pos _ _ (by simpa using hlt), Array.getElem_map, Array.getElem_range,
    hmod, hdiv, getElem!_pos wps k hk]

/-- The phase delta of the chunk `c` at the word prime `k` read from `JPoints.Fast.chunkPhases`. -/
private theorem get32_chunkPhases (wps : Array WordPrime) (L : ℕ) {nch : ℕ}
    (hw : nch * wps.size < 2 ^ 32) {c : USize} (hc : c.toNat < nch) {k : ℕ} (hk : k < wps.size) :
    get32 (chunkPhases wps L nch) (c * wps.usize + k.toUSize) =
      (8 * ((wps[k].f.toNat + c.toNat * L) % wps[k].p.toNat)).toUInt32 -
        (8 * wps[k].f.toNat).toUInt32 := by
  have h1 := Nat.mul_le_mul_right wps.size (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at h1
  have hK := Array.toNat_usize_of_lt (xs := wps) (by lia)
  have hidx : (c * wps.usize + k.toUSize).toNat = c.toNat * wps.size + k := by
    rw [USize.toNat_mul_add_of_lt (by rw [hK, USize.toNat_ofNat_of_lt_32 (by lia)]; lia), hK,
      USize.toNat_ofNat_of_lt_32 (by lia)]
  have hsz : (chunkPhases wps L nch).size = nch * wps.size := by simp [chunkPhases]
  rw [get32_eq_getElem! _ (by rwa [hsz]) (by rw [hidx, hsz]; lia), hidx,
    getElem!_chunkPhases _ _ _ hk hc]

private theorem toNat_add_sub_toUInt32 {O A B : ℕ} {C : UInt32} (hC : C.toNat = O) (hB : B ≤ O)
    (hA : A < 2 ^ 32) (hB' : B < 2 ^ 32) (h : O - B + A < 2 ^ 32) :
    (C + (A.toUInt32 - B.toUInt32)).toNat = O - B + A := by
  rw [UInt32.toNat_add, UInt32.toNat_sub, hC, Nat.toUInt32_eq, Nat.toUInt32_eq,
    UInt32.toNat_ofNat_of_lt' hA, UInt32.toNat_ofNat_of_lt' hB']
  lia

/-- The class block of a class offset lies in the table of a word prime within its bounds. -/
private theorem classOffset_add_stride_le {q : WordPrime} {H cb S : ℕ}
    (hq : WordPrimeBounds q H cb S) (a : ℕ) (b : ℤ) :
    8 * q.f.toNat ≤ classOffset q a b ∧
      classOffset q a b - 8 * q.f.toNat + q.stride.toNat ≤ S := by
  have hci := Nat.mul_add_lt_mul_of_lt (Nat.mod_lt a hq.p_pos) le_rfl (Int.toNat_emod_lt b hq.p_pos)
  have h := Nat.mul_le_mul_right q.stride.toNat (Nat.succ_le_of_lt hci)
  rw [classOffset]
  constructor <;> lia [hq.base_le]

/- The residue modulo `p` of the bit `kk` of the word `(t mod p + w) mod p + j` of a table of
the word primes is that of the bit `kk` of the word `t + w + j`. -/
private theorem mod_read_index {p : ℕ} (hp : 0 < p) (t : ℤ) (w j kk : ℕ) :
    (64 * (((t % p).toNat + w) % p + j) + kk) % p = ((64 * (t + w + j) + kk) % p).toNat := by
  have h1 : (((t % p).toNat : ℕ) : ℤ) = t % p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by lia))
  suffices h : (((64 * (((t % p).toNat + w) % p + j) + kk) % p : ℕ) : ℤ) =
      (64 * (t + w + j) + kk) % p by
    rw [← Int.toNat_natCast (_ % p), h]
  push_cast [h1]
  exact (((((Int.mod_modEq _ _).trans ((Int.mod_modEq t p).add_right _)).add_right j).mul_left
    64).add_right kk)

/-- The class of the word prime `d` at the bit `kk` of the word `(f + 8 cj) mod p + 8 (j - cj) + i`
of the class block of `(a mod p, b mod p)`, `f = -⌈H / 64⌉ mod p`, is that of the triple
`(a, b, 64 (8 j + i) + kk - 64 ⌈H / 64⌉)`. -/
private theorem classAdmits_eq_admits (d : PrimeData) (hp0 : 0 < d.p) (a : ℕ) (b : ℤ) (H : ℕ)
    {cj j : ℕ} (hcj : cj ≤ j) (i kk : ℕ) :
    d.classAdmits ((a % d.p * d.p + (b % d.p).toNat) / d.p)
      ((a % d.p * d.p + (b % d.p).toNat) % d.p)
      ((64 * ((((-(((H + 63) / 64 : ℕ) : ℤ)) % (d.p : ℤ)).toNat + 8 * cj) % d.p +
        (8 * (j - cj) + i)) + kk) % d.p) =
      d.admits a b ((64 * (8 * j + i) + kk : ℕ) - (64 * ((H + 63) / 64) : ℕ)) := by
  have hB := Int.toNat_emod_lt b hp0
  rw [Nat.mul_add_div_of_lt hB, Nat.mul_add_mod_of_lt hB, mod_read_index hp0,
    PrimeData.admits, Int.toNat_natCast_emod]
  congr 3
  push_cast
  lia

section Context

variable {cs : List ℤ} {deg H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning}

/-! ### The word primes of the context -/

private theorem sum_blocksSize_lt {L : ℕ} (hL : L ≤ 1024) :
    ((wordChoice cs deg H tu).2.1.map fun d ↦ blocksSize d.p L).sum < 2 ^ 31 := by
  refine (List.sum_le_length_nsmul _ 32298280 fun x hx ↦ ?_).trans_lt ?_
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    exact blocksSize_le (eq_primeData_of_mem_wordChoice_fst
      (mem_wordChoice_fst_of_mem_snd_fst hd)).2.1 hL
  · rw [List.length_map]
    change (wordChoice cs deg H tu).2.1.length * 32298280 < 2 ^ 31
    lia [length_wordChoice_snd_fst_le cs deg H tu]

private theorem toNat_cb_mkCtx : (mkCtx cs deg H rows all W tu).cb.toNat =
    chunkBlocks ((H / 64 + (H + 63) / 64 + 1 + 7) / 8) (tu.chunk.getD 256) :=
  USize.toNat_ofNat_of_lt_32 (Nat.lt_of_le_of_lt (chunkBlocks_le _ _) (by decide))

theorem toNat_cb_mkCtx_pos : 0 < (mkCtx cs deg H rows all W tu).cb.toNat := by
  rw [toNat_cb_mkCtx]; exact chunkBlocks_pos _ _

theorem toNat_cb_mkCtx_le : (mkCtx cs deg H rows all W tu).cb.toNat ≤ 128 := by
  rw [toNat_cb_mkCtx]; exact chunkBlocks_le _ _

variable (cs deg H rows all W tu) in
private theorem sum_blocksSize_cb_mkCtx_lt :
    ((wordChoice cs deg H tu).2.1.map
      fun d ↦ blocksSize d.p (8 * (mkCtx cs deg H rows all W tu).cb.toNat)).sum < 2 ^ 31 :=
  sum_blocksSize_lt (by lia [toNat_cb_mkCtx_le (cs := cs) (deg := deg) (H := H) (rows := rows)
    (all := all) (W := W) (tu := tu)])

private theorem tab_mkCtx : (mkCtx cs deg H rows all W tu).tab =
    longTable (wordChoice cs deg H tu).2.1 (8 * (mkCtx cs deg H rows all W tu).cb.toNat) := by
  rw [toNat_cb_mkCtx]; rfl

theorem toNat_nb_mkCtx (hH : H ≤ 2 ^ 26) :
    (mkCtx cs deg H rows all W tu).nb.toNat = (H / 64 + (H + 63) / 64 + 1 + 7) / 8 :=
  USize.toNat_ofNat_of_lt_32 (by lia)

theorem size_wps_mkCtx :
    (mkCtx cs deg H rows all W tu).wps.size = (wordChoice cs deg H tu).2.1.length :=
  size_wordPrimes _ _ _ _

theorem size_wps_mkCtx_le : (mkCtx cs deg H rows all W tu).wps.size ≤ 53 := by
  rw [size_wps_mkCtx]; exact length_wordChoice_snd_fst_le cs deg H tu

private theorem getElem_wps_mkCtx {k : ℕ} (hk : k < (mkCtx cs deg H rows all W tu).wps.size) :
    (mkCtx cs deg H rows all W tu).wps[k] = wordPrime ((wordChoice cs deg H tu).2.1[k]'
      (hk.trans_eq size_wps_mkCtx))
      (8 * (mkCtx cs deg H rows all W tu).cb.toNat)
      (((wordChoice cs deg H tu).2.1.take k).map
        fun d ↦ blocksSize d.p (8 * (mkCtx cs deg H rows all W tu).cb.toNat)).sum
      (-(((H + 63) / 64 : ℕ) : ℤ)) H := by
  rw [toNat_cb_mkCtx]
  exact getElem_wordPrimes hk

private theorem size_tab_mkCtx : (mkCtx cs deg H rows all W tu).tab.size =
    ((wordChoice cs deg H tu).2.1.map
      fun d ↦ blocksSize d.p (8 * (mkCtx cs deg H rows all W tu).cb.toNat)).sum := by
  rw [toNat_cb_mkCtx]
  exact size_longTable ((sum_blocksSize_lt (by lia [chunkBlocks_le
    ((H / 64 + (H + 63) / 64 + 1 + 7) / 8) (tu.chunk.getD 256)])).trans (by decide)).le

private theorem size_tab_mkCtx_lt : (mkCtx cs deg H rows all W tu).tab.size < 2 ^ 31 :=
  size_tab_mkCtx.trans_lt (sum_blocksSize_cb_mkCtx_lt ..)

theorem wordPrimeBounds_mkCtx {k : ℕ} (hk : k < (mkCtx cs deg H rows all W tu).wps.size) :
    WordPrimeBounds (mkCtx cs deg H rows all W tu).wps[k] H
      (mkCtx cs deg H rows all W tu).cb.toNat (mkCtx cs deg H rows all W tu).tab.size := by
  have hk' := hk.trans_eq size_wps_mkCtx
  obtain ⟨hmem, hp, -⟩ :=
    eq_primeData_of_mem_wordChoice_fst (mem_wordChoice_fst_of_mem_snd_fst (List.getElem_mem hk'))
  rw [getElem_wps_mkCtx hk, size_tab_mkCtx]
  exact wordPrimeBounds_wordPrime (pos_of_mem_oddPrimes hmem) hp toNat_cb_mkCtx_le
    (List.sum_take_map_add_le _ _ hk') (sum_blocksSize_cb_mkCtx_lt ..) _ _

/-- The fields of the word prime `k` of the context as numbers. -/
private theorem fields_wps_mkCtx {k : ℕ} (hk : k < (mkCtx cs deg H rows all W tu).wps.size) :
    (mkCtx cs deg H rows all W tu).wps[k].p.toNat =
        ((wordChoice cs deg H tu).2.1[k]'(hk.trans_eq size_wps_mkCtx)).p ∧
      (mkCtx cs deg H rows all W tu).wps[k].f.toNat = ((-(((H + 63) / 64 : ℕ) : ℤ)) %
        (((wordChoice cs deg H tu).2.1[k]'(hk.trans_eq size_wps_mkCtx)).p : ℤ)).toNat ∧
      (mkCtx cs deg H rows all W tu).wps[k].base.toNat =
        (((wordChoice cs deg H tu).2.1.take k).map
          fun d ↦ blocksSize d.p (8 * (mkCtx cs deg H rows all W tu).cb.toNat)).sum ∧
      (mkCtx cs deg H rows all W tu).wps[k].stride.toNat =
        8 * (((wordChoice cs deg H tu).2.1[k]'(hk.trans_eq size_wps_mkCtx)).p +
          8 * (mkCtx cs deg H rows all W tu).cb.toNat) := by
  have hk' := hk.trans_eq size_wps_mkCtx
  obtain ⟨hmem, hp, -⟩ :=
    eq_primeData_of_mem_wordChoice_fst (mem_wordChoice_fst_of_mem_snd_fst (List.getElem_mem hk'))
  have hp0 := pos_of_mem_oddPrimes hmem
  have hcb : (mkCtx cs deg H rows all W tu).cb.toNat ≤ 128 := toNat_cb_mkCtx_le
  have hS := sum_blocksSize_cb_mkCtx_lt cs deg H rows all W tu
  have hle := List.sum_take_map_add_le _ (fun d ↦ blocksSize d.p (8 *
    (mkCtx cs deg H rows all W tu).cb.toNat)) hk'
  rw [getElem_wps_mkCtx hk]
  exact ⟨toNat_wordPrime_p (by lia), toNat_wordPrime_f hp0 (by lia),
    USize.toNat_ofNat_of_lt_32 (by lia), USize.toNat_ofNat_of_lt_32 (by lia)⟩

/-! ### The class offsets of the rows of the context -/

/-- `JPoints.Fast.rowOffsets` computes the class offsets of the row. -/
theorem rowOffsets_mkCtx (hH : H ≤ maxSearchHeight) {a : ℕ} (ha : a ≤ H) {b : ℤ} (hb : |b| ≤ H)
    (co : Array UInt32) (hco : (mkCtx cs deg H rows all W tu).wps.usize ≤ co.usize) :
    RowOffsets (mkCtx cs deg H rows all W tu) a b
      (rowOffsets (mkCtx cs deg H rows all W tu).wps a.toUSize (b + H).toNat.toUSize 0 co
        hco).1 := by
  intro k hk
  have hH' : H ≤ 2 ^ 26 := hH.trans maxSearchHeight_le_two_pow_26
  have hq := wordPrimeBounds_mkCtx hk
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hbh : (b + H).toNat.toUSize.toNat = (b + H).toNat := USize.toNat_ofNat_of_lt_32 (by lia)
  have hl := length_wordChoice_snd_fst_le cs deg H tu
  rw [getElem!_rowOffsets _ (by rw [size_wps_mkCtx]; lia) _ _ hk, ite_eq_right (by simp),
    toNat_rowOffset hq _ (by rw [hbh]; lia), hbh, hq.hp_eq,
    Int.toNat_add_sub_mod_mod b hq.p_pos (by lia),
    USize.toNat_ofNat_of_lt_32 (by lia : a < 2 ^ 32)]
  rfl

/-- The entries of the increments of `JPoints.Fast.offsetIncrements` read by `JPoints.Fast.get32`
at a word prime of the context. -/
private theorem get32_offsetIncrements (aU mU : USize) (aux : Array UInt32)
    (haux : 3 * (mkCtx cs deg H rows all W tu).wps.size ≤ aux.size) (haux' : aux.size < 2 ^ 32)
    {k : ℕ} (hk : k < (mkCtx cs deg H rows all W tu).wps.size) (r : ℕ) (hr : r < 3) :
    get32 (offsetIncrements (mkCtx cs deg H rows all W tu).wps aU mU 0 aux)
      (3 * k.toUSize + OfNat.ofNat r) =
      (offsetIncrements (mkCtx cs deg H rows all W tu).wps aU mU 0 aux)[3 * k + r]! := by
  have hl := length_wordChoice_snd_fst_le cs deg H tu
  have hK := size_wps_mkCtx (cs := cs) (deg := deg) (H := H) (rows := rows) (all := all) (W := W)
    (tu := tu)
  have h3 : (3 * k.toUSize).toNat = 3 * k := by
    rw [USize.toNat_ofNat_mul_of_lt (by rw [USize.toNat_ofNat_of_lt_32 (by lia)]; lia),
      USize.toNat_ofNat_of_lt_32 (by lia)]
  rw [get32_eq_getElem! _ (by rwa [size_offsetIncrements])
    (by rw [USize.toNat_add_ofNat_of_lt (by lia), h3, size_offsetIncrements]; lia),
    USize.toNat_add_ofNat_of_lt (by lia), h3]

/-- `JPoints.Fast.nextOffsets`, with the increments of the step `m`, moves the class offsets of
the row `(a, b)` to those of the row `(a, b + m)`, for an array of increments of fewer than
`2 ^ 32` entries, which `JPoints.Fast.get32` reads. -/
theorem nextOffsets_mkCtx (hH : H ≤ maxSearchHeight) {a : ℕ} (ha : a ≤ H) {m : ℕ} (hm : m ≤ H)
    (aux : Array UInt32) (haux : 3 * (mkCtx cs deg H rows all W tu).wps.size ≤ aux.size)
    (haux' : aux.size < 2 ^ 32) {b : ℤ}
    (co : Array UInt32) (hco : (mkCtx cs deg H rows all W tu).wps.usize ≤ co.usize)
    (hR : RowOffsets (mkCtx cs deg H rows all W tu) a b co) :
    RowOffsets (mkCtx cs deg H rows all W tu) a (b + m)
      (nextOffsets (mkCtx cs deg H rows all W tu).wps
        (offsetIncrements (mkCtx cs deg H rows all W tu).wps a.toUSize m.toUSize 0 aux) 0 co
          hco).1 := by
  intro k hk
  have hH' : H ≤ 2 ^ 26 := hH.trans maxSearchHeight_le_two_pow_26
  have hq := wordPrimeBounds_mkCtx hk
  have hl := length_wordChoice_snd_fst_le cs deg H tu
  have hK : (mkCtx cs deg H rows all W tu).wps.size < 2 ^ 32 := by rw [size_wps_mkCtx]; lia
  obtain ⟨hd, he, hs⟩ := getElem!_offsetIncrements _ hK a.toUSize m.toUSize hk 0 (Nat.zero_le _)
    aux haux
  have g0 := get32_offsetIncrements a.toUSize m.toUSize aux haux haux' hk 0 (by decide)
  have g1 := get32_offsetIncrements a.toUSize m.toUSize aux haux haux' hk 1 (by decide)
  have g2 := get32_offsetIncrements a.toUSize m.toUSize aux haux haux' hk 2 (by decide)
  simp only [Nat.add_zero, show (OfNat.ofNat 0 : USize) = 0 from rfl, USize.add_zero] at g0
  rw [getElem!_nextOffsets _ hK _ hk, USize.toNat_zero, ite_eq_right (Nat.not_lt_zero _), g0, g1,
    g2, hd, he, hs]
  exact toNat_nextOffset hq (hR k hk) (by lia) (by lia)

/-! ### The offsets of the chunks of the context -/

private theorem dph_mkCtx :
    (mkCtx cs deg H rows all W tu).dph = chunkPhases (mkCtx cs deg H rows all W tu).wps
      (8 * (mkCtx cs deg H rows all W tu).cb.toNat)
      (((H / 64 + (H + 63) / 64 + 1 + 7) / 8 + (mkCtx cs deg H rows all W tu).cb.toNat - 1) /
        (mkCtx cs deg H rows all W tu).cb.toNat) := by
  rw [toNat_cb_mkCtx]
  rfl

/-- `JPoints.Fast.chunkOffsets` computes the offsets of the chunk `c` of a row from its class
offsets. -/
theorem chunkOffsets_mkCtx (hH : H ≤ 2 ^ 26) {a : ℕ} {b : ℤ} {co : Array UInt32}
    (hco : (mkCtx cs deg H rows all W tu).wps.usize ≤ co.usize)
    (hR : RowOffsets (mkCtx cs deg H rows all W tu) a b co) {c : USize}
    (hc : c.toNat * (mkCtx cs deg H rows all W tu).cb.toNat <
      (mkCtx cs deg H rows all W tu).nb.toNat)
    (cw : Array UInt32) (hcw : (mkCtx cs deg H rows all W tu).wps.usize ≤ cw.usize) :
    ChunkOffsets (mkCtx cs deg H rows all W tu) a b
      (c.toNat * (mkCtx cs deg H rows all W tu).cb.toNat)
      (chunkOffsets (mkCtx cs deg H rows all W tu) co hco c 0 cw hcw).1 := by
  intro k hk
  have hK := size_wps_mkCtx_le (cs := cs) (deg := deg) (H := H) (rows := rows) (all := all)
    (W := W) (tu := tu)
  have hq := wordPrimeBounds_mkCtx hk
  have hb := classOffset_add_stride_le hq a b
  rw [toNat_nb_mkCtx hH] at hc
  have hn := Nat.lt_add_sub_one_div_of_mul_lt toNat_cb_mkCtx_pos hc
  have hcb : (mkCtx cs deg H rows all W tu).cb.toNat ≤ 128 := toNat_cb_mkCtx_le
  have hnl := Nat.mul_le_mul (Nat.div_le_self ((H / 64 + (H + 63) / 64 + 1 + 7) / 8 +
    (mkCtx cs deg H rows all W tu).cb.toNat - 1) (mkCtx cs deg H rows all W tu).cb.toNat) hK
  have hφ := Nat.mod_lt ((mkCtx cs deg H rows all W tu).wps[k].f.toNat +
    c.toNat * (8 * (mkCtx cs deg H rows all W tu).cb.toNat)) hq.p_pos
  rw [getElem!_chunkOffsets _ (by lia) _ _ _ hk, USize.toNat_zero, ite_eq_right (Nat.not_lt_zero _),
    dph_mkCtx, get32_chunkPhases _ _ (by lia) hn hk,
    toNat_add_sub_toUInt32 (hR k hk) hb.1 (by lia [hq.p_le]) (by lia [hq.p_le, hq.f_lt])
      (by lia [hq.stride_eq, hq.S_lt]),
    Nat.mul_left_comm c.toNat 8]

/-- The offsets of the first chunk of a row of the context are its class offsets. -/
theorem chunkOffsets_zero_mkCtx {a : ℕ} {b : ℤ} {X : Array UInt32}
    (hX : RowOffsets (mkCtx cs deg H rows all W tu) a b X) :
    ChunkOffsets (mkCtx cs deg H rows all W tu) a b 0 X :=
  chunkOffsets_zero_of_rowOffsets (fun _ hk ↦ (wordPrimeBounds_mkCtx hk).f_lt) hX

/-- The bit that the word prime `k` of the context reads for the bit position `64 (8 j + i) + kk`
of the chunk that starts at the block `cj` is that of the class of the triple of the position. -/
private theorem getLsbD_getElem!_tab_mkCtx {k : ℕ}
    (hk : k < (mkCtx cs deg H rows all W tu).wps.size) {a : ℕ} {b : ℤ} {cj o : ℕ}
    (ho : o = classOffset (mkCtx cs deg H rows all W tu).wps[k] a b -
      8 * (mkCtx cs deg H rows all W tu).wps[k].f.toNat +
        8 * (((mkCtx cs deg H rows all W tu).wps[k].f.toNat + 8 * cj) %
          (mkCtx cs deg H rows all W tu).wps[k].p.toNat))
    {j : ℕ} (hcj : cj ≤ j) (hj : j < cj + (mkCtx cs deg H rows all W tu).cb.toNat) {i : ℕ}
    (hi : i < 8) {kk : ℕ} (hkk : kk < 64) :
    ((mkCtx cs deg H rows all W tu).tab[o + 64 * (j - cj) + 8 * i + kk / 8]!).toBitVec.getLsbD
        (kk % 8) = ((wordChoice cs deg H tu).2.1[k]'(hk.trans_eq size_wps_mkCtx)).admits a b
          ((64 * (8 * j + i) + kk : ℕ) - (64 * ((H + 63) / 64) : ℕ)) := by
  have hk' := hk.trans_eq size_wps_mkCtx
  obtain ⟨hmem, hp, -⟩ :=
    eq_primeData_of_mem_wordChoice_fst (mem_wordChoice_fst_of_mem_snd_fst (List.getElem_mem hk'))
  have hp0 := pos_of_mem_oddPrimes hmem
  have hS := sum_blocksSize_cb_mkCtx_lt cs deg H rows all W tu
  obtain ⟨hpe, hfe, hbe, hse⟩ := fields_wps_mkCtx hk
  rw [classOffset, hpe, hfe, hbe, hse] at ho
  set L := 8 * (mkCtx cs deg H rows all W tu).cb.toNat
  set p := (wordChoice cs deg H tu).2.1[k].p
  have hφ := Nat.mod_lt (((-(((H + 63) / 64 : ℕ) : ℤ)) % (p : ℤ)).toNat + 8 * cj) hp0
  rw [tab_mkCtx, show o + 64 * (j - cj) + 8 * i + kk / 8 =
      (((wordChoice cs deg H tu).2.1.take k).map fun d ↦ blocksSize d.p L).sum +
        (a % p * p + (b % p).toNat) * (8 * (p + L)) + 8 * ((((-(((H + 63) / 64 : ℕ) : ℤ)) %
          (p : ℤ)).toNat + 8 * cj) % p + (8 * (j - cj) + i)) + kk / 8 by rw [ho]; lia,
    getLsbD_getElem!_longTable (by lia) hk' (by lia)
      (Nat.mul_add_lt_mul_of_lt (Nat.mod_lt a hp0) le_rfl (Int.toNat_emod_lt b hp0)) (by lia) hkk,
    classAdmits_eq_admits _ hp0 a b H hcj]

/-- The reads of the word primes of the context at the offsets of a chunk. -/
theorem blockSieve_mkCtx {a : ℕ} {b : ℤ} {cj : ℕ} {X : Array UInt32}
    (hX : ChunkOffsets (mkCtx cs deg H rows all W tu) a b cj X) :
    BlockSieve (mkCtx cs deg H rows all W tu) X cj
      (min (cj + (mkCtx cs deg H rows all W tu).cb.toNat) (mkCtx cs deg H rows all W tu).nb.toNat)
      (fun k n ↦ ((wordChoice cs deg H tu).2.1.take k).all
        fun d ↦ d.admits a b ((n : ℤ) - (64 * ((H + 63) / 64) : ℕ))) := by
  have hl := length_wordChoice_snd_fst_le cs deg H tu
  have ht := size_tab_mkCtx_lt (cs := cs) (deg := deg) (H := H) (rows := rows) (all := all)
    (W := W) (tu := tu)
  refine ⟨by rw [size_wps_mkCtx]; lia, by lia, fun k hk j hcj hj ↦ ?_,
    fun k hk j hcj hj i hi kk hkk ↦ ?_, fun n ↦ rfl⟩
  · have hq := wordPrimeBounds_mkCtx hk
    have hb := classOffset_add_stride_le hq a b
    rw [hX k hk]
    lia [Nat.mod_lt ((mkCtx cs deg H rows all W tu).wps[k].f.toNat + 8 * cj) hq.p_pos,
      hq.stride_eq]
  · have hk' := hk.trans_eq size_wps_mkCtx
    rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true,
      getLsbD_getElem!_tab_mkCtx hk (hX k hk) hcj (by lia) hi hkk]

end Context

end JPoints.Fast

end
