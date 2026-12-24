/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Proof.FastRows

import JPoints.Mathlib.Data.List.Basic
import JPoints.Proof.BruteForce
import JPoints.Proof.Constants
import JPoints.Proof.FastConic
import JPoints.Proof.FastSound
import JPoints.Proof.Order

/-!
# The fast search finds the points of the brute force

`JPoints.Fast.fastPointsWith tu cs H all W` is `JPoints.bruteForce cs H all W`, for every tuning
`tu` (`JPoints.Fast.fastPointsWith_eq_bruteForce`), and `JPoints.Fast.fastFirstWith tu cs H all W`
is its first point (`JPoints.Fast.fastFirstWith_eq_head?`). The search lists the points over the
triples on the conic by the conic pass (`JPoints.Fast.toList_conicPass_false`), as the brute force
does, and then those of the rows `(a, b)` off the conic in lexicographic order, and every triple
that it leaves out carries no point. The rows of the first coordinate `a` are those of `b` a
multiple of the step of `a` (`JPoints.Fast.rowStep_dvd_of_hasPointOver`), for `a = 0` those with
`b > 0`, from the first row of `JPoints.Fast.firstRow` (`JPoints.Fast.map_range_of_firstRow_eq`),
and only the squares `a` for a quintic with `f₅ = ±1` (`JPoints.Fast.isSquare_of_hasPointOver`).
The sieve of a row lists the points over the third coordinates that it keeps
(`JPoints.Fast.row_toList`), which are all those over which a point lies
(`JPoints.Fast.rowAdmits_of_hasPointOver`, `JPoints.Fast.survivorTest_of_hasPointOver`), when the
first entries of its array `co` are the class offsets of the row: `JPoints.Fast.rowOffsets`
computes them for the first row of each `a` (`JPoints.Fast.rowOffsets_mkCtx`), the sieve keeps them
(`JPoints.Fast.rowOffsets_row`) and `JPoints.Fast.nextOffsets` moves them to the next row
(`JPoints.Fast.nextOffsets_mkCtx`). Each difference is closed by `List.flatMap_filter_of_ne` or,
for a row, `JPoints.Fast.pushFlatMap_filter_eq_pushFlatMap_filter_of_ne`. With its early exits the
search stops after the first triple on the conic over which a point lies
(`JPoints.Fast.head?_conicPass_true`), and, when there is none, at the first point of the first row
that has one (`JPoints.Fast.head?_rowsFirst`, `JPoints.Fast.head?_mainFirst`): the sieve of that
row stops as soon as it has a point (`JPoints.Fast.row` with `first` set), which leaves the first
point of the row (`JPoints.Fast.head?_pushFlatMap`), and every step until then only appends, so
that it has the first point of the full search.

## Main statements

* `JPoints.Fast.fastPointsWith_eq_bruteForce`, `JPoints.Fast.fastPoints_eq_bruteForce`: for every
  input and every tuning, without hypotheses, the fast search lists the points of the brute force,
  in the same order.
* `JPoints.Fast.fastFirstWith_eq_head?`, `JPoints.Fast.fastFirst_eq_head?`: for every input and
  every tuning, without hypotheses, with its early exits it finds the first point of the brute
  force.
* `JPoints.Fast.nodup_fastPoints`, `JPoints.Fast.mem_fastPoints_iff`: it lists each point once,
  and, for a curve of at most seven coefficients and of degree at least `5` whose polynomial is
  squarefree, exactly the points.
* `JPoints.Fast.toList_search`, `JPoints.Fast.searchFirst_eq_head?`: the search and the search for
  the first point, for at most seven coefficients, the degree at least `5` and
  `H ≤ JPoints.maxSearchHeight`.

## Implementation notes

The triples of the brute force off the conic are grouped by rows, `(a, b, c)` with
`c ∈ JPoints.Fast.rowThirds H a b` (`JPoints.Fast.flatMap_filter_boxTriples`); the second
coordinates that the loop over the rows takes are an arithmetic progression, the multiples of the
step in `[-H, H]` (`JPoints.filter_intRange_dvd`, `JPoints.filter_intRange_dvd_pos`). The index
`b + H` of a row, a `USize`, follows the rows exactly, as the cast of `ℕ` to `USize` is additive.
The increments of the class offsets of the rows of `a` are those of its step, which is at most `H`
when `a` has two rows or more. The array `aux` that holds them keeps its `3 K` entries for the `K`
word primes, fewer than `2 ^ 32` (`JPoints.Fast.size_offsetIncrements`,
`JPoints.Fast.size_rowArrays_snd_snd`, `JPoints.Fast.size_rowArrays_snd_snd_lt`), facts that the
fold of the main pass carries along (`List.foldl_eq_append_flatMap`).
-/

@[expose] public section

namespace JPoints.Fast

/-! ### The triples off the conic, by rows -/

/-- The first coordinates of the search for a quintic with `f₅ = ±1` are the squares in `[0, H]`,
in increasing order. -/
private theorem mainAs_true (H : ℕ) :
    mainAs H true = (List.range (H + 1)).filter fun a ↦ IsSquare a := by
  refine (List.pairwise_map.2 (List.pairwise_lt_range.imp fun h ↦ Nat.mul_self_lt_mul_self h)
    ).eq_of_mem_iff (List.pairwise_lt_range.filter _) fun a ↦ ?_
  simp only [List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨k, hk, ha⟩ ↦ ⟨?_, k, ha.symm⟩, fun ⟨ha, r, hr⟩ ↦ ⟨r, ?_, hr.symm⟩⟩
  · lia [Nat.le_sqrt.1 (Nat.lt_succ_iff.1 hk)]
  · exact Nat.lt_succ_iff.2 (Nat.le_sqrt.2 (by lia))

/-- The third coordinates `c` of the triples `(a, b, c)` of `JPoints.BruteForce.boxTriples H` off
the conic `b² = 4ac`, in increasing order: the row `(a, b)` of the search off the conic. -/
def rowThirds (H a : ℕ) (b : ℤ) : List ℤ :=
  (intRange H).filter fun c ↦ (b * b != 4 * a * c) &&
    (Int.gcd a (Int.gcd b c) == 1 && (0 < (a : ℤ) || (a : ℤ) == 0 && (0 < b || b == 0 && 0 < c)))

/-- The triples of the brute force off the conic, row by row. -/
theorem flatMap_filter_boxTriples {β : Type*} (H : ℕ) (f : ℤ × ℤ × ℤ → List β) :
    ((BruteForce.boxTriples H).filter fun (a, b, c) ↦ b * b != 4 * a * c).flatMap f =
      (List.range (H + 1)).flatMap fun a ↦ (intRange H).flatMap fun b ↦
        (rowThirds H a b).flatMap fun c ↦ f (a, b, c) := by
  simp only [BruteForce.boxTriples, List.filter_filter, List.filter_flatMap, List.flatMap_assoc,
    List.filter_map, List.flatMap_map, rowThirds]
  rfl

/-! ### The arrays of the rows -/

theorem size_rowArrays_snd_snd (ctx : Ctx) : (rowArrays ctx).2.2.size = 3 * ctx.wps.size := by
  simp only [rowArrays]
  split <;> simp

theorem size_rowArrays_snd_snd_lt {cs : List ℤ} {deg H rows : ℕ} {all : Bool} {W : Option ℕ}
    {tu : Tuning} : (rowArrays (mkCtx cs deg H rows all W tu)).2.2.size < 2 ^ 32 :=
  (size_rowArrays_snd_snd _).trans_lt <|
    (Nat.mul_le_mul_left 3 size_wps_mkCtx_le).trans_lt (by decide)

/-! ### The first rows -/

private theorem toNat_add_of_firstRow_eq {H a m : ℕ} {b : ℤ} {bh n : ℕ}
    (hf : firstRow H a m = (b, bh, n)) : (b + H).toNat = bh := by
  rw [firstRow] at hf
  split_ifs at hf <;> simp only [Prod.mk.injEq] at hf <;> lia [Nat.div_mul_le_self H m]

private theorem le_of_firstRow_eq {H a m : ℕ} (hm : 0 < m) {b : ℤ} {bh n : ℕ}
    (hf : firstRow H a m = (b, bh, n)) (hn : 2 ≤ n) : m ≤ H := by
  rw [firstRow] at hf
  split_ifs at hf <;> simp only [Prod.mk.injEq] at hf <;> exact (Nat.one_le_div_iff hm).1 (by lia)

/-- The rows of the first coordinate `a` with the step `m > 0` from the first row of
`JPoints.Fast.firstRow`: the multiples of `m` in `[-H, H]`, for `a = 0` the positive ones, in
increasing order. -/
theorem map_range_of_firstRow_eq {H a m : ℕ} (hm : 0 < m) {b : ℤ} {bh n : ℕ}
    (hf : firstRow H a m = (b, bh, n)) :
    (List.range n).map (fun i : ℕ ↦ b + i * m) =
      (intRange H).filter fun b ↦ (m : ℤ) ∣ b ∧ (0 < a ∨ 0 < b) := by
  rw [firstRow] at hf
  split_ifs at hf with ha <;> simp only [Prod.mk.injEq] at hf <;> obtain ⟨rfl, -, rfl⟩ := hf
  · simp only [ha, lt_self_iff_false, false_or]
    rw [filter_intRange_dvd_pos hm]
    exact List.map_congr_left fun i _ ↦ by ring
  · simp only [Nat.pos_of_ne_zero ha, true_or, and_true]
    rw [filter_intRange_dvd hm, intRange, List.map_map]
    exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, Nat.cast_mul]; ring

/-! ### The rows -/

private theorem rowThirds_pred_of_survivorTest {ctx : Ctx} {a : ℕ} {b c : ℤ}
    (hab : 0 < a ∨ 0 < b) (h : survivorTest ctx a b c = true) :
    ((b * b != 4 * a * c) && (Int.gcd a (Int.gcd b c) == 1 &&
      (0 < (a : ℤ) || (a : ℤ) == 0 && (0 < b || b == 0 && 0 < c)))) = true := by
  have h1 := bne_of_survivorTest h
  have h2 := gcd_gcd_eq_one_of_survivorTest h
  rcases hab with hab | hab
  · simp [h1, h2, hab]
  · simp [h1, h2, hab]
    lia

/-- The sieve of a row `(a, b)` with `a > 0` or `b > 0` lists the points over the triples of the
row off the conic, all of them or, with `first` set, as long as `out` is empty, when the first
entries of `co` are the class offsets of the row: the bits that it drops are those of triples over
which no point lies. -/
private theorem toList_row_eq_pushFlatMap_rowThirds {cs : List ℤ} (h7 : cs.length ≤ 7)
    (h5 : 5 ≤ degree cs) {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning}
    (hH : H ≤ maxSearchHeight) (first : Bool) {a : ℕ} (ha : a ≤ H) {b : ℤ} (hb : |b| ≤ H)
    (hab : 0 < a ∨ 0 < b) (out : Array Point)
    (co cw : { co : Array UInt32 // (mkCtx cs (degree cs) H rows all W tu).wps.usize ≤ co.usize })
    (hR : RowOffsets (mkCtx cs (degree cs) H rows all W tu) a b co.val) :
    (row (mkCtx cs (degree cs) H rows all W tu) first a a.toUSize b (b + H).toNat.toUSize out co
        cw).1.toList =
      pushFlatMap first out.toList (rowThirds H a b) (exactPoints cs H all W a b ·) := by
  have hH' : H ≤ 2 ^ 26 := hH.trans maxSearchHeight_le_two_pow_26
  obtain ⟨bit, hbit, hrow⟩ := row_toList hH first ha hb out co cw hR
  rw [hrow]
  refine pushFlatMap_filter_eq_pushFlatMap_filter_of_ne
    (fun c _ h ↦ rowThirds_pred_of_survivorTest hab (Bool.and_eq_true_iff.1 h).2)
    (fun c hc hq hne ↦ ?_) first out.toList
  simp only [Bool.and_eq_true] at hq
  have hp := hasPointOver_of_exactPoints_ne_nil hne
  have hg : Int.gcd a (Int.gcd b c) = 1 := by simpa using hq.2.1
  simp only [Bool.and_eq_true]
  exact ⟨hbit c (mem_intRange_iff.1 hc) (rowAdmits_of_hasPointOver h7 h5 (ha.trans hH')
    (hb.trans (mod_cast hH')) hg hp), survivorTest_of_hasPointOver h7 h5 hq.1 hg hp⟩

private theorem toUSize_toNat_add {b : ℤ} {H : ℕ} (hb : 0 ≤ b + H) (m : ℕ) :
    (b + H).toNat.toUSize + m.toUSize = (b + m + H).toNat.toUSize := by
  rw [Nat.toUSize_eq, Nat.toUSize_eq, Nat.toUSize_eq, ← USize.ofNat_add]
  congr 1
  lia

private theorem map_range_succ_add_mul (b m : ℤ) (n : ℕ) :
    (List.range (n + 1)).map (fun i : ℕ ↦ b + i * m) =
      b :: (List.range n).map fun i : ℕ ↦ b + m + i * m := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.cast_zero, zero_mul, add_zero, Function.comp_def, Nat.cast_succ]
  exact congr(b :: $(List.map_congr_left fun i _ ↦ by ring))

/-- The loop over the `n` rows `(a, b + i m)` lists the points over their triples off the conic,
row by row, when the first entries of `co` are the class offsets of the first row: the class
offsets of each next row are those that `JPoints.Fast.nextOffsets` computes, by the increments of
the step `m`, which is at most `H` when there are two rows or more. -/
private theorem toList_rowsLoop {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs)
    {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning} (hH : H ≤ maxSearchHeight) {a : ℕ}
    (ha : a ≤ H) {m : ℕ} {aux : Array UInt32}
    (haux : 3 * (mkCtx cs (degree cs) H rows all W tu).wps.size ≤ aux.size)
    (haux' : aux.size < 2 ^ 32) {n : ℕ} (hm : 2 ≤ n → m ≤ H) {b : ℤ}
    (hb : ∀ x ∈ (List.range n).map fun i : ℕ ↦ b + i * m, |x| ≤ H)
    (hab : ∀ x ∈ (List.range n).map fun i : ℕ ↦ b + i * m, 0 < a ∨ 0 < x) (out : Array Point)
    (co cw : { co : Array UInt32 // (mkCtx cs (degree cs) H rows all W tu).wps.usize ≤ co.usize })
    (hR : 0 < n → RowOffsets (mkCtx cs (degree cs) H rows all W tu) a b co.val) :
    (rowsLoop (mkCtx cs (degree cs) H rows all W tu) a a.toUSize b (b + H).toNat.toUSize m
        (offsetIncrements (mkCtx cs (degree cs) H rows all W tu).wps a.toUSize m.toUSize 0 aux)
        out co cw n).1.toList =
      out.toList ++ ((List.range n).map fun i : ℕ ↦ b + i * m).flatMap fun b ↦
        (rowThirds H a b).flatMap (exactPoints cs H all W a b ·) := by
  induction n generalizing b out co cw with
  | zero => simp [rowsLoop]
  | succ n ih =>
    rw [map_range_succ_add_mul, List.forall_mem_cons] at hb hab
    rw [rowsLoop]
    rcases hr : row (mkCtx cs (degree cs) H rows all W tu) false a a.toUSize b
      (b + H).toNat.toUSize out co cw with ⟨out', co', cw'⟩
    have h1 := hr ▸ toList_row_eq_pushFlatMap_rowThirds h7 h5 hH false ha hb.1 hab.1 out co cw
      (hR (by lia))
    have h2 := hr ▸ rowOffsets_row false out co cw (hR (by lia))
    dsimp only at h1 h2 ⊢
    rw [pushFlatMap_false] at h1
    rw [toUSize_toNat_add (by lia [abs_le.1 hb.1]), ih (fun h ↦ hm (by lia)) hb.2 hab.2 _ _ _
      (fun h ↦ nextOffsets_mkCtx hH ha (hm (by lia)) aux haux haux' _ _ h2), map_range_succ_add_mul,
      List.flatMap_cons, ← List.append_assoc, h1]

/-- The loop over the `n` rows `(a, b + i m)` that stops at the first row after which `out` is not
empty has the first point of the loop over all of them, when the first entries of `co` are the
class offsets of the first row. -/
theorem head?_rowsFirst {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs) {H rows : ℕ}
    {all : Bool} {W : Option ℕ} {tu : Tuning} (hH : H ≤ maxSearchHeight) {a : ℕ} (ha : a ≤ H)
    {m : ℕ} {aux : Array UInt32}
    (haux : 3 * (mkCtx cs (degree cs) H rows all W tu).wps.size ≤ aux.size)
    (haux' : aux.size < 2 ^ 32) {n : ℕ} (hm : 2 ≤ n → m ≤ H) {b : ℤ}
    (hb : ∀ x ∈ (List.range n).map fun i : ℕ ↦ b + i * m, |x| ≤ H)
    (hab : ∀ x ∈ (List.range n).map fun i : ℕ ↦ b + i * m, 0 < a ∨ 0 < x) (out : Array Point)
    (co cw : { co : Array UInt32 // (mkCtx cs (degree cs) H rows all W tu).wps.usize ≤ co.usize })
    (hR : 0 < n → RowOffsets (mkCtx cs (degree cs) H rows all W tu) a b co.val) :
    (rowsFirst (mkCtx cs (degree cs) H rows all W tu) a a.toUSize b (b + H).toNat.toUSize m
        (offsetIncrements (mkCtx cs (degree cs) H rows all W tu).wps a.toUSize m.toUSize 0 aux)
        out co cw n).1.toList.head? =
      (out.toList ++ ((List.range n).map fun i : ℕ ↦ b + i * m).flatMap fun b ↦
        (rowThirds H a b).flatMap (exactPoints cs H all W a b ·)).head? := by
  induction n generalizing b out co cw with
  | zero => simp [rowsFirst]
  | succ n ih =>
    rw [map_range_succ_add_mul, List.forall_mem_cons] at hb hab
    rw [rowsFirst]
    rcases hr : row (mkCtx cs (degree cs) H rows all W tu) true a a.toUSize b
      (b + H).toNat.toUSize out co cw with ⟨out', co', cw'⟩
    have h1 := hr ▸ toList_row_eq_pushFlatMap_rowThirds h7 h5 hH true ha hb.1 hab.1 out co cw
      (hR (by lia))
    have h2 := hr ▸ rowOffsets_row true out co cw (hR (by lia))
    dsimp only at h1 h2 ⊢
    rw [map_range_succ_add_mul, List.flatMap_cons, ← List.append_assoc,
      List.head?_append (l := out.toList ++ _), ← head?_pushFlatMap true, ← h1,
      ← List.head?_append]
    split_ifs with h0
    · rw [toUSize_toNat_add (by lia [abs_le.1 hb.1]), ih (fun h ↦ hm (by lia)) hb.2 hab.2 _ _ _
        (fun h ↦ nextOffsets_mkCtx hH ha (hm (by lia)) aux haux haux' _ _ h2)]
    · rw [List.head?_append_of_ne_nil _ (by simpa using h0)]

/-- The rows of the first coordinate `a` from its first row (`JPoints.Fast.firstRow`), whose class
offsets `JPoints.Fast.rowOffsets` computes: the points over the triples off the conic of the rows
`(a, b)` with `b` a multiple of the step `m`, for `a = 0` those with `b > 0`. -/
private theorem toList_rowsLoop_of_firstRow_eq {cs : List ℤ} (h7 : cs.length ≤ 7)
    (h5 : 5 ≤ degree cs) {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning}
    (hH : H ≤ maxSearchHeight) {a : ℕ} (ha : a ≤ H) {m : ℕ} (hm : 0 < m) {b : ℤ} {bh n : ℕ}
    (hf : firstRow H a m = (b, bh, n)) {aux : Array UInt32}
    (haux : 3 * (mkCtx cs (degree cs) H rows all W tu).wps.size ≤ aux.size)
    (haux' : aux.size < 2 ^ 32) (out : Array Point)
    (co cw : { co : Array UInt32 // (mkCtx cs (degree cs) H rows all W tu).wps.usize ≤ co.usize }) :
    (rowsLoop (mkCtx cs (degree cs) H rows all W tu) a a.toUSize b bh.toUSize m
        (offsetIncrements (mkCtx cs (degree cs) H rows all W tu).wps a.toUSize m.toUSize 0 aux)
        out (rowOffsets (mkCtx cs (degree cs) H rows all W tu).wps a.toUSize bh.toUSize 0 co.val
          co.property) cw n).1.toList =
      out.toList ++ ((intRange H).filter fun b ↦ (m : ℤ) ∣ b ∧ (0 < a ∨ 0 < b)).flatMap fun b ↦
        (rowThirds H a b).flatMap (exactPoints cs H all W a b ·) := by
  have hl := map_range_of_firstRow_eq hm hf
  have hb (x : ℤ) (hx : x ∈ (List.range n).map fun i : ℕ ↦ b + i * m) := List.mem_filter.1 (hl ▸ hx)
  rw [← toNat_add_of_firstRow_eq hf, ← hl]
  refine toList_rowsLoop h7 h5 hH ha haux haux' (le_of_firstRow_eq hm hf)
    (fun x hx ↦ mem_intRange_iff.1 (hb x hx).1) (fun x hx ↦ (of_decide_eq_true (hb x hx).2).2) out
    _ cw fun hn ↦ rowOffsets_mkCtx hH ha (mem_intRange_iff.1 (hb b ?_).1) co.val co.property
  exact List.mem_map.2 ⟨0, List.mem_range.2 hn, by simp⟩

/-- The rows of the first coordinate `a` up to the first after which `out` is not empty have the
first point of all of them (`JPoints.Fast.toList_rowsLoop_of_firstRow_eq`). -/
private theorem head?_rowsFirst_of_firstRow_eq {cs : List ℤ} (h7 : cs.length ≤ 7)
    (h5 : 5 ≤ degree cs) {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning}
    (hH : H ≤ maxSearchHeight) {a : ℕ} (ha : a ≤ H) {m : ℕ} (hm : 0 < m) {b : ℤ} {bh n : ℕ}
    (hf : firstRow H a m = (b, bh, n)) {aux : Array UInt32}
    (haux : 3 * (mkCtx cs (degree cs) H rows all W tu).wps.size ≤ aux.size)
    (haux' : aux.size < 2 ^ 32) (out : Array Point)
    (co cw : { co : Array UInt32 // (mkCtx cs (degree cs) H rows all W tu).wps.usize ≤ co.usize }) :
    (rowsFirst (mkCtx cs (degree cs) H rows all W tu) a a.toUSize b bh.toUSize m
        (offsetIncrements (mkCtx cs (degree cs) H rows all W tu).wps a.toUSize m.toUSize 0 aux)
        out (rowOffsets (mkCtx cs (degree cs) H rows all W tu).wps a.toUSize bh.toUSize 0 co.val
          co.property) cw n).1.toList.head? =
      (out.toList ++ ((intRange H).filter fun b ↦ (m : ℤ) ∣ b ∧ (0 < a ∨ 0 < b)).flatMap fun b ↦
        (rowThirds H a b).flatMap (exactPoints cs H all W a b ·)).head? := by
  have hl := map_range_of_firstRow_eq hm hf
  have hb (x : ℤ) (hx : x ∈ (List.range n).map fun i : ℕ ↦ b + i * m) := List.mem_filter.1 (hl ▸ hx)
  rw [← toNat_add_of_firstRow_eq hf, ← hl]
  refine head?_rowsFirst h7 h5 hH ha haux haux' (le_of_firstRow_eq hm hf)
    (fun x hx ↦ mem_intRange_iff.1 (hb x hx).1) (fun x hx ↦ (of_decide_eq_true (hb x hx).2).2) out
    _ cw fun hn ↦ rowOffsets_mkCtx hH ha (mem_intRange_iff.1 (hb b ?_).1) co.val co.property
  exact List.mem_map.2 ⟨0, List.mem_range.2 hn, by simp⟩

/-- The main pass over the first coordinates `as` lists, for each `a`, the points over the triples
off the conic of the rows `(a, b)` with `b` a multiple of the step of `a`, for `a = 0` those with
`b > 0`, when `aux` has room for the increments of the class offsets and fewer than `2 ^ 32`
entries. -/
private theorem toList_mainPass {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs)
    {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning} (hH : H ≤ maxSearchHeight)
    {as : List ℕ} (has : ∀ a ∈ as, a ≤ H) (out : Array Point) {aux : Array UInt32}
    (haux : 3 * (mkCtx cs (degree cs) H rows all W tu).wps.size ≤ aux.size)
    (haux' : aux.size < 2 ^ 32)
    (co cw : { co : Array UInt32 // (mkCtx cs (degree cs) H rows all W tu).wps.usize ≤ co.usize }) :
    (mainPass (mkCtx cs (degree cs) H rows all W tu) as out aux co cw).toList =
      out.toList ++ as.flatMap fun a ↦ ((intRange H).filter fun b ↦
        (rowStep (mkCtx cs (degree cs) H rows all W tu).steps a : ℤ) ∣ b ∧ (0 < a ∨ 0 < b)).flatMap
          fun b ↦ (rowThirds H a b).flatMap (exactPoints cs H all W a b ·) := by
  rw [mainPass]
  refine List.foldl_eq_append_flatMap (σ := Array Point × Array UInt32 ×
    { co : Array UInt32 // (mkCtx cs (degree cs) H rows all W tu).wps.usize ≤ co.usize } ×
    { cw : Array UInt32 // (mkCtx cs (degree cs) H rows all W tu).wps.usize ≤ cw.usize })
    (fun s ↦ s.1.toList)
    (P := fun s ↦ 3 * (mkCtx cs (degree cs) H rows all W tu).wps.size ≤ s.2.1.size ∧
      s.2.1.size < 2 ^ 32)
    (fun a _ s hs ↦ ⟨hs.1.trans_eq (size_offsetIncrements ..).symm,
      (size_offsetIncrements ..).trans_lt hs.2⟩)
    (fun a ha ⟨out, aux, co, cw⟩ hs ↦ ?_) ⟨haux, haux'⟩
  dsimp only
  rcases hf : firstRow (mkCtx cs (degree cs) H rows all W tu).H a
    (rowStep (mkCtx cs (degree cs) H rows all W tu).steps a) with ⟨b, bh, n⟩
  exact toList_rowsLoop_of_firstRow_eq h7 h5 hH (has a ha) (rowStep_pos ..) hf hs.1 hs.2 out co cw

/- One first coordinate of `JPoints.Fast.mainFirst`: its rows up to the first after which `out` is
not empty, and the next first coordinates when there is none. -/
private theorem head?_mainFirst_cons {ctx : Ctx} {a : ℕ} {as : List ℕ} {out : Array Point}
    {aux : Array UInt32} {co cw : { co : Array UInt32 // ctx.wps.usize ≤ co.usize }}
    {l₁ l₂ : List Point}
    (h₁ : ∀ b bh n, firstRow ctx.H a (rowStep ctx.steps a) = (b, bh, n) →
      (rowsFirst ctx a a.toUSize b bh.toUSize (rowStep ctx.steps a)
        (offsetIncrements ctx.wps a.toUSize (rowStep ctx.steps a).toUSize 0 aux) out
        (rowOffsets ctx.wps a.toUSize bh.toUSize 0 co.val co.property) cw n).1.toList.head? =
          (out.toList ++ l₁).head?)
    (h₂ : ∀ co' cw', (mainFirst ctx as #[]
      (offsetIncrements ctx.wps a.toUSize (rowStep ctx.steps a).toUSize 0 aux) co'
        cw').toList.head? = l₂.head?) :
    (mainFirst ctx (a :: as) out aux co cw).toList.head? = (out.toList ++ l₁ ++ l₂).head? := by
  rw [mainFirst]
  dsimp only
  rcases hf : firstRow ctx.H a (rowStep ctx.steps a) with ⟨b, bh, n⟩
  have h1 := h₁ b bh n hf
  dsimp only
  rcases hr : rowsFirst ctx a a.toUSize b bh.toUSize (rowStep ctx.steps a)
    (offsetIncrements ctx.wps a.toUSize (rowStep ctx.steps a).toUSize 0 aux) out
    (rowOffsets ctx.wps a.toUSize bh.toUSize 0 co.val co.property) cw n with ⟨out', co', cw'⟩
  rw [hr] at h1
  dsimp only at h1 ⊢
  split_ifs with h0
  · obtain rfl := Array.isEmpty_iff.1 h0
    rw [h₂, List.head?_eq_none_iff.1 h1.symm, List.nil_append]
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
      (mt List.head?_eq_none_iff.1 (show out'.toList ≠ [] by simpa using h0))
    rw [List.head?_append, ← h1, hx]
    rfl

/-- The main pass that stops at the first coordinate after whose rows `out` is not empty has the
first point of the main pass over the first coordinates `as`, when `aux` has room for the
increments of the class offsets and fewer than `2 ^ 32` entries. -/
theorem head?_mainFirst {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs) {H rows : ℕ}
    {all : Bool} {W : Option ℕ} {tu : Tuning} (hH : H ≤ maxSearchHeight) {as : List ℕ}
    (has : ∀ a ∈ as, a ≤ H) (out : Array Point) {aux : Array UInt32}
    (haux : 3 * (mkCtx cs (degree cs) H rows all W tu).wps.size ≤ aux.size)
    (haux' : aux.size < 2 ^ 32)
    (co cw : { co : Array UInt32 // (mkCtx cs (degree cs) H rows all W tu).wps.usize ≤ co.usize }) :
    (mainFirst (mkCtx cs (degree cs) H rows all W tu) as out aux co cw).toList.head? =
      (out.toList ++ as.flatMap fun a ↦ ((intRange H).filter fun b ↦
        (rowStep (mkCtx cs (degree cs) H rows all W tu).steps a : ℤ) ∣ b ∧ (0 < a ∨ 0 < b)).flatMap
          fun b ↦ (rowThirds H a b).flatMap (exactPoints cs H all W a b ·)).head? := by
  induction as generalizing out aux co cw with
  | nil => simp [mainFirst]
  | cons a as ih =>
    rw [List.flatMap_cons, ← List.append_assoc]
    refine head?_mainFirst_cons (fun b bh n hf ↦ head?_rowsFirst_of_firstRow_eq h7 h5 hH
      (has a (.head _)) (rowStep_pos ..) hf haux haux' out co cw) fun co' cw' ↦ ?_
    rw [ih (fun a h ↦ has a (.tail _ h)) _ (haux.trans_eq (size_offsetIncrements ..).symm)
      ((size_offsetIncrements ..).trans_lt haux'), Array.toList_empty, List.nil_append]

/-! ### The rows that the search leaves out -/

private theorem exists_of_flatMap_rowThirds_ne_nil {cs : List ℤ} {H : ℕ} {all : Bool}
    {W : Option ℕ} {a : ℕ} {b : ℤ}
    (h : (rowThirds H a b).flatMap (exactPoints cs H all W a b ·) ≠ []) :
    ∃ c, HasPointOver cs (a, b, c) ∧ Int.gcd a (Int.gcd b c) = 1 ∧ (0 < a ∨ 0 < b) := by
  obtain ⟨c, hc, hne⟩ : ∃ c ∈ rowThirds H a b, exactPoints cs H all W a b c ≠ [] := by
    simpa [List.flatMap_eq_nil_iff] using h
  obtain ⟨-, hq⟩ := List.mem_filter.1 hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    Nat.cast_pos, Nat.cast_eq_zero] at hq
  refine ⟨c, hasPointOver_of_exactPoints_ne_nil hne, hq.2.1, ?_⟩
  rcases hq.2.2 with h | ⟨rfl, h | ⟨rfl, -⟩⟩
  · exact .inl h
  · exact .inr h
  · simp at hq

private theorem flatMap_filter_rowStep {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs)
    {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning} (a : ℕ) :
    ((intRange H).filter fun b ↦
        (rowStep (mkCtx cs (degree cs) H rows all W tu).steps a : ℤ) ∣ b ∧ (0 < a ∨ 0 < b)).flatMap
          (fun b ↦ (rowThirds H a b).flatMap (exactPoints cs H all W a b ·)) =
      (intRange H).flatMap fun b ↦ (rowThirds H a b).flatMap (exactPoints cs H all W a b ·) := by
  refine List.flatMap_filter_of_ne fun b _ hne ↦ ?_
  obtain ⟨c, hp, -, hab⟩ := exists_of_flatMap_rowThirds_ne_nil hne
  exact decide_eq_true ⟨rowStep_dvd_of_hasPointOver h7 h5 hp, hab⟩

private theorem le_of_mem_mainAs {H : ℕ} {sq : Bool} {a : ℕ} (ha : a ∈ mainAs H sq) : a ≤ H := by
  cases sq
  · exact Nat.lt_succ_iff.1 (List.mem_range.1 ha)
  · rw [mainAs_true] at ha
    exact Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_filter.1 ha).1)

private theorem flatMap_mainAs {β : Type*} {H : ℕ} {sq : Bool} {F : ℕ → List β}
    (hF : sq = true → ∀ a ≤ H, F a ≠ [] → IsSquare a) :
    (mainAs H sq).flatMap F = (List.range (H + 1)).flatMap F := by
  cases sq
  · rfl
  · rw [mainAs_true]
    exact List.flatMap_filter_of_ne fun a ha h ↦
      decide_eq_true (hF rfl a (Nat.lt_succ_iff.1 (List.mem_range.1 ha)) h)

private theorem isSquare_of_flatMap_ne_nil {cs : List ℤ} (h6 : cs.getD 6 0 = 0)
    (h5 : (cs.getD 5 0).natAbs = 1) {H : ℕ} {all : Bool} {W : Option ℕ} {a : ℕ}
    (h : (intRange H).flatMap (fun b ↦
      (rowThirds H a b).flatMap (exactPoints cs H all W a b ·)) ≠ []) : IsSquare a := by
  obtain ⟨b, -, hb⟩ : ∃ b ∈ intRange H,
      (rowThirds H a b).flatMap (exactPoints cs H all W a b ·) ≠ [] := by
    simpa [List.flatMap_eq_nil_iff] using h
  obtain ⟨c, hp, hg, -⟩ := exists_of_flatMap_rowThirds_ne_nil hb
  exact isSquare_of_hasPointOver h6 h5 hg hp

/- The rows of the search are those of the brute force off the conic: the first coordinates that
it leaves out (the non-squares for a quintic with `f₅ = ±1`) and the rows `(a, b)` whose `b` is
not a multiple of the step of `a` have no points. -/
private theorem flatMap_mainAs_filter_rowStep {cs : List ℤ} (h7 : cs.length ≤ 7)
    (h5 : 5 ≤ degree cs) {H rows : ℕ} {all : Bool} {W : Option ℕ} {tu : Tuning} :
    (mainAs H (isUnitQuintic cs)).flatMap (fun a ↦
      ((intRange H).filter fun b ↦
        (rowStep (mkCtx cs (degree cs) H rows all W tu).steps a : ℤ) ∣ b ∧ (0 < a ∨ 0 < b)).flatMap
          fun b ↦ (rowThirds H a b).flatMap (exactPoints cs H all W a b ·)) =
      (List.range (H + 1)).flatMap fun a ↦ (intRange H).flatMap fun b ↦
        (rowThirds H a b).flatMap (exactPoints cs H all W a b ·) := by
  rw [List.flatMap_congr fun a _ ↦ flatMap_filter_rowStep h7 h5 a]
  refine flatMap_mainAs fun hsq a _ h ↦ ?_
  simp only [isUnitQuintic, Bool.and_eq_true, beq_iff_eq] at hsq
  exact isSquare_of_flatMap_ne_nil hsq.1 hsq.2 h

/-! ### The search -/

/- The brute force lists the points over the triples on the conic, then those over the rows off
the conic. -/
private theorem bruteForce_eq_append (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) :
    bruteForce cs H all W =
      ((BruteForce.boxTriples H).filter fun (a, b, c) ↦ b * b == 4 * a * c).flatMap
          (fun (a, b, c) ↦ exactPoints cs H all W a b c) ++
        (List.range (H + 1)).flatMap fun a ↦ (intRange H).flatMap fun b ↦
          (rowThirds H a b).flatMap (exactPoints cs H all W a b ·) := by
  change (BruteForce.orderedTriples H).flatMap (fun (a, b, c) ↦ exactPoints cs H all W a b c) = _
  rw [BruteForce.orderedTriples, List.flatMap_append, flatMap_filter_boxTriples]

/-- The search lists the points of the brute force, in the same order, for at most seven
coefficients, the degree at least `5` and `H ≤ JPoints.maxSearchHeight`. -/
theorem toList_search {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs) {H : ℕ}
    (hH : H ≤ maxSearchHeight) (all : Bool) (W : Option ℕ) (tu : Tuning) :
    (search cs H all W tu).toList = bruteForce cs H all W := by
  refine (toList_mainPass h7 h5 hH (fun _ ↦ le_of_mem_mainAs) _ (size_rowArrays_snd_snd _).ge
    size_rowArrays_snd_snd_lt _ _).trans ?_
  rw [toList_conicPass_false, Array.markLinear_eq, Array.toList_empty, List.nil_append,
    flatMap_mainAs_filter_rowStep h7 h5, bruteForce_eq_append]

/-- The search with its early exits has the first point of the brute force, for at most seven
coefficients, the degree at least `5` and `H ≤ JPoints.maxSearchHeight`: the conic pass with its
early exit has the first point of the full pass (`JPoints.Fast.head?_conicPass_true`), and when
there is none, the main pass with its early exit has the first point of the main pass
(`JPoints.Fast.head?_mainFirst`); its rows use the condition at 2 only when `tu` asks for it, and
the main pass lists the same points for every tuning. -/
theorem searchFirst_eq_head? {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ degree cs) {H : ℕ}
    (hH : H ≤ maxSearchHeight) (all : Bool) (W : Option ℕ) (tu : Tuning) :
    searchFirst cs H all W tu = (bruteForce cs H all W).head? := by
  have hc : (conicPass cs H all W true (#[] : Array Point).markLinear)[0]? =
      (((BruteForce.boxTriples H).filter fun (a, b, c) ↦ b * b == 4 * a * c).flatMap
        fun (a, b, c) ↦ exactPoints cs H all W a b c).head? := by
    rw [← Array.getElem?_toList, ← List.head?_eq_getElem?, head?_conicPass_true,
      toList_conicPass_false, Array.markLinear_eq, Array.toList_empty, List.nil_append]
  rw [searchFirst, bruteForce_eq_append, List.head?_append, ← hc]
  rcases (conicPass cs H all W true (#[] : Array Point).markLinear)[0]? with _ | p
  · refine ((Array.getElem?_toList.symm.trans List.head?_eq_getElem?.symm).trans
      (head?_mainFirst h7 h5 hH (fun _ ↦ le_of_mem_mainAs) _ (size_rowArrays_snd_snd _).ge
        size_rowArrays_snd_snd_lt _ _)).trans ?_
    rw [Array.markLinear_eq, Array.toList_empty, List.nil_append,
      flatMap_mainAs_filter_rowStep h7 h5, Option.none_or]
  · rfl

/-! ### The main theorems -/

/-- The fast search lists the points of the brute force, in the same order, for every tuning: the
search for at most seven coefficients, the degree at least `5` and `H ≤ JPoints.maxSearchHeight`
(`JPoints.Fast.toList_search`), and otherwise the brute force itself. -/
theorem fastPointsWith_eq_bruteForce (tu : Tuning) (cs : List ℤ) (H : ℕ) (all : Bool)
    (W : Option ℕ) : fastPointsWith tu cs H all W = bruteForce cs H all W := by
  rw [fastPointsWith]
  split_ifs with h
  · exact toList_search h.1 h.2.1 h.2.2 all W tu
  · rfl

/-- The fast search with the default tuning lists the points of the brute force, in the same
order. -/
theorem fastPoints_eq_bruteForce (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) :
    fastPoints cs H all W = bruteForce cs H all W :=
  fastPointsWith_eq_bruteForce {} cs H all W

/-- The fast search for the first point finds the first point of the brute force, for every
tuning: the search with its early exits for at most seven coefficients, the degree at least `5`
and `H ≤ JPoints.maxSearchHeight` (`JPoints.Fast.searchFirst_eq_head?`), and otherwise the brute
force itself. -/
theorem fastFirstWith_eq_head? (tu : Tuning) (cs : List ℤ) (H : ℕ) (all : Bool)
    (W : Option ℕ) : fastFirstWith tu cs H all W = (bruteForce cs H all W).head? := by
  rw [fastFirstWith]
  split_ifs with h
  · exact searchFirst_eq_head? h.1 h.2.1 h.2.2 all W tu
  · rfl

/-- The fast search for the first point with the default tuning finds the first point of the
brute force. -/
theorem fastFirst_eq_head? (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) :
    fastFirst cs H all W = (bruteForce cs H all W).head? :=
  fastFirstWith_eq_head? {} cs H all W

/-- The fast search lists exactly the points (`JPoints.IsPoint`) of a curve of at most seven
coefficients and of degree at least `5` whose polynomial is squarefree
(`JPoints.mem_bruteForce_iff`). -/
theorem mem_fastPoints_iff {cs : List ℤ} (h7 : cs.length ≤ 7) (h5 : 5 ≤ JPoints.degree cs)
    (hsq : Squarefree (poly cs)) {H : ℕ} {all : Bool} {W : Option ℕ} {p : ℤ × ℤ × ℤ × ℤ} :
    p ∈ fastPoints cs H all W ↔ IsPoint cs H all W p :=
  fastPoints_eq_bruteForce cs H all W ▸ mem_bruteForce_iff h7 h5 hsq

/-- The fast search lists each point once (`JPoints.nodup_bruteForce`). -/
theorem nodup_fastPoints (cs : List ℤ) (H : ℕ) (all : Bool) (W : Option ℕ) :
    (fastPoints cs H all W).Nodup :=
  fastPoints_eq_bruteForce cs H all W ▸ nodup_bruteForce cs H all W

end JPoints.Fast

end
