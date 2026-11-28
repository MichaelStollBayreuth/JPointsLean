/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Search

import JPoints.Proof.Bits

/-!
# The bit stage of the fast search in words

The test of a bit prime `p` in words, `JPoints.Fast.PrimeData.admitsWords`, reads the entry of the
same table at the same index as `JPoints.Fast.PrimeData.admits`
(`JPoints.Fast.PrimeData.admitsWords_bitResidues`). The residues of `-H` and `-cOff` modulo `p`
that `JPoints.Fast.bitResidues` computes turn `b + H` and the bit position `n = c + cOff` into `b`
and `c` modulo `p`, the product of a residue with an inverse has the residue of the product, and for
`a`, `b + H` and `n` below `2 ^ 32` and `p < 256` no sum or product of the words wraps around. So
the bit stage in words, `JPoints.Fast.bitPassWords`, decides the tests of `JPoints.Fast.bitPass`
(`JPoints.Fast.bitPassWords_eq_bitPass`).

## Main statements

* `JPoints.Fast.PrimeData.admitsWords_bitResidues`: the test of a bit prime in words.
* `JPoints.Fast.bitPassWords_eq_bitPass`: the tests of the bit primes in words.

## Implementation notes

The file needs only core. The lemmas on words that core lacks, the sums and products that do not
wrap around (`UInt64.toNat_add_of_lt`, `UInt64.toNat_mul_of_lt`), the test `x == y` of words as
that of their values (`UInt64.beq_eq_toNat_beq`) and the index of a table of `m²` entries
(`UInt64.toNat_mod_mul_add_mod`), are in `JPoints.Proof.Bits`.
-/

@[expose] public section

namespace JPoints.Fast

/-! ### The residues of the bit positions -/

-- The offset `x + H ≥ 0` plus the residue `(p - H % p) % p` of `-H` has the residue of `x`.
private theorem toNat_add_add_sub_mod_mod_mod {p H : Nat} (hp : 0 < p) {x : Int}
    (hx : -(H : Int) ≤ x) :
    ((x + H).toNat + (p - H % p) % p) % p = (x % p).toNat := by
  rw [← Int.natCast_inj, Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg (by lia),
    Int.toNat_of_nonneg (Int.emod_nonneg x (by lia)), Int.natCast_emod,
    Int.natCast_sub (Nat.le_of_lt (Nat.mod_lt H hp)), Int.natCast_emod, Int.add_emod_emod,
    Int.emod_def (H : Int), show x + H + (p - (H - p * (H / p))) = x + p * (1 + H / p) by lia,
    Int.add_mul_emod_self_left]

private theorem toNat_add_add_sub_mod_mod_mul_mod {p H : Nat} (hp : 0 < p) {x : Int}
    (hx : -(H : Int) ≤ x) (i : Nat) :
    ((x + H).toNat + (p - H % p) % p) * i % p = (x % p).toNat * i % p := by
  rw [← toNat_add_add_sub_mod_mod_mod hp hx, Nat.mod_mul_mod]

private theorem toNat_toUInt64_add_toUInt64 {p H : Nat} (hp : 0 < p) (hp' : p < 2 ^ 32)
    {x : Int} (hx : x + H < 2 ^ 32) :
    ((x + H).toNat.toUInt64 + ((p - H % p) % p).toUInt64).toNat =
      (x + H).toNat + (p - H % p) % p := by
  rw [Nat.toUInt64_eq, Nat.toUInt64_eq, ← UInt64.ofNat_add,
    UInt64.toNat_ofNat_of_lt' (by lia [Nat.mod_lt (p - H % p) hp])]

private theorem toNat_toUInt64_add_toUInt64_mul {p H : Nat} (hp : 0 < p) (hp' : p < 256)
    {x : Int} (hx : x + H < 2 ^ 32) (i : UInt8) :
    (((x + H).toNat.toUInt64 + ((p - H % p) % p).toUInt64) * i.toUInt64).toNat =
      ((x + H).toNat + (p - H % p) % p) * i.toNat := by
  have hs : ((x + H).toNat + (p - H % p) % p) * i.toNat ≤ (2 ^ 32 + 256) * 256 :=
    Nat.mul_le_mul (by lia [Nat.mod_lt (p - H % p) hp]) (by lia [i.toNat_lt])
  have hA := toNat_toUInt64_add_toUInt64 hp (by lia) hx
  rw [UInt64.toNat_mul_of_lt (by rw [hA, UInt8.toNat_toUInt64]; lia), hA, UInt8.toNat_toUInt64]

/-! ### The tests of the bit primes -/

/-- The test of a bit prime in words reads the entry of the same table at the same index as
`JPoints.Fast.PrimeData.admits`: the residues modulo `p` of `a`, of `b + H` plus that of `-H` and of
`c + cOff` plus that of `-cOff` are those of `a`, `b` and `c`, and the sums and products of the
words stay below `2 ^ 41`. -/
theorem PrimeData.admitsWords_bitResidues (d : PrimeData) (hp : 0 < d.p) (hp' : d.p < 256)
    {H cOff : Nat} {a b c : Int} (ha : 0 ≤ a) (ha' : a < 2 ^ 32) (hb : -(H : Int) ≤ b)
    (hb' : b + H < 2 ^ 32) (hc : -(cOff : Int) ≤ c) (hc' : c + cOff < 2 ^ 32) :
    d.admitsWords (bitResidues H cOff d) a.toNat.toUInt64 (b + H).toNat.toUInt64
      (c + cOff).toNat.toUInt64 = d.admits a b c := by
  have e : d.p.toUInt64.toNat = d.p := UInt64.toNat_ofNat_of_lt' (by lia)
  have ea : a.toNat.toUInt64.toNat = a.toNat := UInt64.toNat_ofNat_of_lt' (by lia)
  simp only [PrimeData.admitsWords, bitResidues, PrimeData.admits, PrimeData.classAdmits,
    UInt64.beq_eq_toNat_beq, UInt64.toNat_zero, UInt64.toNat_mod_mul_add_mod _ _ (e ▸ hp) (by lia),
    UInt64.toNat_mod, e, ea, toNat_toUInt64_add_toUInt64 hp (by lia) hb',
    toNat_toUInt64_add_toUInt64_mul hp hp' hb', toNat_toUInt64_add_toUInt64_mul hp hp' hc',
    toNat_add_add_sub_mod_mod_mod hp hb, toNat_add_add_sub_mod_mod_mul_mod hp hb,
    toNat_add_add_sub_mod_mod_mul_mod hp hc, Int.toNat_emod ha (Int.natCast_nonneg _),
    Int.toNat_natCast, beq_iff_eq]

/-- The tests of the bit primes in words (`JPoints.Fast.bitPassWords`) with the residues of
`JPoints.Fast.bitResidues` are those of `JPoints.Fast.bitPass`, prime by prime
(`JPoints.Fast.PrimeData.admitsWords_bitResidues`), when `a`, `b + H` and `c + cOff` are below
`2 ^ 32` and the primes below `256`. -/
theorem bitPassWords_eq_bitPass {bps : Array PrimeData} (hp : ∀ d ∈ bps, 0 < d.p ∧ d.p < 256)
    {H cOff : Nat} {a b c : Int} (ha : 0 ≤ a) (ha' : a < 2 ^ 32) (hb : -(H : Int) ≤ b)
    (hb' : b + H < 2 ^ 32) (hc : -(cOff : Int) ≤ c) (hc' : c + cOff < 2 ^ 32) (k : Nat) :
    bitPassWords bps (bps.map (bitResidues H cOff)) a.toNat.toUInt64 (b + H).toNat.toUInt64
      (c + cOff).toNat.toUInt64 k = bitPass bps a b c k := by
  induction k using bitPass.induct bps with
  | case1 k hk ih =>
    have hd := hp _ (Array.getElem_mem hk)
    rw [bitPassWords, bitPass]
    simp only [Array.size_map, hk, and_self, ↓reduceDIte, Array.getElem_map, ih,
      PrimeData.admitsWords_bitResidues _ hd.1 hd.2 ha ha' hb hb' hc hc']
  | case2 k hk =>
    rw [bitPassWords, bitPass]
    simp only [Array.size_map, hk, and_self, ↓reduceDIte]

end JPoints.Fast

end
