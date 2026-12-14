/-
Copyright 2026 Markus Pattung.
Released under the MIT license. See LICENSE.
-/
module

public import CatalanDigits

/-!
# Catalan residues at Mersenne indices

The ternary digits of $2^k-1$ determine which exponents can give an exceptional
residue. The order of four modulo powers of three bounds their number in every block.

*References:*
- [A259667](https://oeis.org/A259667)
-/

public section

namespace OeisA259667

open Nat

private theorem decode_odd (c : ℕ) (hc : Odd c) :
    c % 6 = if (c : ZMod 3) = 0 then 3 else if (c : ZMod 3) = 1 then 1 else 5 := by
  have h₀ := ZMod.natCast_eq_natCast_iff' c 0 3
  have h₁ := ZMod.natCast_eq_natCast_iff' c 1 3
  rw [Nat.cast_zero] at h₀
  rw [Nat.cast_one] at h₁
  rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 6)] at hc
  simp only [h₀, h₁]
  rw [← Nat.mod_mod_of_dvd c (by decide : 3 ∣ 6)]
  have hlt := Nat.mod_lt c (by decide : 0 < 6)
  generalize c % 6 = r at hc hlt ⊢
  interval_cases r <;> simp_all

/-- The ternary digits and the parity of the exponent determine the exact
residue of $C_{2^k-1}$ modulo six. -/
theorem mersenne_residue (k : ℕ) :
    a (2 ^ k - 1) = if 2 ∈ Nat.digits 3 (2 ^ k - 1) then 3
      else if k = 0 ∨ Odd k then 1 else 5 := by
  by_cases hk : k = 0
  · subst k
    simp [a]
  have hm : Odd (2 ^ k - 1 : ℕ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ, Nat.odd_iff]
    omega
  have hc := centralBinom_mod_three (2 ^ k - 1)
  rw [hm.neg_one_pow, ← succ_mul_catalan_eq_centralBinom, Nat.cast_mul,
    Nat.sub_add_cancel Nat.one_le_two_pow, Nat.cast_pow,
    show ((2 : ℕ) : ZMod 3) = -1 by decide] at hc
  rw [a, decode_odd _ (odd_catalan_pow_sub_one k)]
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, one_mul] at hc
    have hko : ¬ (k = 0 ∨ Odd k) := not_or_intro hk (Nat.not_odd_iff_even.mpr he)
    rw [hc, ite_eq_right hko]
    by_cases hd : 2 ∈ Nat.digits 3 (2 ^ k - 1)
    · simp [hd]
    · simp only [ite_eq_right hd]; decide
  · rw [ho.neg_one_pow, neg_one_mul] at hc
    have hko : k = 0 ∨ Odd k := Or.inr ho
    rw [neg_eq_iff_eq_neg.mp hc, ite_eq_left hko]
    by_cases hd : 2 ∈ Nat.digits 3 (2 ^ k - 1)
    · simp [hd]
    · simp only [ite_eq_right hd]; decide

/-- The two proposed lists of exceptions are exact together if and only if every
$2^k-1$ with $k>8$ contains the digit $2$ in base three. -/
theorem conjectures_iff_ternary :
    ((∀ k : ℕ, a (2 ^ k - 1) = 1 ↔ k = 0 ∨ k = 1 ∨ k = 5) ∧
     (∀ k : ℕ, a (2 ^ k - 1) = 5 ↔ k = 2 ∨ k = 8)) ↔
    ∀ k : ℕ, 8 < k → 2 ∈ Nat.digits 3 (2 ^ k - 1) := by
  constructor
  · rintro ⟨h₁, h₅⟩ k hk
    by_contra hd
    have hr := mersenne_residue k
    rw [ite_eq_right hd] at hr
    split at hr
    · have := (h₁ k).mp hr
      omega
    · have := (h₅ k).mp hr
      omega
  · intro hd
    have both (k : ℕ) :
        (a (2 ^ k - 1) = 1 ↔ k = 0 ∨ k = 1 ∨ k = 5) ∧
        (a (2 ^ k - 1) = 5 ↔ k = 2 ∨ k = 8) := by
      rw [mersenne_residue]
      by_cases hk : k ≤ 8
      · interval_cases k <;> decide
      · rw [ite_eq_left (hd k (by omega))]
        omega
    exact ⟨fun k => (both k).1, fun k => (both k).2⟩

/-- In any block of $2 \cdot 3^m$ successive exponents at most $2^{m+1}$
of the Catalan residues can differ from three. -/
theorem exceptional_count (u m : ℕ) :
    ((Finset.range (2 * 3 ^ m)).filter
      (fun i => a (2 ^ (u + i) - 1) ≠ 3)).card ≤ 2 ^ (m + 1) := by
  obtain ⟨s, hs, cover⟩ := ternary_cover (m + 1)
  refine le_trans (Finset.card_le_card_of_injOn
    (fun i : ℕ => (2 ^ (u + i) - 1) % 3 ^ (m + 1)) ?_ ?_) hs
  · intro i hi
    apply cover
    intro hd
    apply (Finset.mem_filter.mp hi).2
    rw [mersenne_residue, ite_eq_left hd]
  · intro i hi j hj hij
    apply pow_two_injective (m := m)
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have h : 2 ^ (u + i) - 1 ≡ 2 ^ (u + j) - 1 [MOD 3 ^ (m + 1)] := hij
    have h' := h.add_right 1
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.sub_add_cancel Nat.one_le_two_pow,
      pow_add 2 u i, pow_add 2 u j] at h'
    have hcop : Nat.Coprime (3 ^ (m + 1)) (2 ^ u) := Nat.Coprime.pow _ _ (by decide)
    exact Nat.ModEq.cancel_left_of_coprime hcop h'

end OeisA259667
