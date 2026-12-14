/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Released under the Apache 2.0 license.
Adapted from Formal Conjectures under Apache 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib

/-!
# Binary parity, ternary digits and powers of two

These lemmas relate the binary and ternary digits of an index to its Catalan number
and count the possible low ternary digits of an exceptional index.

*References:*
- [A259667](https://oeis.org/A259667)
-/

public section

namespace OeisA259667

open Nat

/-- The $n$-th Catalan number reduced modulo six. -/
@[expose] def a (n : ℕ) : ℕ :=
  _root_.catalan n % 6

/-- Multiplying a Catalan number by the odd factor $2n+1$ gives an adjacent binomial. -/
private theorem odd_catalan_iff_choose (n : ℕ) :
    Odd (catalan n) ↔ Odd ((2 * n + 1).choose n) := by
  have h : (2 * n + 1).choose n = catalan n * (2 * n + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
    calc
      (2 * n + 1).choose n * (n + 1) = (2 * n).choose n * (2 * n + 1) := by
        rw [Nat.choose_mul_succ_eq (2 * n) n, show 2 * n + 1 - n = n + 1 by omega]
      _ = ((n + 1) * catalan n) * (2 * n + 1) := by
        rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
      _ = catalan n * (2 * n + 1) * (n + 1) := by ring
  rw [h, Nat.odd_mul, and_iff_left (odd_two_mul_add_one n)]

/-- Lucas's theorem removes a final binary one from the Catalan index. -/
private theorem odd_catalan_bit_one (n : ℕ) :
    Odd (catalan (2 * n + 1)) ↔ Odd (catalan n) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := 2) (n := 2 * (2 * n + 1) + 1) (k := 2 * n + 1)
  rw [show (2 * (2 * n + 1) + 1) % 2 = 1 by omega,
      show (2 * n + 1) % 2 = 1 by omega,
      show (2 * (2 * n + 1) + 1) / 2 = 2 * n + 1 by omega,
      show (2 * n + 1) / 2 = n by omega, Nat.choose_self, one_mul] at h
  rw [odd_catalan_iff_choose, odd_catalan_iff_choose, Nat.odd_iff, Nat.odd_iff]
  unfold Nat.ModEq at h
  rw [h]

/-- A Catalan number is odd exactly when its index is one less than a power of two. -/
theorem odd_catalan_iff (n : ℕ) :
    Odd (catalan n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · by_cases hm : m = 0
      · subst m
        rw [mul_zero, catalan_zero]
        exact ⟨fun _ => ⟨0, rfl⟩, fun _ => odd_one⟩
      have he := Nat.two_dvd_centralBinom_of_one_le (n := 2 * m) (by omega)
      rw [← succ_mul_catalan_eq_centralBinom] at he
      constructor
      · intro ho
        exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr he)
          ((odd_two_mul_add_one m).mul ho)).elim
      · rintro ⟨_ | k, hk⟩
        · rw [pow_zero] at hk
          omega
        · rw [pow_succ] at hk
          omega
    · rw [odd_catalan_bit_one, ih m (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rw [pow_succ]; omega⟩
      · rintro ⟨_ | k, hk⟩
        · rw [pow_zero] at hk
          omega
        · rw [pow_succ] at hk
          exact ⟨k, by omega⟩

theorem odd_catalan_pow_sub_one (k : ℕ) : Odd (catalan (2 ^ k - 1)) := by
  exact (odd_catalan_iff _).mpr ⟨k, Nat.sub_add_cancel Nat.one_le_two_pow⟩

/-- Doubling in base three either produces a carry, or contributes one
factor of $-1$ for each digit equal to $1$. -/
theorem centralBinom_mod_three (n : ℕ) :
    (n.centralBinom : ZMod 3) = if 2 ∈ Nat.digits 3 n then 0 else (-1 : ZMod 3) ^ n := by
  induction n using Nat.strong_induction_on with | h n ih =>
  by_cases hn : n = 0
  · simp [hn]
  have step := (ZMod.natCast_eq_natCast_iff _ _ 3).2
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := 3))
  rw [Nat.centralBinom_eq_two_mul_choose, step, Nat.cast_mul,
    Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hn]
  simp only [List.mem_cons]
  by_cases h₂ : n % 3 = 2
  · have hlt : 2 * n % 3 < n % 3 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, ite_eq_left (Or.inl h₂.symm)]
  have hd : 2 * n / 3 = 2 * (n / 3) := by omega
  have hl : (((2 * n % 3).choose (n % 3) : ℕ) : ZMod 3) = (-1 : ZMod 3) ^ (n % 3) := by
    rcases (show n % 3 = 0 ∨ n % 3 = 1 by omega) with h | h
    · rw [h, Nat.choose_zero_right, Nat.cast_one, pow_zero]
    · have hm : 2 * n % 3 = 2 := by omega
      simpa only [hm, h] using (show ((Nat.choose 2 1 : ℕ) : ZMod 3) = (-1) ^ 1 by decide)
  have hp : (-1 : ZMod 3) ^ (n % 3) * (-1) ^ (n / 3) = (-1 : ZMod 3) ^ n := by
    calc
      _ = (-1 : ZMod 3) ^ (n % 3 + 3 * (n / 3)) := by
        rw [pow_add, pow_mul, show (-1 : ZMod 3) ^ 3 = -1 by decide]
      _ = _ := by rw [Nat.mod_add_div]
  rw [hl, hd, ← Nat.centralBinom_eq_two_mul_choose, ih (n / 3) (by omega),
    mul_ite, mul_zero, hp]
  simp only [Ne.symm h₂, false_or]

/-- A ternary expansion avoiding the digit $2$ has at most $2^d$ possible
residues modulo $3^d$, including strings padded with leading zeros. -/
theorem ternary_cover (d : ℕ) :
    ∃ s : Finset ℕ, s.card ≤ 2 ^ d ∧ ∀ n : ℕ, 2 ∉ Nat.digits 3 n → n % 3 ^ d ∈ s := by
  induction d with
  | zero => exact ⟨{0}, by simp, by simp [Nat.mod_one]⟩
  | succ d ih =>
    obtain ⟨s, hs, cover⟩ := ih
    refine ⟨s.image (fun x => 3 * x) ∪ s.image (fun x => 3 * x + 1), ?_, ?_⟩
    · apply (Finset.card_union_le _ _).trans
      rw [pow_succ, mul_two]
      exact Nat.add_le_add (Finset.card_image_le.trans hs) (Finset.card_image_le.trans hs)
    · intro n hn
      have h : n % 3 ≠ 2 ∧ 2 ∉ Nat.digits 3 (n / 3) := by
        by_cases h0 : n = 0
        · simp [h0]
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h0, List.mem_cons] at hn
        exact ⟨fun e => hn (Or.inl e.symm), fun e => hn (Or.inr e)⟩
      obtain ⟨h₂, ht⟩ := h
      have hm := cover _ ht
      rw [_root_.pow_succ', Nat.mod_mul, Finset.mem_union]
      rcases (show n % 3 = 0 ∨ n % 3 = 1 by omega) with h₀ | h₁
      · rw [h₀, zero_add]
        exact Or.inl (Finset.mem_image_of_mem (fun x => 3 * x) hm)
      · rw [h₁, add_comm 1]
        exact Or.inr (Finset.mem_image_of_mem (fun x => 3 * x + 1) hm)

/-- Powers of $2$ fill one full period modulo $3^{m+1}$ without repetition.
Squaring detects the exponent modulo $3^m$, and reduction modulo $3$
detects its parity. -/
theorem pow_two_injective {m i j : ℕ} (hi : i < 2 * 3 ^ m) (hj : j < 2 * 3 ^ m)
    (h : 2 ^ i ≡ 2 ^ j [MOD 3 ^ (m + 1)]) : i = j := by
  have h₂ : i ≡ j [MOD 2] := by
    have h₃ : 2 ^ i ≡ 2 ^ j [MOD 3] := h.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero m))
    have he : (2 : ZMod 3) ^ i = 2 ^ j := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ 3).2 h₃
    have ho : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have hf : IsOfFinOrder (2 : ZMod 3) := orderOf_pos_iff.mp (by rw [ho]; decide)
    simpa only [ho] using hf.pow_eq_pow_iff_modEq.mp he
  have h₃ : i ≡ j [MOD 3 ^ m] := by
    have he : (2 : ZMod (3 ^ (m + 1))) ^ i = 2 ^ j := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    have he' : ((2 : ZMod (3 ^ (m + 1))) ^ 2) ^ i = (2 ^ 2) ^ j := by
      rw [pow_right_comm, he, pow_right_comm]
    have ho : orderOf ((2 : ZMod (3 ^ (m + 1))) ^ 2) = 3 ^ m := by
      have hfour : (1 : ZMod (3 ^ (m + 1))) + 3 = 2 ^ 2 := by ring
      simpa only [Nat.cast_ofNat, hfour] using
        ZMod.orderOf_one_add_prime Nat.prime_three (by decide) m
    have hf : IsOfFinOrder ((2 : ZMod (3 ^ (m + 1))) ^ 2) :=
      orderOf_pos_iff.mp (by rw [ho]; positivity)
    simpa only [ho] using hf.pow_eq_pow_iff_modEq.mp he'
  have hc : Nat.Coprime 2 (3 ^ m) := (show Nat.Coprime 2 3 by decide).pow_right m
  exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₂, h₃⟩).eq_of_lt_of_lt hi hj

end OeisA259667
