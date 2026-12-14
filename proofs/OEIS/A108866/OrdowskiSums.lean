/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Released under the Apache 2.0 license.
Adapted from Formal Conjectures under Apache 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib

/-!
# Binomial sums and reduction at two and three

The prime case uses an exact binomial identity and a finite field power sum.
The two denominator arguments use parity and a congruence for three consecutive terms.

*References:*
- [A108866](https://oeis.org/A108866)
-/

public section

namespace OeisA108866

open Nat Finset

/--
The rational number inside the numerator function in the conjecture.
$$ -\frac{2}{n} + \sum_{k=1}^n \frac{2^k}{k} $$
-/
@[expose] noncomputable def ratExpression (n : ℕ) : ℚ :=
  if n > 0 then
    (-2 : ℚ) / (n : ℚ) + ∑ i ∈ (Finset.range n), (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)
  else
    0

/-- The increment comes from the next Pascal row divided by its index. -/
private theorem binomial_step (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) / ((i : ℚ) + 1)) +
      1 / ((n : ℚ) + 1) = (2 : ℚ) ^ (n + 1) / ((n : ℚ) + 1) := by
  have hrow := Nat.sum_range_choose (n + 1)
  rw [Finset.sum_range_succ', Nat.choose_zero_right] at hrow
  have hdiv (i : ℕ) : (n.choose i : ℚ) / ((i : ℚ) + 1) =
      ((n + 1).choose (i + 1) : ℚ) / ((n : ℚ) + 1) := by
    rw [div_eq_div_iff (by positivity) (by positivity), mul_comm]
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  have hsum := congrArg (fun z : ℕ => (z : ℚ)) hrow
  push_cast at hsum
  simp_rw [hdiv]
  rw [← Finset.sum_div, ← add_div, hsum]

private theorem power_sum_choose (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)) =
      ∑ i ∈ Finset.range n, ((1 : ℚ) + (n.choose (i + 1) : ℚ)) / ((i : ℚ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit (i : ℕ) :
        ((1 : ℚ) + ((n + 1).choose (i + 1) : ℚ)) / ((i : ℚ) + 1) =
          ((1 : ℚ) + (n.choose (i + 1) : ℚ)) / ((i : ℚ) + 1) +
          (n.choose i : ℚ) / ((i : ℚ) + 1) := by
      rw [Nat.choose_succ_succ', Nat.cast_add, ← add_div]
      ring
    rw [Finset.sum_range_succ _ n, ih]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i => ((1 : ℚ) + (n.choose (i + 1) : ℚ)) / ((i : ℚ) + 1)) n,
      Nat.choose_succ_self, Nat.cast_zero, add_zero, ← binomial_step n]
    ring

/-- The correction term cancels the last summand of the binomial identity. -/
theorem ratExpression_eq_sum (n : ℕ) (hn : 0 < n) :
    ratExpression n = ∑ k ∈ Finset.Ico 1 n, ((1 : ℚ) + (n.choose k : ℚ)) / (k : ℚ) := by
  have hshift := Finset.sum_Ico_add'
    (fun k : ℕ => ((1 : ℚ) + (n.choose k : ℚ)) / (k : ℚ)) 0 n 1
  rw [zero_add, Nat.Ico_zero_eq_range, Finset.sum_Ico_succ_top (show 1 ≤ n from hn)] at hshift
  rw [ratExpression, ite_eq_left hn]
  simp only [Nat.cast_add, Nat.cast_one, Nat.choose_self] at hshift ⊢
  rw [power_sum_choose, hshift]
  ring

/-- Inversion permutes the field, including zero. The second power sum vanishes
because $2 < p-1$. -/
private theorem sum_inv_sq_zero (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2) = 0 := by
  rw [Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ p), Finset.sum_range_one,
    Nat.cast_zero, inv_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  calc
    _ = ∑ x : ZMod p, x ^ 2 := by
      refine Finset.sum_bij' (fun k _ => (k : ZMod p)⁻¹) (fun x _ => (x⁻¹).val)
        (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt (x⁻¹)))
        ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        rw [inv_inv, ZMod.val_cast_of_lt (Finset.mem_range.mp hk)]
      · intro x _
        rw [ZMod.natCast_zmod_val, inv_inv]
    _ = 0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by rw [ZMod.card]; omega)

/-- The reflected factors $w(k)$ and $w(p-k)$ multiply to $-D^2/k^2$ in
the prime field, while the interior binomial coefficients vanish there. -/
theorem weighted_zero (p : ℕ) [Fact p.Prime] (hp : 3 < p) (w : ℕ → ℕ) (D : ℕ)
    (hw : ∀ k ∈ Finset.Ico 1 p, k * w k = D) :
    p ∣ ∑ k ∈ Finset.Ico 1 p, (1 + p.choose k) * w k * w (p - k) := by
  have weight (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
      (w k : ZMod p) = (k : ZMod p)⁻¹ * D := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hk
    have hne : (k : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff k p).mp (Nat.not_dvd_of_pos_of_lt h₁ h₂)
    rw [← hw k hk, Nat.cast_mul, inv_mul_cancel_left₀ hne]
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_sum]
  calc
    _ = ∑ k ∈ Finset.Ico 1 p, -((D : ZMod p) ^ 2) * ((k : ZMod p)⁻¹) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hk
      have hr : p - k ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr (by omega)
      have hc : (p.choose k : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr
          ((Fact.out : Nat.Prime p).dvd_choose_self (by omega) h₂)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hc,
        weight k hk, weight (p - k) hr, Nat.cast_sub h₂.le, ZMod.natCast_self,
        zero_sub, inv_neg]
      ring
    _ = 0 := by rw [← Finset.mul_sum, sum_inv_sq_zero p hp, mul_zero]

/-- In the term indexed by $k$, dividing by $k$ removes strictly fewer
than $k$ factors of two. -/
private theorem even_summand_witness (n : ℕ) :
    ∃ a b : ℕ, Odd b ∧ (2 : ℚ) ^ (n + 1) / ((n : ℚ) + 1) * b = 2 * (a : ℚ) := by
  obtain ⟨e, b, hb, h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
  have he : e < n + 1 :=
    lt_of_lt_of_le e.lt_two_pow_self (Nat.le_of_dvd (Nat.succ_pos n) ⟨b, h⟩)
  have hn : (n : ℚ) + 1 = (2 : ℚ) ^ e * b := by exact_mod_cast h
  have hp : (2 : ℚ) ^ (n + 1) = 2 ^ (n - e) * 2 ^ e * 2 := by
    rw [← pow_add, Nat.sub_add_cancel (show e ≤ n by omega), pow_succ]
  refine ⟨2 ^ (n - e), b, hb, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity), hn, Nat.cast_pow, Nat.cast_ofNat, hp]
  ring

/-- The finite sum admits an even numerator over an odd denominator. -/
theorem even_sum_witness (n : ℕ) :
    ∃ a b : ℕ, Odd b ∧
      (∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)) * b = 2 * (a : ℚ) := by
  induction n with
  | zero => exact ⟨0, 1, odd_one, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, hb, h⟩ := ih
    obtain ⟨c, d, hd, g⟩ := even_summand_witness n
    refine ⟨a * d + c * b, b * d, hb.mul hd, ?_⟩
    rw [Finset.sum_range_succ]
    push_cast at h ⊢
    linear_combination (d : ℚ) * h + (b : ℚ) * g

/-- The uncorrected sum. -/
@[expose] noncomputable def powerSum (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)

/-- Rationals admitting an integral denominator prime to three. -/
@[expose] def atThree : Subring ℚ where
  carrier := {x | ∃ d : ℕ, ¬ 3 ∣ d ∧ ∃ z : ℤ, x * (d : ℚ) = (z : ℚ)}
  zero_mem' := ⟨1, by decide, 0, by simp⟩
  one_mem' := ⟨1, by decide, 1, by simp⟩
  neg_mem' := by
    rintro x ⟨d, hd, z, hz⟩
    exact ⟨d, hd, -z, by rw [neg_mul, hz, Int.cast_neg]⟩
  add_mem' := by
    rintro x y ⟨d, hd, z, hz⟩ ⟨e, he, w, hw⟩
    refine ⟨d * e, Nat.prime_three.not_dvd_mul hd he, z * e + w * d, ?_⟩
    push_cast
    rw [← hz, ← hw]
    ring
  mul_mem' := by
    rintro x y ⟨d, hd, z, hz⟩ ⟨e, he, w, hw⟩
    refine ⟨d * e, Nat.prime_three.not_dvd_mul hd he, z * w, ?_⟩
    push_cast
    rw [← hz, ← hw]
    ring

theorem div_three_unit {x : ℚ} (hx : x ∈ atThree) {d : ℕ} (hd : ¬ 3 ∣ d) :
    x / d ∈ atThree := by
  obtain ⟨e, he, z, hz⟩ := hx
  have hd0 : d ≠ 0 := fun h => hd (by rw [h]; exact dvd_zero 3)
  refine ⟨d * e, Nat.prime_three.not_dvd_mul hd he, z, ?_⟩
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd0), hz]

theorem num_div_three {x : ℚ} (h : (3 : ℤ) ∣ x.num) : x / 3 ∈ atThree := by
  have hnum : 3 ∣ x.num.natAbs := Int.natCast_dvd.mp h
  have hden : ¬ 3 ∣ x.den := fun hd =>
    Nat.not_coprime_of_dvd_of_dvd Nat.prime_three.one_lt hnum hd x.reduced
  obtain ⟨z, hz⟩ := h
  refine ⟨x.den, hden, z, ?_⟩
  rw [div_mul_eq_mul_div, Rat.mul_den_eq_num, hz, div_eq_iff (by norm_num)]
  push_cast
  ring

theorem third_not_mem : (1 / 3 : ℚ) ∉ atThree := by
  rintro ⟨d, hd, z, hz⟩
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by norm_num), mul_comm] at hz
  apply hd
  rw [← Int.natCast_dvd_natCast]
  refine ⟨z, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  exact hz

private theorem four_pow_first (k : ℕ) :
    ∃ z : ℚ, z ∈ atThree ∧ (4 : ℚ) ^ k = 1 + 3 * (k : ℚ) + 9 * z := by
  induction k with
  | zero => exact ⟨0, atThree.zero_mem, by norm_num⟩
  | succ k ih =>
    obtain ⟨z, hz, he⟩ := ih
    refine ⟨(k : ℚ) + 4 * z, atThree.add_mem (natCast_mem atThree k)
      (atThree.mul_mem (ofNat_mem atThree 4) hz), ?_⟩
    rw [pow_succ, he, Nat.cast_succ]
    ring

/-- A version of the binomial expansion that keeps the full factor of $k$
even when $k$ is divisible by three. -/
theorem four_pow_expansion (k : ℕ) :
    ∃ z : ℚ, z ∈ atThree ∧ (4 : ℚ) ^ k = 1 + 3 * (k : ℚ) + 9 * (k : ℚ) * z := by
  induction k using Nat.strong_induction_on with | h k ih =>
  by_cases hk : k = 0
  · exact ⟨0, atThree.zero_mem, by simp [hk]⟩
  by_cases hd : 3 ∣ k
  · obtain ⟨m, rfl⟩ := hd
    obtain ⟨z, hz, he⟩ := ih m (by omega)
    let u : ℚ := 1 + 3 * z
    let t : ℚ := (m : ℚ) * u
    have hu : u ∈ atThree :=
      atThree.add_mem atThree.one_mem (atThree.mul_mem (ofNat_mem atThree 3) hz)
    have ht : t ∈ atThree := atThree.mul_mem (natCast_mem atThree m) hu
    refine ⟨z + u * t * (1 + t), atThree.add_mem hz (atThree.mul_mem
      (atThree.mul_mem hu ht) (atThree.add_mem atThree.one_mem ht)), ?_⟩
    rw [Nat.mul_comm 3 m, pow_mul, he]
    push_cast
    dsimp only [t, u]
    ring
  obtain ⟨z, hz, he⟩ := four_pow_first k
  refine ⟨z / k, div_three_unit hz hd, ?_⟩
  rw [he]
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  field_simp

theorem powerSum_step_cast (m : ℕ) :
    powerSum (m + 1) = powerSum m + (2 : ℚ) ^ (m + 1) / ↑(m + 1 : ℕ) := by
  unfold powerSum
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]

/-- In a block of three terms the last denominator absorbs the factor $3$.
The two other terms cancel its first-order correction modulo $9$. -/
theorem block_congruence (m : ℕ) :
    (3 * powerSum (3 * m) - powerSum m) / 9 ∈ atThree := by
  induction m with
  | zero => simp [powerSum]
  | succ m ih =>
    obtain ⟨z, hz, h₀⟩ := four_pow_expansion m
    obtain ⟨w, hw, h₁⟩ := four_pow_expansion (m + 1)
    let a : ℚ := 3 * (m : ℚ) * z / ↑(3 * m + 1 : ℕ)
    let b : ℚ := ((m : ℚ) + 6 * (m : ℚ) * z) / ↑(3 * m + 1 + 1 : ℕ)
    have hm : (m : ℚ) ∈ atThree := natCast_mem atThree m
    have ha : a ∈ atThree :=
      div_three_unit (atThree.mul_mem (atThree.mul_mem (ofNat_mem atThree 3) hm) hz)
        (by omega : ¬ 3 ∣ 3 * m + 1)
    have hb : b ∈ atThree :=
      div_three_unit (atThree.add_mem hm
        (atThree.mul_mem (atThree.mul_mem (ofNat_mem atThree 6) hm) hz))
        (by omega : ¬ 3 ∣ 3 * m + 1 + 1)
    have hpow (j : ℕ) : (2 : ℚ) ^ (3 * j + 1) = 2 ^ (j + 1) * 4 ^ j := by
      rw [show 3 * j + 1 = j + 1 + 2 * j by omega, pow_add, pow_mul,
        show (2 : ℚ) ^ 2 = 4 by norm_num]
    have hfirst : (2 : ℚ) ^ (3 * m + 1) / ↑(3 * m + 1 : ℕ) =
        2 ^ (m + 1) * (1 + 3 * a) := by
      rw [hpow m, h₀]
      dsimp only [a]
      push_cast
      field_simp; ring
    have hsecond : (2 : ℚ) ^ (3 * m + 1 + 1) / ↑(3 * m + 1 + 1 : ℕ) =
        2 ^ (m + 1) * (1 + 3 * b) := by
      rw [pow_succ (2 : ℚ) (3 * m + 1), hpow m, h₀]
      dsimp only [b]
      push_cast
      field_simp; ring
    have hlast : (2 : ℚ) ^ (3 * m + 1 + 1 + 1) / ↑(3 * m + 1 + 1 + 1 : ℕ) =
        2 ^ (m + 1) / ↑(m + 1 : ℕ) / 3 + 2 ^ (m + 1) * (1 + 3 * w) := by
      have hp : (2 : ℚ) ^ (3 * m + 1 + 1 + 1) = 2 ^ (m + 1) * 4 ^ (m + 1) := by
        rw [show 3 * m + 1 + 1 + 1 = m + 1 + 2 * (m + 1) by omega,
          pow_add, pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num]
      rw [hp, h₁]
      push_cast
      field_simp; ring
    have step : (3 * powerSum (3 * (m + 1)) - powerSum (m + 1)) / 9 =
        (3 * powerSum (3 * m) - powerSum m) / 9 +
          (2 : ℚ) ^ (m + 1) * (1 + a + b + w) := by
      rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega,
        powerSum_step_cast (3 * m + 1 + 1), powerSum_step_cast (3 * m + 1),
        powerSum_step_cast (3 * m), powerSum_step_cast m, hfirst, hsecond, hlast]
      ring
    rw [step]
    exact atThree.add_mem ih (atThree.mul_mem (atThree.pow_mem (ofNat_mem atThree 2) _)
      (atThree.add_mem (atThree.add_mem (atThree.add_mem atThree.one_mem ha) hb) hw))

end OeisA108866
