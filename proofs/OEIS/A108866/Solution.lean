/-
Copyright 2026 Markus Pattung.
Released under the MIT license. See LICENSE.
-/
module

public import OrdowskiSums

/-!
# Prime inputs and two exclusions for Ordowski’s numerator test

For the corrected sum of powers of two, each prime above three gives a numerator
divisible by its square. Every multiple of two or three in the proposed domain fails.

*References:*
- [A108866](https://oeis.org/A108866)
-/

public section

namespace OeisA108866

open Nat Finset

/-- Clearing a denominator coprime to the modulus preserves numerator divisibility. -/
private theorem numerator_dvd (x : ℚ) (d t n : ℕ)
    (hc : Nat.Coprime n d) (h : (d : ℚ) * x = (n : ℚ) * t) :
    (n : ℤ) ∣ x.num := by
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hx := (div_eq_iff hden).mp (Rat.num_div_den x)
  have hq : (d : ℚ) * x.num = (n : ℚ) * ((t : ℚ) * x.den) := by
    rw [hx, ← mul_assoc, h, mul_assoc]
  have hi : (d : ℤ) * x.num = (n : ℤ) * ((t : ℤ) * x.den) := by exact_mod_cast hq
  have hd : (n : ℤ) ∣ (d : ℤ) * x.num := ⟨_, hi⟩
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hd
  exact Int.natCast_dvd.mpr (hc.dvd_of_dvd_mul_left hd)

/-- Reflecting the summation index pairs denominators $k$ and $p-k$.
Their sum supplies the first factor of $p$. -/
private theorem reflected_sum (p : ℕ) (hp : 0 < p) (w : ℕ → ℕ) (D : ℕ)
    (hw : ∀ k ∈ Finset.Ico 1 p, k * w k = D) :
    2 * (D : ℚ) ^ 2 * ratExpression p =
      (p : ℚ) * ↑(∑ k ∈ Finset.Ico 1 p, (1 + p.choose k) * w k * w (p - k)) := by
  let f (k : ℕ) := ((1 : ℚ) + (p.choose k : ℚ)) / (k : ℚ)
  have hsum : ratExpression p = ∑ k ∈ Finset.Ico 1 p, f k := ratExpression_eq_sum p hp
  have href : (∑ k ∈ Finset.Ico 1 p, f (p - k)) = ratExpression p := by
    rw [Finset.sum_Ico_reflect f 1 (Nat.le_succ p), hsum,
      show p + 1 - p = 1 by omega, Nat.add_sub_cancel]
  have hwq (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
      (k : ℚ) * w k = D := by exact_mod_cast hw k hk
  have hterm (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
      (D : ℚ) * f k = (1 + (p.choose k : ℚ)) * w k := by
    have hk0 : 0 < k := (Finset.mem_Ico.mp hk).1
    have hkq : (k : ℚ) ≠ 0 := by positivity
    dsimp only [f]
    rw [← hwq k hk]
    field_simp
  calc
    _ = (D : ℚ) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (f k + f (p - k)) := by
      rw [Finset.sum_add_distrib, href, ← hsum]
      ring
    _ = _ := by
      rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      have hr : p - k ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr (by omega)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc
        _ = (D : ℚ) * (D * f k) + D * (D * f (p - k)) := by ring
        _ = ((p - k : ℕ) : ℚ) * w (p - k) * ((1 + (p.choose k : ℚ)) * w k) +
            (k : ℚ) * w k * ((1 + (p.choose k : ℚ)) * w (p - k)) := by
          rw [hterm k hk, hterm (p - k) hr, Nat.choose_symm hk₂.le, hwq (p - k) hr, hwq k hk]
        _ = _ := by rw [Nat.cast_sub hk₂.le]; ring

/-- Every prime greater than three satisfies the numerator congruence
in Thomas Ordowski's proposed primality test. -/
theorem conjecture.variants.prime_direction {p : ℕ} (hp : 3 < p) (hprime : p.Prime) :
    (ratExpression p).num ≡ 0 [ZMOD (p ^ 2 : ℤ)] := by
  have : Fact p.Prime := ⟨hprime⟩
  let D := (p - 1).factorial
  let w (k : ℕ) := D / k
  have hw (k : ℕ) (hk : k ∈ Finset.Ico 1 p) : k * w k = D := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hk
    exact Nat.mul_div_cancel' (Nat.dvd_factorial h₁ (by omega : k ≤ p - 1))
  have hc₂ : Nat.Coprime p 2 :=
    hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hcD : Nat.Coprime p D := hprime.coprime_factorial_of_lt (by omega : p - 1 < p)
  have hc : Nat.Coprime (p ^ 2) (2 * D ^ 2) := (hc₂.mul_right (hcD.pow_right 2)).pow_left 2
  obtain ⟨t, ht⟩ := weighted_zero p hp w D hw
  have h := reflected_sum p hprime.pos w D hw
  rw [ht, Nat.cast_mul] at h
  rw [Int.modEq_zero_iff_dvd, ← Int.natCast_pow]
  refine numerator_dvd _ (2 * D ^ 2) t _ hc ?_
  push_cast
  simpa only [pow_two, mul_assoc] using h

/-- For $n=2m>0$, write the uncorrected sum as $2a/b$ with $b$ odd.
The corrected fraction has numerator $2am-b$ before cancellation. -/
theorem odd_num_of_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    Odd (ratExpression n).num := by
  obtain ⟨m, rfl⟩ := he.two_dvd
  obtain ⟨a, b, hb, hs⟩ := even_sum_witness (2 * m)
  have hm : 0 < m := by omega
  have hb₀ : 0 < b := by
    have := Nat.odd_iff.mp hb
    omega
  have hd : (b : ℤ) * m ≠ 0 := by positivity
  have hq : ratExpression (2 * m) =
      Rat.divInt (2 * (a : ℤ) * m - b) ((b : ℤ) * m) := by
    rw [ratExpression, ite_eq_left hn, Rat.divInt_eq_div]
    push_cast at hs ⊢
    rw [eq_div_iff (by positivity), ← mul_assoc, add_mul, hs, add_mul,
      mul_right_comm ((-2 : ℚ) / (2 * m)), ← div_div,
      div_mul_cancel₀ _ (by positivity : (m : ℚ) ≠ 0)]
    ring
  have ho : Odd (2 * (a : ℤ) * m - b) :=
    ((even_two_mul (a : ℤ)).mul_right (m : ℤ)).sub_odd hb.natCast
  rw [hq, ← Int.not_even_iff_odd]
  intro h
  exact Int.not_even_iff_odd.mpr ho (h.trans_dvd (Rat.num_dvd _ hd))

/-- Every positive even input fails the numerator congruence. -/
theorem conjecture.variants.even_exclusion {n : ℕ} (hn : 0 < n) (he : Even n) :
    ¬ (ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)] := by
  intro h
  have hsq : Even ((n : ℤ) ^ 2) := (he.natCast : Even (n : ℤ)).pow_of_ne_zero (by decide)
  exact Int.not_even_iff_odd.mpr (odd_num_of_even hn he)
    (hsq.trans_dvd (Int.modEq_zero_iff_dvd.mp h))

/-- The incomplete final block contains only denominators prime to three. -/
private theorem powerSum_tail (n : ℕ) :
    powerSum n - powerSum (3 * (n / 3)) ∈ atThree := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hd : 3 ∣ n + 1
    · rw [Nat.mul_div_cancel' hd, sub_self]
      exact atThree.zero_mem
    rw [show (n + 1) / 3 = n / 3 by omega,
      powerSum_step_cast n, add_sub_right_comm]
    apply atThree.add_mem ih
    exact div_three_unit (atThree.pow_mem (ofNat_mem atThree 2) _) hd

private theorem sum_down {n : ℕ} (h : powerSum n ∈ atThree) :
    powerSum (n / 3) / 3 ∈ atThree := by
  have hm := atThree.sub_mem h (powerSum_tail n)
  rw [sub_sub_cancel] at hm
  have he := atThree.sub_mem hm (atThree.mul_mem (ofNat_mem atThree 3)
    (block_congruence (n / 3)))
  convert he using 1
  ring

private theorem sum_third_not_mem (n : ℕ) (hn : 0 < n) : powerSum n / 3 ∉ atThree := by
  induction n using Nat.strong_induction_on with | h n ih =>
  intro h
  by_cases hsmall : n ≤ 2
  · apply third_not_mem
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · convert atThree.sub_mem atThree.one_mem h using 1
      norm_num [powerSum, Finset.sum_range_succ]
    · convert atThree.sub_mem h atThree.one_mem using 1
      norm_num [powerSum, Finset.sum_range_succ]
  have hi : powerSum n ∈ atThree := by
    convert atThree.mul_mem (ofNat_mem atThree 3) h using 1
    ring
  exact ih (n / 3) (by omega) (by omega) (sum_down hi)

private theorem corrected_sum (n : ℕ) (hn : 0 < n) :
    ratExpression n = (-2 : ℚ) / n + powerSum n := by
  rw [ratExpression, ite_eq_left hn, powerSum]

private theorem corrected_down {m : ℕ} (hm : 0 < m)
    (h : ratExpression (3 * m) / 3 ∈ atThree) : ratExpression m / 9 ∈ atThree := by
  convert atThree.sub_mem h (block_congruence m) using 1
  rw [corrected_sum m hm, corrected_sum (3 * m) (by omega), Nat.cast_mul, Nat.cast_ofNat]
  field_simp; ring

private theorem ninth_not_mem (n : ℕ) (hn : 2 ≤ n) : ratExpression n / 9 ∉ atThree := by
  induction n using Nat.strong_induction_on with | h n ih =>
  intro h
  by_cases hsmall : n ≤ 3
  · apply third_not_mem
    rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    · convert h using 1
      norm_num [ratExpression, Finset.sum_range_succ]
    · convert atThree.sub_mem atThree.one_mem h using 1
      norm_num [ratExpression, Finset.sum_range_succ]
  by_cases hd : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hd
    apply ih m (by omega) (by omega)
    refine corrected_down (m := m) (by omega) ?_
    convert atThree.mul_mem (ofNat_mem atThree 3) h using 1
    ring
  have hi : powerSum n ∈ atThree := by
    convert atThree.add_mem (atThree.mul_mem (ofNat_mem atThree 9) h)
      (div_three_unit (ofNat_mem atThree 2) hd) using 1
    rw [corrected_sum n (by omega)]
    ring
  exact sum_third_not_mem (n / 3) (by omega) (sum_down hi)

/-- The reduced numerator at a multiple of three larger than three is
already nonzero modulo three. -/
theorem three_not_dvd_num {n : ℕ} (hn : 3 < n) (hd : 3 ∣ n) :
    ¬ (3 : ℤ) ∣ (ratExpression n).num := by
  obtain ⟨m, rfl⟩ := hd
  intro h
  exact ninth_not_mem m (by omega) (corrected_down (by omega) (num_div_three h))

/-- All multiples of three in the domain fail the proposed test. -/
theorem conjecture.variants.multiple_three_exclusion {n : ℕ} (hn : 3 < n) (hd : 3 ∣ n) :
    ¬ (ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)] := by
  intro h
  have hd' : (3 : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
  apply three_not_dvd_num hn hd
  refine dvd_trans ?_ (Int.modEq_zero_iff_dvd.mp h)
  rw [pow_two]
  exact dvd_mul_of_dvd_left hd' _

end OeisA108866
