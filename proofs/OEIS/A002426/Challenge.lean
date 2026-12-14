/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Original proofs under the MIT license.
Adapted from Formal Conjectures for standalone verification.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Mathlib

/-!
# Prime-square dilation of central trinomial coefficients

Write D(F) for the polynomial obtained by taking every p-th coefficient of
F^p, starting at the constant term. Over ℤ/(p²) the difference D(F) - F
satisfies the product rule. The polynomials X - 1 and X^3 - 1 are fixed by
D when p > 3 is prime. Cancelling the monic factor X - 1 proves that D also
fixes 1 + X + X² and hence every power of that trinomial.

The case m = 1 is the congruence attributed to Zhi-Wei Sun in the OEIS
A002426 entry (30 November 2016).
-/

public section

open Polynomial

namespace OeisA2426

@[expose] def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k

/-- The central coefficient of the trinomial is the defining binomial sum. -/
private theorem central_coeff (R : Type*) [CommRing R] (n : ℕ) :
    ((1 + X ^ 2 + X : R[X]) ^ n).coeff n = (a n : R) := by
  have even_coeff (j : ℕ) : ((1 + X ^ 2 : R[X]) ^ j).coeff j =
      if 2 ∣ j then (j.choose (j / 2) : R) else 0 := by
    have e := coeff_expand (R := R) (by decide : 0 < 2) ((1 + X) ^ j) j
    rw [map_pow, map_add, map_one, expand_X, coeff_one_add_X_pow] at e
    exact e
  rw [add_pow, finsetSum_coeff]
  calc
    _ = ∑ j ∈ Finset.range (n + 1),
        if 2 ∣ j then (n.choose j : R) * (j.choose (j / 2) : R) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [coeff_mul_natCast, coeff_mul_X_pow', if_pos (Nat.sub_le n j),
        Nat.sub_sub_self hj', even_coeff, mul_comm, mul_ite, mul_zero]
    _ = _ := by
      rw [← Finset.sum_filter, a, Nat.cast_sum]
      symm
      refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right _ _⟩
      · intro k₁ _ k₂ _ he
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
      · intro j hj
        obtain ⟨hj', k, rfl⟩ := Finset.mem_filter.mp hj
        have hk := Finset.mem_range.mp hj'
        exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · intro k _
        rw [Nat.cast_mul, Nat.mul_div_cancel_left k (by decide : 0 < 2)]

/-- Reduction modulo p turns a p-th power into expansion by p. -/
private theorem defect_dvd {p : ℕ} (hp : p.Prime) (F : Polynomial (ZMod (p ^ 2))) :
    C (p : ZMod (p ^ 2)) ∣ F ^ p - expand _ p F := by
  letI : Fact p.Prime := ⟨hp⟩
  let ρ := ZMod.castHom (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (ZMod p)
  have vanish : (F ^ p - expand _ p F).map ρ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand,
      ← map_frobenius_expand p, ZMod.frobenius_zmod, Polynomial.map_id, sub_self]
  have dvd_of_reduction (x : ZMod (p ^ 2)) (hx : ρ x = 0) :
      (p : ZMod (p ^ 2)) ∣ x := by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨(y : ZMod (p ^ 2)), ?_⟩
    rw [hy, Int.cast_mul, Int.cast_natCast]
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply dvd_of_reduction
  rw [← coeff_map, vanish, coeff_zero]

/-- The two errors in replacing a power by an expansion multiply to zero.
After contraction this gives the product rule for D minus the identity. -/
private theorem product_rule {p : ℕ} (hp : p.Prime) (F G : Polynomial (ZMod (p ^ 2))) :
    contract p ((F * G) ^ p) + F * G =
      contract p (F ^ p) * G + contract p (G ^ p) * F := by
  have vanishing : (F ^ p - expand _ p F) * (G ^ p - expand _ p G) = 0 := by
    obtain ⟨f, hf⟩ := defect_dvd hp F
    obtain ⟨g, hg⟩ := defect_dvd hp G
    rw [hf, hg, mul_mul_mul_comm, ← sq, ← C_pow,
      ZMod.natCast_pow_eq_zero_of_le p (le_refl 2), C_0, zero_mul]
  have before_contraction : (F * G) ^ p + expand _ p (F * G) =
      F ^ p * expand _ p G + G ^ p * expand _ p F := by
    rw [mul_pow, map_mul, ← sub_eq_zero]
    calc
      _ = (F ^ p - expand _ p F) * (G ^ p - expand _ p G) := by ring
      _ = 0 := vanishing
  have e := congrArg (contract p) before_contraction
  rw [contract_add hp.ne_zero, contract_expand p hp.ne_zero, contract_add hp.ne_zero,
    contract_mul_expand hp.ne_zero, contract_mul_expand hp.ne_zero] at e
  exact e

/-- Expansion by d commutes with contraction by p when d and p are coprime. -/
private theorem commute_contract {R : Type*} [CommRing R] {p d : ℕ}
    (hp : p ≠ 0) (hd : 0 < d) (hc : d.Coprime p) (F : R[X]) :
    contract p (expand R d F) = expand R d (contract p F) := by
  ext n
  rw [coeff_contract hp]
  by_cases h : d ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [mul_assoc, coeff_expand_mul' hd, coeff_expand_mul' hd, coeff_contract hp]
  · have hn : ¬ d ∣ n * p := fun e => h (hc.dvd_of_dvd_mul_right e)
    rw [coeff_expand hd, if_neg hn, coeff_expand hd, if_neg h]

/-- Only the constant and leading terms survive contraction of (X - 1)^p. -/
private theorem fixed_linear (R : Type*) [CommRing R] {p : ℕ} (hp : p ≠ 0) (ho : Odd p) :
    contract p ((X - 1 : R[X]) ^ p) = X - 1 := by
  have e : (X - 1 : R[X]) ^ p = (X + C (-1 : R)) ^ p := by
    rw [C_neg, C_1, sub_eq_add_neg]
  ext j
  rw [coeff_contract hp, e, coeff_X_add_C_pow, coeff_sub, coeff_X, coeff_one]
  by_cases h₀ : j = 0
  · subst j
    rw [zero_mul, Nat.sub_zero, ho.neg_one_pow]
    simp
  by_cases h₁ : j = 1
  · subst j
    simp
  have hgt : p < j * p := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < j by omega)
      (Nat.pos_of_ne_zero hp)
  rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero,
    if_neg (Ne.symm h₁), if_neg h₀, sub_zero]

private theorem fixed_trinomial {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    contract p ((1 + X ^ 2 + X : Polynomial (ZMod (p ^ 2))) ^ p) = 1 + X ^ 2 + X := by
  let F : Polynomial (ZMod (p ^ 2)) := 1 + X ^ 2 + X
  let G : Polynomial (ZMod (p ^ 2)) := X - 1
  have hg : contract p (G ^ p) = G :=
    fixed_linear _ hp.ne_zero (hp.odd_of_ne_two (by omega))
  have hfg : contract p ((F * G) ^ p) = F * G := by
    have product : F * G = expand _ 3 G := by
      dsimp only [F, G]
      rw [map_sub, expand_X, map_one]
      ring
    have hc : Nat.Coprime 3 p :=
      (Nat.coprime_of_lt_prime (by decide : (3 : ℕ) ≠ 0) h hp).symm
    rw [product, ← map_pow, commute_contract hp.ne_zero (by decide : 0 < 3) hc, hg]
  have e := product_rule hp F G
  rw [hfg, hg, mul_comm G F] at e
  have hmonic : G.Monic := by
    simpa only [C_1] using monic_X_sub_C (1 : ZMod (p ^ 2))
  exact hmonic.isRegular.right (add_right_cancel e.symm)

/-- The product rule propagates a fixed point to all its powers. -/
private theorem fixed_power {p : ℕ} (hp : p.Prime) (F : Polynomial (ZMod (p ^ 2)))
    (hF : contract p (F ^ p) = F) (m : ℕ) :
    contract p ((F ^ m) ^ p) = F ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, one_pow]
    simpa only [C_1] using contract_C p (1 : ZMod (p ^ 2))
  | succ m ih =>
    have e := product_rule hp (F ^ m) F
    rw [ih, hF, mul_comm F (F ^ m)] at e
    rw [pow_succ F m]
    exact add_right_cancel e

/-- Multiplying the index by a prime greater than three preserves the central
trinomial coefficient modulo the square of that prime. -/
theorem dilation (p m : ℕ) (hp : p.Prime) (h : 3 < p) :
    a (m * p) ≡ a m [MOD p ^ 2] := by
  have e := fixed_power hp _ (fixed_trinomial hp h) m
  rw [← ZMod.natCast_eq_natCast_iff, ← central_coeff (ZMod (p ^ 2)) (m * p),
    ← central_coeff (ZMod (p ^ 2)) m, pow_mul, ← coeff_contract hp.ne_zero, e]

theorem conjecture.variants.prime_dilation (p m : ℕ)
    (hp : p.Prime) (h : 3 < p) :
    a (m * p) ≡ a m [MOD p ^ 2] :=
  dilation p m hp h

end OeisA2426
