/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Released under the Apache 2.0 license.
Adapted from Formal Conjectures under Apache 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib

/-!
# Reversal and a translated Eisenstein criterion

The endpoint coefficients survive modulo the prime square. A criterion for
translated reciprocals transports irreducibility back to the rational polynomial.

*References:*
- [A005258](https://oeis.org/A005258)
-/

public section

namespace OeisA5258

open Polynomial

/-- The Apéry polynomial over the rationals. -/
@[expose] noncomputable def aperyPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (((n.choose k) ^ 2 * ((n + k).choose k) : ℕ) : ℚ) * X ^ k

/-- The same coefficients before extension of scalars. -/
@[expose] noncomputable def aperyZ (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (((n.choose k) ^ 2 * ((n + k).choose k) : ℕ) : ℤ) * X ^ k

private theorem aperyZ_coeff (n k : ℕ) :
    (aperyZ n).coeff k = (((n.choose k) ^ 2 * (n + k).choose k : ℕ) : ℤ) := by
  simp only [aperyZ, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (show n < k by omega), zero_pow (by decide : 2 ≠ 0),
      zero_mul, Nat.cast_zero]

theorem aperyZ_coeff_zero (n : ℕ) : (aperyZ n).coeff 0 = 1 := by
  simp [aperyZ_coeff]

private theorem aperyZ_coeff_top (n : ℕ) : (aperyZ n).coeff n = ((n + n).choose n : ℤ) := by
  rw [aperyZ_coeff, Nat.choose_self, one_pow, one_mul]

private theorem aperyZ_degree (n : ℕ) : (aperyZ n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [aperyZ_coeff, Nat.choose_eq_zero_of_lt hk, zero_pow (by decide : 2 ≠ 0),
      zero_mul, Nat.cast_zero]
  · rw [aperyZ_coeff_top]
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right n n)).ne'

theorem aperyZ_reverse_degree (n : ℕ) : (aperyZ n).reverse.natDegree = n := by
  have h : (aperyZ n).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [aperyZ_coeff_zero]; exact one_ne_zero))
  rw [reverse_natDegree, aperyZ_degree, h, Nat.sub_zero]

theorem aperyZ_reverse_monic (n : ℕ) : (aperyZ n).reverse.Monic := by
  rw [Monic.def, leadingCoeff, aperyZ_reverse_degree, coeff_reverse, aperyZ_degree,
    revAt_le le_rfl, Nat.sub_self, aperyZ_coeff_zero]

private theorem choose_sq_zero (p r k : ℕ) [Fact p.Prime] (hk : k ≠ 0) (hne : k ≠ p ^ r) :
    (((p ^ r).choose k ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := by
  have hp : p.Prime := Fact.out
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd (hp.dvd_choose_pow hk hne) 2)

/-- Vandermonde's identity leaves only the two endpoint squares modulo $p^2$. -/
private theorem central_mod_sq (p r : ℕ) [Fact p.Prime] (hn : 0 < p ^ r) :
    ((p ^ r + p ^ r).choose (p ^ r) : ZMod (p ^ 2)) = 2 := by
  rw [← two_mul, ← Nat.sum_range_choose_sq, Nat.cast_sum, Finset.sum_range_succ,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · rw [Nat.choose_zero_right, Nat.choose_self, one_pow, Nat.cast_one, one_add_one_eq_two]
  · intro k hk hk0
    exact choose_sq_zero p r k hk0 (Finset.mem_range.mp hk).ne

/-- Reversing over the integers preserves the degree before reduction modulo $p^2$. -/
theorem aperyZ_reverse_mod (p r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    (aperyZ (p ^ r)).reverse.map (Int.castRingHom (ZMod (p ^ 2))) =
      X ^ (p ^ r) + C (2 : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  have hn : 0 < p ^ r := lt_trans Nat.zero_lt_one (one_lt_pow₀ hp.one_lt hr.ne')
  have hmap : (aperyZ (p ^ r)).map (Int.castRingHom (ZMod (p ^ 2))) =
      1 + C (2 : ZMod (p ^ 2)) * X ^ (p ^ r) := by
    apply Polynomial.ext
    intro k
    rw [coeff_map, coeff_add, coeff_one, coeff_C_mul_X_pow]
    by_cases hk : k = 0
    · subst k
      rw [aperyZ_coeff_zero, map_one, ite_eq_left rfl, ite_eq_right hn.ne, add_zero]
    rw [ite_eq_right hk, zero_add]
    by_cases hne : k = p ^ r
    · subst k
      rw [aperyZ_coeff_top, map_natCast, ite_eq_left rfl, central_mod_sq p r hn]
    rw [ite_eq_right hne, aperyZ_coeff, map_natCast, Nat.cast_mul, choose_sq_zero p r k hk hne,
      zero_mul]
  rw [reverse, aperyZ_degree, ← reflect_map, hmap, reflect_add, reflect_one,
    reflect_C_mul_X_pow, revAt_le le_rfl, Nat.sub_self, pow_zero, mul_one]

/-- A nonzero constant term ensures that reversal preserves degree. A factor
whose reverse is a unit must already be constant and equal to its reverse. -/
private theorem unit_of_reverse_unit (g : ℤ[X]) (hg : g.coeff 0 ≠ 0)
    (hu : IsUnit g.reverse) : IsUnit g := by
  have hdeg := natDegree_eq_zero_of_isUnit hu
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hg), Nat.sub_zero] at hdeg
  have heq : g.reverse = g := by
    rw [eq_C_of_natDegree_eq_zero hdeg, reverse_C]
  rwa [heq] at hu

/-- Apply Eisenstein to the translated reciprocal, undo translation and
reversal, then pass from the primitive integral polynomial to the rationals. -/
theorem shifted_reverse_irreducible (f : ℤ[X]) (p n : ℕ) [Fact p.Prime]
    (hf : f.coeff 0 = 1) (hm : f.reverse.Monic) (hd : f.reverse.natDegree = n)
    (hn : 0 < n)
    (hmod : (taylor (-2) f.reverse).map (Int.castRingHom (ZMod p)) = X ^ n)
    (hconst : (((taylor (-2) f.reverse).coeff 0 : ℤ) : ZMod (p ^ 2)) ≠ 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  let g := taylor (-2) f.reverse
  have hdeg : g.natDegree = n := (natDegree_taylor f.reverse (-2)).trans hd
  have hg : g.Monic := by
    change (taylor (-2) f.reverse).leadingCoeff = 1
    rw [leadingCoeff_taylor, hm.leadingCoeff]
  have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))
  have he : g.IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
    refine hg.isEisensteinAt_of_mem_of_notMem hP.ne_top ?_ ?_
    · intro i hi
      rw [hdeg] at hi
      have hcoeff : (g.map (Int.castRingHom (ZMod p))).coeff i =
          ((X : (ZMod p)[X]) ^ n).coeff i :=
        congrArg (fun q : (ZMod p)[X] => q.coeff i) hmod
      rw [coeff_map, Int.coe_castRingHom, coeff_X_pow, ite_eq_right hi.ne] at hcoeff
      exact Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcoeff)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← Nat.cast_pow]
      exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hconst
  have hr : Irreducible (taylorEquiv (-2 : ℤ) f.reverse) :=
    he.irreducible hP hg.isPrimitive (by rw [hdeg]; exact hn)
  rw [MulEquiv.irreducible_iff] at hr
  have hpos : 0 < f.natDegree := by
    rw [← hd] at hn
    exact hn.trans_le f.reverse_natDegree_le
  have hi : Irreducible f := by
    refine ⟨not_isUnit_of_natDegree_pos f hpos, ?_⟩
    intro a b hab
    have h₀ : a.coeff 0 * b.coeff 0 = 1 := by rw [← mul_coeff_zero, ← hab, hf]
    have hrab : f.reverse = a.reverse * b.reverse := by rw [hab, reverse_mul_of_domain]
    exact (hr.isUnit_or_isUnit hrab).imp
      (unit_of_reverse_unit a (left_ne_zero_of_mul_eq_one h₀))
      (unit_of_reverse_unit b (right_ne_zero_of_mul_eq_one h₀))
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hi.isPrimitive hpos.ne')).mp hi

end OeisA5258
