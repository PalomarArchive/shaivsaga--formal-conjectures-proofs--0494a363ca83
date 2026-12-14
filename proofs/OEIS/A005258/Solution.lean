/-
Copyright 2026 Markus Pattung.
Released under the MIT license. See LICENSE.
-/
module

public import AperyIntegral

/-!
# Irreducible Apéry polynomials at prime powers

Reversing the integral polynomial and translating by $-2$ yields an Eisenstein
polynomial whenever the prime satisfies a congruence modulo its square.

*References:*
- [A005258](https://oeis.org/A005258)
-/

public section

namespace OeisA5258

open Polynomial

/-- Fermat's congruence can be lifted one step by raising both sides to the
$p$-th power. In particular $x^{p^r}$ stabilizes modulo $p^2$ for $r>0$. -/
private theorem stable_pow (p r : ℕ) [Fact p.Prime] (hr : 0 < r) (x : ℤ) :
    (x : ZMod (p ^ 2)) ^ (p ^ r) = (x : ZMod (p ^ 2)) ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have h : x ≡ x ^ (p ^ m) [SMOD I] := by
    rw [SModEq.sub_mem, show I = Ideal.span {(p : ℤ)} from rfl, Ideal.mem_span_singleton]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp
    rw [Int.cast_pow, ZMod.pow_card_pow]
  have hpI : (p : ℤ) ∈ I := Ideal.mem_span_singleton.mpr (dvd_refl _)
  have h' : x ^ p ≡ (x ^ (p ^ m)) ^ p [SMOD I ^ 2] := by
    rw [pow_two]
    exact h.pow_mul_of_le hpI le_rfl
  rw [SModEq.sub_mem, show I = Ideal.span {(p : ℤ)} from rfl,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← Int.natCast_pow] at h'
  have he := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p ^ 2)).mpr h'
  rw [Int.cast_pow, Int.cast_pow, Int.cast_pow] at he
  rw [pow_succ p m, pow_mul]
  exact he

/-- The prime-square obstruction for the shift by $-2$. -/
private theorem shift_nonzero (p : ℕ) [Fact p.Prime]
    (hw : ¬ 2 ^ p ≡ 2 [MOD p ^ 2]) : (-2 : ZMod (p ^ 2)) ^ p + 2 ≠ 0 := by
  rcases (Fact.out : Nat.Prime p).eq_two_or_odd' with hp | hp
  · subst p
    decide
  rw [hp.neg_pow, neg_add_eq_sub, ne_eq, sub_eq_zero]
  intro h
  apply hw
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat]
  exact h.symm

private theorem reverse_mod_p (p r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    (aperyZ (p ^ r)).reverse.map (Int.castRingHom (ZMod p)) = X ^ (p ^ r) + C 2 := by
  let φ := ZMod.castHom (show p ∣ p ^ 2 from dvd_pow_self p (by decide)) (ZMod p)
  have hφ : φ.comp (Int.castRingHom (ZMod (p ^ 2))) = Int.castRingHom (ZMod p) :=
    Subsingleton.elim _ _
  have h := congrArg (Polynomial.map φ) (aperyZ_reverse_mod p r hr)
  rw [Polynomial.map_map, hφ, Polynomial.map_add, Polynomial.map_pow, map_X, map_C,
    map_ofNat] at h
  exact h

/-- Frobenius turns the translated reciprocal into a pure power modulo $p$. -/
private theorem translated_mod_p (p r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    (taylor (-2) (aperyZ (p ^ r)).reverse).map (Int.castRingHom (ZMod p)) =
      X ^ (p ^ r) := by
  rw [map_taylor, reverse_mod_p p r hr, map_neg, map_ofNat, map_add,
    taylor_X_pow, taylor_C, add_pow_char_pow _ _ p r, ← map_pow, ZMod.pow_card_pow,
    map_neg, neg_add_cancel_right]

private theorem translated_constant (p r : ℕ) [Fact p.Prime] (hr : 0 < r)
    (hw : ¬ 2 ^ p ≡ 2 [MOD p ^ 2]) :
    (((taylor (-2) (aperyZ (p ^ r)).reverse).coeff 0 : ℤ) : ZMod (p ^ 2)) ≠ 0 := by
  change (Int.castRingHom (ZMod (p ^ 2)))
    ((taylor (-2) (aperyZ (p ^ r)).reverse).coeff 0) ≠ 0
  rw [← coeff_map, map_taylor, aperyZ_reverse_mod p r hr, taylor_coeff_zero,
    eval_add, eval_pow, eval_X, eval_C, Int.coe_castRingHom, stable_pow p r hr]
  simpa only [Int.cast_neg, Int.cast_ofNat] using shift_nonzero p hw

private theorem map_aperyZ (n : ℕ) :
    (aperyZ n).map (Int.castRingHom ℚ) = aperyPoly n := by
  simp only [aperyZ, aperyPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, map_X, Int.coe_castRingHom, Int.cast_natCast]

/-- Sun's Apéry polynomial is irreducible at each positive power of a
prime $p$ satisfying $2^p \not\equiv 2 \pmod {p^2}$. -/
theorem conjecture.variants.prime_power (p r : ℕ) (hp : p.Prime) (hr : 0 < r)
    (hw : ¬ 2 ^ p ≡ 2 [MOD p ^ 2]) : Irreducible (aperyPoly (p ^ r)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← map_aperyZ]
  exact shifted_reverse_irreducible _ p (p ^ r) (aperyZ_coeff_zero _)
    (aperyZ_reverse_monic _) (aperyZ_reverse_degree _) (pow_pos hp.pos _)
    (translated_mod_p p r hr) (translated_constant p r hr hw)

/-- In particular all positive powers of two are covered. -/
theorem conjecture.variants.two_pow (r : ℕ) (hr : 0 < r) :
    Irreducible (aperyPoly (2 ^ r)) :=
  conjecture.variants.prime_power 2 r Nat.prime_two hr (by decide)

end OeisA5258
