/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section
namespace Kourovka.Problem16_22

def E (n : ℕ) (A : Type*) [CommRing A] : Subgroup (Matrix.SpecialLinearGroup (Fin n) A) :=
  Subgroup.closure
    {M | ∃ i j : Fin n, i ≠ j ∧ ∃ c : A,
      (M : Matrix (Fin n) (Fin n) A) = Matrix.transvection i j c}

theorem kourovka_16_22.variants.suslin :
    ∀ n : ℕ, 3 ≤ n → E n (LaurentPolynomial ℤ) = ⊤ := by
  sorry

end Kourovka.Problem16_22
