/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

public section

namespace OeisA5258

open Polynomial

@[expose] noncomputable def aperyPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (((n.choose k) ^ 2 * ((n + k).choose k) : ℕ) : ℚ) * X ^ k

end OeisA5258

namespace OeisA5258

open Polynomial

theorem conjecture.variants.prime_power (p r : ℕ) (hp : p.Prime) (hr : 0 < r)
    (hw : ¬ 2 ^ p ≡ 2 [MOD p ^ 2]) : Irreducible (aperyPoly (p ^ r)) := by
  sorry

theorem conjecture.variants.two_pow (r : ℕ) (hr : 0 < r) :
    Irreducible (aperyPoly (2 ^ r)) := by
  sorry

end OeisA5258
