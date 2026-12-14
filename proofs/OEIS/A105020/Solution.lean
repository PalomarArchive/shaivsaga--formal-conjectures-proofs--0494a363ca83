/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Antidiagonal

/-!
# OEIS A105020. Prime half-sums and the Goldbach equivalence

The solution applies the supporting results to the stated targets.
-/

public section

namespace OeisA105020

theorem conjecture.variants.prime_half (n i j : ℕ) (hn : 1 ≤ n)
    (hi : a i = 2 * n + 1) (hj : a j = 2 * n + 3)
    (he : j = i + n + 1) (hp : (n + 1).Prime) :
    i < j - 1 ∧ j - 1 < j ∧ (a (j - 1)).IsSemiprime := by
  exact prime_last n i j hn hi hj he hp

theorem conjecture.variants.iff_goldbach :
    (∀ (n i j : ℕ), 1 ≤ n →
      a i = 2 * n + 1 →
      a j = 2 * n + 3 →
      j = i + n + 1 →
      ∃ (k : ℕ),
        i < k ∧
        k < j ∧
        (a k).IsSemiprime) ↔
    (∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) := by
  exact equivalence

end OeisA105020
