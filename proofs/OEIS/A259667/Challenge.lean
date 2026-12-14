/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

public section

namespace OeisA259667

open Nat

@[expose] def a (n : ℕ) : ℕ :=
  _root_.catalan n % 6

end OeisA259667

namespace OeisA259667

open Nat

theorem mersenne_residue (k : ℕ) :
    a (2 ^ k - 1) = if 2 ∈ Nat.digits 3 (2 ^ k - 1) then 3
      else if k = 0 ∨ Odd k then 1 else 5 := by
  sorry

theorem conjectures_iff_ternary :
    ((∀ k : ℕ, a (2 ^ k - 1) = 1 ↔ k = 0 ∨ k = 1 ∨ k = 5) ∧
     (∀ k : ℕ, a (2 ^ k - 1) = 5 ↔ k = 2 ∨ k = 8)) ↔
    ∀ k : ℕ, 8 < k → 2 ∈ Nat.digits 3 (2 ^ k - 1) := by
  sorry

theorem exceptional_count (u m : ℕ) :
    ((Finset.range (2 * 3 ^ m)).filter
      (fun i => a (2 ^ (u + i) - 1) ≠ 3)).card ≤ 2 ^ (m + 1) := by
  sorry

end OeisA259667
