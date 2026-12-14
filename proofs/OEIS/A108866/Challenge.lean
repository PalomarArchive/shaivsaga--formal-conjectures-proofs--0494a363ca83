/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

public section

namespace OeisA108866

@[expose] noncomputable def ratExpression (n : ℕ) : ℚ :=
  if n > 0 then
    (-2 : ℚ) / (n : ℚ) + ∑ i ∈ (Finset.range n), (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)
  else
    0

end OeisA108866

namespace OeisA108866

theorem conjecture.variants.prime_direction {p : ℕ} (hp : 3 < p) (hprime : p.Prime) :
    (ratExpression p).num ≡ 0 [ZMOD (p ^ 2 : ℤ)] := by
  sorry

theorem odd_num_of_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    Odd (ratExpression n).num := by
  sorry

theorem conjecture.variants.even_exclusion {n : ℕ} (hn : 0 < n) (he : Even n) :
    ¬ (ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)] := by
  sorry

theorem three_not_dvd_num {n : ℕ} (hn : 3 < n) (hd : 3 ∣ n) :
    ¬ (3 : ℤ) ∣ (ratExpression n).num := by
  sorry

theorem conjecture.variants.multiple_three_exclusion {n : ℕ} (hn : 3 < n) (hd : 3 ∣ n) :
    ¬ (ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)] := by
  sorry

end OeisA108866
