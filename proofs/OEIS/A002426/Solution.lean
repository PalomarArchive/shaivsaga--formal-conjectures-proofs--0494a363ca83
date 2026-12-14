/-
Copyright 2026 Markus Pattung.
Released under the MIT license. See LICENSE.
-/
module

public import Trinomial

/-!
# OEIS A002426. Prime-square dilation of central trinomial coefficients

The solution applies the supporting results to the stated targets.
-/

public section

namespace OeisA2426

theorem conjecture.variants.prime_dilation (p m : ℕ)
    (hp : p.Prime) (h : 3 < p) :
    a (m * p) ≡ a m [MOD p ^ 2] := by
  exact dilation p m hp h

end OeisA2426
