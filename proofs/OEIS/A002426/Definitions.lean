/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Mathlib

/-!
# Definitions from FormalConjectures/OEIS/2426.lean

The definitions are preserved verbatim. The original problem metadata and
unrelated declarations are omitted. See NOTICE for the source revision.
-/

@[expose] public section

namespace OeisA2426

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k

end OeisA2426
