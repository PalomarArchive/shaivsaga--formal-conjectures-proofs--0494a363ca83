/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Mathlib

/-!
# Definitions from FormalConjectures/OEIS/105020.lean

The definitions are preserved verbatim. The original problem metadata and
unrelated declarations are omitted. See NOTICE for the source revision.
-/

@[expose] public section

namespace OeisA105020

def triangularNumber (c : ℕ) : ℕ := Nat.choose (c + 1) 2

def antidiagonalIndex (n : ℕ) : ℕ :=
  (Nat.sqrt (8 * n + 1) - 1) / 2

def a (n : ℕ) : ℕ :=
  let c := antidiagonalIndex n
  let k := n - triangularNumber c
  let i := c - k
  let m := c + 1
  m^2 - i^2

end OeisA105020
