/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Mathlib
meta import Lean

@[expose] public section

set_option linter.unusedVariables false

/-!
# Independently elaborated reference propositions

The reference imports only Mathlib. Each declaration below is a proposition,
so the statement comparison requires no assumption of its truth.
-/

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

def referenceClaim1 : Prop :=
  ∀ (n i j : ℕ) (hn : 1 ≤ n)
    (hi : a i = 2 * n + 1) (hj : a j = 2 * n + 3)
    (he : j = i + n + 1) (hp : (n + 1).Prime),
    i < j - 1 ∧ j - 1 < j ∧ (a (j - 1)).IsSemiprime

def referenceClaim2 : Prop :=
  (∀ (n i j : ℕ), 1 ≤ n →
      a i = 2 * n + 1 →
      a j = 2 * n + 3 →
      j = i + n + 1 →
      ∃ (k : ℕ),
        i < k ∧
        k < j ∧
        (a k).IsSemiprime) ↔
    (∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m)

end OeisA105020

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA105020.triangularNumber
  Lean.logInfo m!"OeisA105020.triangularNumber : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA105020.antidiagonalIndex
  Lean.logInfo m!"OeisA105020.antidiagonalIndex : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA105020.a
  Lean.logInfo m!"OeisA105020.a : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA105020.referenceClaim1
  Lean.logInfo m!"OeisA105020.conjecture.variants.prime_half : {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA105020.referenceClaim2
  Lean.logInfo m!"OeisA105020.conjecture.variants.iff_goldbach : {info.value}"
