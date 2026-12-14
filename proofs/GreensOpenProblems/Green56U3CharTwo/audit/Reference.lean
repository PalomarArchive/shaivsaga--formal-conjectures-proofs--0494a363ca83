/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib
meta import Lean

@[expose] public section

set_option linter.unusedVariables false
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

noncomputable def multiplicativeDerivative {G : Type*} [AddGroup G] (h : G) (f : G → ℂ) : G → ℂ :=
  fun x ↦ f x * star (f (x + h))

namespace Green56

noncomputable def iterDeriv {G : Type*} [AddCommGroup G] :
    (k : ℕ) → (Fin k → G) → (G → ℂ) → (G → ℂ)
  | 0, _, f => f
  | k + 1, h, f => multiplicativeDerivative (h 0) (iterDeriv k (Fin.tail h) f)

noncomputable def gowersNormPow {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (f : G → ℂ) :
    ℝ :=
  (((Fintype.card G : ℂ) ^ (k + 1))⁻¹ * ∑ x : G, ∑ h : Fin k → G, iterDeriv k h f x).re

noncomputable def phaseCorrelation (p n : ℕ) [Fact p.Prime] (f : 𝔽 p n → ℂ)
    (ψ : MvPolynomial (Fin n) (ZMod p)) : ℝ :=
  ‖(1 / (p ^ n : ℂ)) * ∑ x : 𝔽 p n, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

end Green56

namespace ReferenceClaims

def claim1 (_ :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (f : 𝔽 2 n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ 3 ≤ Green56.gowersNormPow 3 f →
          ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
            c * δ ^ C ≤ Green56.phaseCorrelation 2 n f P
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `𝔽
  Lean.logInfo m!"𝔽 : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `multiplicativeDerivative
  Lean.logInfo m!"multiplicativeDerivative : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green56.iterDeriv
  Lean.logInfo m!"Green56.iterDeriv : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green56.gowersNormPow
  Lean.logInfo m!"Green56.gowersNormPow : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green56.phaseCorrelation
  Lean.logInfo m!"Green56.phaseCorrelation : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"Green56.green_56.variants.s_two_char_two : {info.type.bindingDomain!}"
