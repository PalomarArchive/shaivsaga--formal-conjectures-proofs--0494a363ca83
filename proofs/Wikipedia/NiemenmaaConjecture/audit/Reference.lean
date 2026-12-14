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

namespace NiemenmaaConjecture

universe u

structure IsLoop (Q : Type*) [Mul Q] [One Q] : Prop where
  one_mul : ∀ x : Q, 1 * x = x
  mul_one : ∀ x : Q, x * 1 = x
  leftMul_bijective : ∀ a : Q, Function.Bijective (a * ·)
  rightMul_bijective : ∀ a : Q, Function.Bijective (· * a)

noncomputable def loopMltGroup (Q : Type*) [Mul Q] [One Q] (hQ : IsLoop Q) :
    Subgroup (Equiv.Perm Q) :=
  Subgroup.closure
    ({Equiv.ofBijective (a * ·) (hQ.leftMul_bijective a) | a : Q} ∪
      {Equiv.ofBijective (· * a) (hQ.rightMul_bijective a) | a : Q})

noncomputable def loopInnGroup (Q : Type*) [Mul Q] [One Q] (hQ : IsLoop Q) :
    Subgroup (Equiv.Perm Q) :=
  loopMltGroup Q hQ ⊓ MulAction.stabilizer (Equiv.Perm Q) (1 : Q)

def loopCenter (Q : Type*) [Mul Q] [One Q] : Set Q :=
  {z : Q | (∀ x : Q, z * x = x * z) ∧
    ∀ x y : Q,
      z * (x * y) = (z * x) * y ∧
      x * (z * y) = (x * z) * y ∧
      x * (y * z) = (x * y) * z}

def IsCentrallyNilpotentLoopLe : ℕ → ∀ (Q : Type u) [Mul Q] [One Q], Prop
  | 0, Q, _, _ => IsLoop Q ∧ Subsingleton Q
  | c + 1, Q, _, _ =>
      IsLoop Q ∧ ∃ (Q' : Type u) (_ : Mul Q') (_ : One Q') (f : Q →ₙ* Q'),
        Function.Surjective f ∧
          (∀ x : Q, f x = 1 → x ∈ loopCenter Q) ∧
          @IsCentrallyNilpotentLoopLe c Q' _ _

end NiemenmaaConjecture

namespace ReferenceClaims

def claim1 (_ :
    ∃ (Q : Type) (_ : Finite Q) (_ : Mul Q) (_ : One Q) (hQ : NiemenmaaConjecture.IsLoop Q),
      (∀ σ τ : NiemenmaaConjecture.loopInnGroup Q hQ, σ * τ = τ * σ) ∧
      NiemenmaaConjecture.IsCentrallyNilpotentLoopLe 3 Q ∧
      ¬ NiemenmaaConjecture.IsCentrallyNilpotentLoopLe 2 Q
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `NiemenmaaConjecture.loopMltGroup
  Lean.logInfo m!"NiemenmaaConjecture.loopMltGroup : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `NiemenmaaConjecture.loopInnGroup
  Lean.logInfo m!"NiemenmaaConjecture.loopInnGroup : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `NiemenmaaConjecture.loopCenter
  Lean.logInfo m!"NiemenmaaConjecture.loopCenter : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `NiemenmaaConjecture.IsCentrallyNilpotentLoopLe
  Lean.logInfo m!"NiemenmaaConjecture.IsCentrallyNilpotentLoopLe : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"NiemenmaaConjecture.csorgo_abelian_inner_mapping_class_three : {info.type.bindingDomain!}"
