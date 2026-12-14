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

section DiagonalSubgroups

open Matrix
open scoped MatrixGroups

variable (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R]

def Matrix.GeneralLinearGroup.diagonalHom : (n → Rˣ) →* GeneralLinearGroup n R where
  toFun := fun d ↦ ⟨Matrix.diagonal (fun i ↦ d i), Matrix.diagonal (fun i ↦ (d i).inv), by simp, by simp⟩
  map_mul' x y := by ext; simp [-mul_diagonal, -diagonal_mul]
  map_one' := by ext; simp

def Matrix.GeneralLinearGroup.diagonalSubgroup : Subgroup (GeneralLinearGroup n R) :=
  Subgroup.map (Matrix.GeneralLinearGroup.diagonalHom n R) ⊤

def Matrix.SpecialLinearGroup.diagonalSubgroup : Subgroup (SpecialLinearGroup n R) :=
  (Matrix.GeneralLinearGroup.diagonalSubgroup n R).comap Matrix.SpecialLinearGroup.toGL

end DiagonalSubgroups

namespace Margulis

open Matrix SpecialLinearGroup
open scoped MatrixGroups Polynomial LaurentSeries

universe u

section FunctionFieldDiagonalOrbit

variable (F : Type u) [Field F] [Fintype F]

noncomputable def polyToLaurent : F[X] →+* F⸨X⸩ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) 1)

end FunctionFieldDiagonalOrbit

end Margulis

namespace ReferenceClaims

section Claim1
universe u
open Matrix SpecialLinearGroup
open scoped MatrixGroups Polynomial LaurentSeries
def claim1 (_ :
    ∀ (F : Type u) [Field F] [Fintype F]
      (hchar : ringChar F ∈ ({3, 5, 7, 11} : Finset ℕ)),
    ∃ z : SL(4, F⸨X⸩) ⧸ (Matrix.SpecialLinearGroup.map (Margulis.polyToLaurent F)).range,
      IsCompact (closure (MulAction.orbit (diagonalSubgroup (Fin 4) (F⸨X⸩)) z)) ∧
      ¬ IsClosed (MulAction.orbit (diagonalSubgroup (Fin 4) (F⸨X⸩)) z)
    ) : Unit := ()
end Claim1

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Matrix.GeneralLinearGroup.diagonalHom
  Lean.logInfo m!"Matrix.GeneralLinearGroup.diagonalHom : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Matrix.GeneralLinearGroup.diagonalSubgroup
  Lean.logInfo m!"Matrix.GeneralLinearGroup.diagonalSubgroup : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Matrix.SpecialLinearGroup.diagonalSubgroup
  Lean.logInfo m!"Matrix.SpecialLinearGroup.diagonalSubgroup : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Margulis.polyToLaurent
  Lean.logInfo m!"Margulis.polyToLaurent : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"Margulis.huang_shi_theorem_1_2 : {info.type.bindingDomain!}"
