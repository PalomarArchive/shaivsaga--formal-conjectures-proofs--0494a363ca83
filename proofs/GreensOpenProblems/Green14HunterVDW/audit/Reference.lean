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
variable {α : Type*} [AddCommMonoid α]

def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

open Filter Set Topology

namespace Green14

def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

end Green14

namespace ReferenceClaims

open Filter Topology in
def claim1 (_ :
    ∃ c : ℝ, 0 < c ∧ ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
    (fun (r : ℕ) => Real.exp (c * (Real.log r)^(2 - o r))) =O[atTop] (fun r => (Green14.W 3 r : ℝ))
    ) : Unit := ()

open Filter Topology in
def claim2 (_ :
    ∃ c : ℝ, 0 < c ∧ ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
    (fun (r : ℕ) => Real.exp (c * (Real.log r)^(4/3 - o r))) =O[atTop] fun r => (Green14.W 3 r : ℝ)
    ) : Unit := ()

open Filter in
def claim3 (_ :
    (fun (r : ℕ) => (r : ℝ)^(2 - 1 / Real.log (Real.log r))) =O[atTop] (fun r => (Green14.W 3 r : ℝ))
    ) : Unit := ()

open Filter in
def claim4 (_ :
    (fun (r : ℕ) => ((r : ℝ) / Real.log r)^2) =O[atTop] (fun r => (Green14.W 3 r : ℝ))
    ) : Unit := ()

open Filter in
def claim5 (_ :
    ¬ (fun r => (Green14.W 3 r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ 2
    ) : Unit := ()

open Filter in
def claim6 (_ :
    ¬ ∃ d : ℕ, (fun r => (Green14.W 3 r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ d
    ) : Unit := ()

open Filter in
def claim7 (_ :
    ¬ ∀ k ≥ 4, ∃ d : ℕ, (fun r => (Green14.W k r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ d
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Set.IsAPOfLengthWith
  Lean.logInfo m!"Set.IsAPOfLengthWith : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Set.IsAPOfLength
  Lean.logInfo m!"Set.IsAPOfLength : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green14.mixedMonoAPGuaranteeSet
  Lean.logInfo m!"Green14.mixedMonoAPGuaranteeSet : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green14.W
  Lean.logInfo m!"Green14.W : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"Green14.green_14_lower_bound_hunter : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim2
  Lean.logInfo m!"Green14.green_14_lower_bound_green : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim3
  Lean.logInfo m!"Green14.green_14_lower_bound_brown_landman_robertson : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim4
  Lean.logInfo m!"Green14.green_14_lower_bound_li_shu : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim5
  Lean.logInfo m!"Green14.green_14_quadratic : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim6
  Lean.logInfo m!"Green14.green_14_polynomial_k_eq_3 : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim7
  Lean.logInfo m!"Green14.green_14_polynomial : {info.type.bindingDomain!}"
