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

inductive VPLetter
  | call
  | int
  | ret
  deriving DecidableEq

structure VPA (α : Type*) (σ : Type*) (Γ : Type*) where
  kind : α → VPLetter
  start : Set σ
  accept : Set σ
  call : σ → α → Set (σ × Γ)
  int : σ → α → Set σ
  ret : σ → α → Option Γ → Set σ

namespace VPA

variable {α σ Γ : Type*} (M : VPA α σ Γ)

def Step : σ × List Γ → α → σ × List Γ → Prop
  | (p, s), a, (q, t) =>
    match M.kind a, s with
    | .call, _ => ∃ γ, (q, γ) ∈ M.call p a ∧ t = γ :: s
    | .int, _ => q ∈ M.int p a ∧ t = s
    | .ret, [] => q ∈ M.ret p a none ∧ t = []
    | .ret, γ :: s' => q ∈ M.ret p a (some γ) ∧ t = s'

def Run : σ × List Γ → List α → σ × List Γ → Prop
  | c, [], d => d = c
  | c, a :: w, d => ∃ e, M.Step c a e ∧ Run e w d

def accepts : Language α :=
  {w | ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept}

end VPA

namespace Language

variable {α : Type*}

def IsVPLOver (kind : α → VPLetter) (L : Language α) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : VPA α σ Γ), M.kind = kind ∧ M.accepts = L

end Language

namespace VPLGroups

variable {G : Type*} [Group G]

def letterVal {X : Set G} (a : X × Bool) : G :=
  if a.2 then a.1 else (a.1 : G)⁻¹

def letterInv {X : Set G} (a : X × Bool) : X × Bool :=
  (a.1, !a.2)

def proj (X : Set G) (w : List (X × Bool)) : G :=
  (w.map letterVal).prod

def preimage (X : Set G) (S : Set G) : Language (X × Bool) :=
  {w | proj X w ∈ S}

def IsSymmetric {X : Set G} (kind : X × Bool → VPLetter) : Prop :=
  (∀ a, kind a = .call → ¬IsOfFinOrder (letterVal a)) ∧
    (∀ a, kind a = .call → kind (letterInv a) = .ret) ∧
    (∀ a, kind a = .ret → kind (letterInv a) = .call)

end VPLGroups

namespace ReferenceClaims

section Claim1
universe u_1
def claim1 (_ :
    ∀ {G : Type u_1} [Group G] (X : Set G)
      (hX : X.Finite) (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter)
      (hkind : ¬VPLGroups.IsSymmetric kind) (S : Set G)
      (h : Language.IsVPLOver kind (VPLGroups.preimage X S)), (VPLGroups.preimage X S).IsRegular
    ) : Unit := ()
end Claim1

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPA.Step
  Lean.logInfo m!"VPA.Step : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPA.Run
  Lean.logInfo m!"VPA.Run : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPA.accepts
  Lean.logInfo m!"VPA.accepts : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Language.IsVPLOver
  Lean.logInfo m!"Language.IsVPLOver : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.letterVal
  Lean.logInfo m!"VPLGroups.letterVal : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.letterInv
  Lean.logInfo m!"VPLGroups.letterInv : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.proj
  Lean.logInfo m!"VPLGroups.proj : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.preimage
  Lean.logInfo m!"VPLGroups.preimage : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.IsSymmetric
  Lean.logInfo m!"VPLGroups.IsSymmetric : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"VPLGroups.isRegular_preimage_of_isVPLOver_of_not_isSymmetric : {info.type.bindingDomain!}"
