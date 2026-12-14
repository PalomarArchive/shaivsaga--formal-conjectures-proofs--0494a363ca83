/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
meta import Lean

@[expose] public section

set_option linter.unusedVariables false

namespace MeynielConjecture

variable {V : Type*}

def Step (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

def CopsCatchWithin (G : SimpleGraph V) (k : ℕ) : ℕ → (Fin k → V) → V → Prop
  | 0, c, r => ∃ i, c i = r
  | m + 1, c, r =>
      (∃ i, c i = r) ∨
        ∃ c' : Fin k → V, (∀ i, Step G (c i) (c' i)) ∧
          ((∃ i, c' i = r) ∨ ∀ r', Step G r r' → CopsCatchWithin G k m c' r')

def CopsWin (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → V, ∀ r : V, ∃ m, CopsCatchWithin G k m c r

noncomputable def copNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | CopsWin G k}

def affineOn {K : Type} [Field K] (p l : K × K) : Prop :=
  p.2 = l.1 * p.1 + l.2

def affineGraph (K : Type) [Field K] : SimpleGraph ((K × K) ⊕ (K × K)) where
  Adj
    | .inl p, .inr l | .inr l, .inl p => affineOn p l
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

end MeynielConjecture

namespace ReferenceClaims

section Claim1
universe u_1
def claim1 (_ :
    ∀ {V : Type u_1} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hg : 5 ≤ G.egirth),
      G.minDegree ≤ MeynielConjecture.copNumber G
    ) : Unit := ()
end Claim1

def claim2 (_ :
    ∀ (K : Type) [Field K] [Fintype K],
      (MeynielConjecture.affineGraph K).Connected ∧ MeynielConjecture.copNumber (MeynielConjecture.affineGraph K) = Fintype.card K
    ) : Unit := ()

def claim3 (_ :
    ∀ (n : ℕ) (hn : 8 ≤ n),
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ Fintype.card V = n ∧
        (MeynielConjecture.copNumber G).Prime ∧ 2 * MeynielConjecture.copNumber G ^ 2 ≤ n ∧ n < 8 * MeynielConjecture.copNumber G ^ 2
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.Step
  Lean.logInfo m!"MeynielConjecture.Step : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.CopsCatchWithin
  Lean.logInfo m!"MeynielConjecture.CopsCatchWithin : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.CopsWin
  Lean.logInfo m!"MeynielConjecture.CopsWin : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.copNumber
  Lean.logInfo m!"MeynielConjecture.copNumber : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.affineOn
  Lean.logInfo m!"MeynielConjecture.affineOn : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.affineGraph
  Lean.logInfo m!"MeynielConjecture.affineGraph : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"MeynielConjecture.meyniel_conjecture.variants.girth_five_lower_bound : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim2
  Lean.logInfo m!"MeynielConjecture.meyniel_conjecture.variants.affine_exact : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim3
  Lean.logInfo m!"MeynielConjecture.meyniel_conjecture.variants.all_orders : {info.type.bindingDomain!}"
