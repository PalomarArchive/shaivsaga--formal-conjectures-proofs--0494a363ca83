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
namespace MvPolynomial

variable {n : ℕ} {k : Type*} [Field k]

noncomputable def hilbertFunction (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) : ℕ :=
  Module.finrank k ↥(Submodule.restrictScalars k I ⊓ homogeneousSubmodule (Fin n) k d)

def IsMonomialIdeal (I : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  ∃ s : Set (Fin n →₀ ℕ), I = Ideal.span ((fun u => monomial u (1 : k)) '' s)

def IsLexIdeal (L : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  IsMonomialIdeal L ∧ ∀ u v : Fin n →₀ ℕ, u.degree = v.degree → toLex v < toLex u →
    monomial v (1 : k) ∈ L → monomial u (1 : k) ∈ L

noncomputable def purePowersIdeal {c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ) :
    Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun i : Fin c => (X (Fin.castLE hc i) : MvPolynomial (Fin n) k) ^ d i)

end MvPolynomial

namespace ReferenceClaims

section Claim1
universe u_1
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
def claim1 (_ :
    ∀ {n : ℕ} {k : Type u_1} [Field k] (I : Ideal (MvPolynomial (Fin n) k))
      (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k)),
      ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
        ∀ e, hilbertFunction I e = hilbertFunction L e
    ) : Unit := ()
end Claim1

section Claim2
universe u_1
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
def claim2 (_ :
    ∀ {n : ℕ} {k : Type u_1} [Field k] {c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ)
      (hd : Monotone d) (I : Ideal (MvPolynomial (Fin n) k))
      (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k)) (hIp : purePowersIdeal hc d ≤ I),
      ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
        ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e
    ) : Unit := ()
end Claim2

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MvPolynomial.hilbertFunction
  Lean.logInfo m!"MvPolynomial.hilbertFunction : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MvPolynomial.IsMonomialIdeal
  Lean.logInfo m!"MvPolynomial.IsMonomialIdeal : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MvPolynomial.IsLexIdeal
  Lean.logInfo m!"MvPolynomial.IsLexIdeal : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MvPolynomial.purePowersIdeal
  Lean.logInfo m!"MvPolynomial.purePowersIdeal : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"EisenbudGreenHarris.eisenbud_green_harris.variants.macaulay : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim2
  Lean.logInfo m!"EisenbudGreenHarris.eisenbud_green_harris.variants.clements_lindstrom : {info.type.bindingDomain!}"
