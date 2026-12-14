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
namespace TightClosure

def frobeniusBracketPower {R : Type*} [CommRing R] (p : ℕ) (I : Ideal R) (e : ℕ) : Ideal R :=
  Ideal.span ((fun a : R => a ^ (p ^ e)) '' (I : Set R))

def nonMinimalPrimeMultipliers (R : Type*) [CommRing R] : Set R :=
  {c : R | ∀ P ∈ minimalPrimes R, c ∉ P}

def InTightClosure {R : Type*} [CommRing R] (p : ℕ) (I : Ideal R) (x : R) : Prop :=
  ∃ c ∈ nonMinimalPrimeMultipliers R,
    ∀ᶠ e : ℕ in Filter.atTop, c * x ^ (p ^ e) ∈ frobeniusBracketPower p I e

end TightClosure

namespace ReferenceClaims

def claim1 (_ :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
        [CharP R p] (I : Ideal R) (S : Submonoid R), (0 : R) ∉ S →
        {z : Localization S |
          TightClosure.InTightClosure p (Ideal.map (algebraMap R (Localization S)) I) z} =
        (Ideal.span (algebraMap R (Localization S) '' {x : R | TightClosure.InTightClosure p I x}) :
          Set (Localization S))
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `TightClosure.frobeniusBracketPower
  Lean.logInfo m!"TightClosure.frobeniusBracketPower : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `TightClosure.nonMinimalPrimeMultipliers
  Lean.logInfo m!"TightClosure.nonMinimalPrimeMultipliers : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `TightClosure.InTightClosure
  Lean.logInfo m!"TightClosure.InTightClosure : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"TightClosure.brenner_monsky_tight_closure_localization : {info.type.bindingDomain!}"
