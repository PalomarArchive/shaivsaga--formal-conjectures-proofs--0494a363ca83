/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section
namespace TightClosure

def frobeniusBracketPower {R : Type*} [CommRing R] (p : ℕ) (I : Ideal R) (e : ℕ) : Ideal R :=
  Ideal.span ((fun a : R => a ^ (p ^ e)) '' (I : Set R))

def nonMinimalPrimeMultipliers (R : Type*) [CommRing R] : Set R :=
  {c : R | ∀ P ∈ minimalPrimes R, c ∉ P}

def InTightClosure {R : Type*} [CommRing R] (p : ℕ) (I : Ideal R) (x : R) : Prop :=
  ∃ c ∈ nonMinimalPrimeMultipliers R,
    ∀ᶠ e : ℕ in Filter.atTop, c * x ^ (p ^ e) ∈ frobeniusBracketPower p I e

theorem brenner_monsky_tight_closure_localization :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
        [CharP R p] (I : Ideal R) (S : Submonoid R), (0 : R) ∉ S →
        {z : Localization S |
          InTightClosure p (Ideal.map (algebraMap R (Localization S)) I) z} =
        (Ideal.span (algebraMap R (Localization S) '' {x : R | InTightClosure p I x}) :
          Set (Localization S)) := by
  sorry

end TightClosure
