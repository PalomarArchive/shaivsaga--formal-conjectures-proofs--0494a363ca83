/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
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

@[expose] public section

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

namespace MeynielConjecture

theorem meyniel_conjecture.variants.girth_five_lower_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : 5 ≤ G.egirth) :
    G.minDegree ≤ copNumber G := by
  sorry

theorem meyniel_conjecture.variants.affine_exact (K : Type) [Field K] [Fintype K] :
    (affineGraph K).Connected ∧ copNumber (affineGraph K) = Fintype.card K := by
  sorry

theorem meyniel_conjecture.variants.all_orders (n : ℕ) (hn : 8 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ Fintype.card V = n ∧
      (copNumber G).Prime ∧ 2 * copNumber G ^ 2 ≤ n ∧ n < 8 * copNumber G ^ 2 := by
  sorry

end MeynielConjecture
