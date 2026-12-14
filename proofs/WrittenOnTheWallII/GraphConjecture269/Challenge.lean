/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section

namespace SimpleGraph

section Domination

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

end Domination

section VertexDistance

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def distAvgSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

end VertexDistance

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture269

open SimpleGraph

theorem conjecture269 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected →
      (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ⌈1 + distAvgSet G G.center⌉ ≤ (G.totalDominationNumber : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture269
