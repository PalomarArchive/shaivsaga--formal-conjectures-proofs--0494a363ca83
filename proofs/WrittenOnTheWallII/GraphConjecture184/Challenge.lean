/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section
namespace SimpleGraph

def graphSquare {α : Type*} (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm.symm _ _ := fun ⟨hne, hd⟩ => ⟨hne.symm, by rwa [edist_comm]⟩
  loopless.irrefl v := by simp

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture184

open SimpleGraph

open scoped Classical in
theorem conjecture184 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let H := graphSquare G
      let B := Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices
      (H.maxDegree : ℝ) +
          2 * ((∑ u ∈ B, ∑ v, (H.dist u v : ℝ)) / (B.card * (Fintype.card α - 1))) ≤
        Ls G + b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture184
