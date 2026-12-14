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

namespace ReferenceClaims

open SimpleGraph in
open scoped Classical in
def claim1 (_ :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let H := graphSquare G
      let B := Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices
      (H.maxDegree : ℝ) +
          2 * ((∑ u ∈ B, ∑ v, (H.dist u v : ℝ)) / (B.card * (Fintype.card α - 1))) ≤
        Ls G + b G
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.graphSquare
  Lean.logInfo m!"SimpleGraph.graphSquare : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.maxEccentricityVertices
  Lean.logInfo m!"SimpleGraph.maxEccentricityVertices : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.Ls
  Lean.logInfo m!"SimpleGraph.Ls : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.largestInducedBipartiteSubgraphSize
  Lean.logInfo m!"SimpleGraph.largestInducedBipartiteSubgraphSize : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.b
  Lean.logInfo m!"SimpleGraph.b : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"WrittenOnTheWallII.GraphConjecture184.conjecture184 : {info.type.bindingDomain!}"
