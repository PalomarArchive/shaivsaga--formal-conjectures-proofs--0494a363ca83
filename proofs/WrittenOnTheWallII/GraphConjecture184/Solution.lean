/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section

namespace SimpleGraph

/-- The **square** of a graph `G`, denoted `G²`: two distinct vertices are adjacent
iff their distance in `G` is at most 2. -/
def graphSquare {α : Type*} (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm.symm _ _ := fun ⟨hne, hd⟩ => ⟨hne.symm, by rwa [edist_comm]⟩
  loopless.irrefl v := by simp

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture184

open SimpleGraph

/-! A 15-vertex counterexample. The square has a universal vertex and its other
14 vertices have eccentricity two. Their distances sum to at least 296, giving
14 + 2 · 296 / 196 = 17 + 1/49. The two clique bounds and six cut vertices
give an upper bound of 17 for the sum on the right. -/

private abbrev V := Fin 15

-- Two cliques on 0–4 and 9–14, the bridge 0–9, and a leaf i+4 at each i in 1–4.
private def G : SimpleGraph V where
  Adj x y := x ≠ y ∧
    ((x.val ≤ 4 ∧ y.val ≤ 4) ∨ (9 ≤ x.val ∧ 9 ≤ y.val) ∨
      (x.val = 0 ∧ y.val = 9) ∨ (y.val = 0 ∧ x.val = 9) ∨
      (1 ≤ x.val ∧ x.val ≤ 4 ∧ y.val = x.val + 4) ∨
      (1 ≤ y.val ∧ y.val ≤ 4 ∧ x.val = y.val + 4))
  symm.symm x y := by tauto
  loopless.irrefl _ := by simp

private instance : DecidableRel G.Adj := fun x y => by unfold G; infer_instance

private abbrev H := graphSquare G

private lemma hub_dist (v : V) : G.edist 0 v ≤ 2 := by
  have h : ∀ x : V, 0 = x ∨ G.Adj 0 x ∨ ∃ z, G.Adj 0 z ∧ G.Adj x z := by decide
  by_contra! hf
  obtain ⟨hne, hn, he⟩ := two_lt_edist_iff.mp hf
  rcases h v with hv | hv | ⟨z, hz, hz'⟩
  · exact hne hv
  · exact hn hv
  · have hz'' : z ∈ G.commonNeighbors 0 v := ⟨hz, hz'⟩
    rw [he] at hz''
    exact hz''

private lemma connected : G.Connected := by
  refine (connected_iff_exists_forall_reachable G).mpr ⟨0, fun v => ?_⟩
  exact reachable_of_edist_ne_top ((hub_dist v).trans_lt (ENat.natCast_lt_top 2)).ne

private lemma hub : H.IsUniversal 0 := fun {_} h => ⟨h, hub_dist _⟩

private lemma hub_ecc : H.eccent 0 = 1 := (eccent_eq_one_iff 0).mpr fun _ h => hub h

open scoped Classical in
private lemma large_degree : 14 ≤ H.maxDegree := by
  have h := H.degree_le_maxDegree 0
  rw [(H.degree_eq_card_sub_one 0).mpr hub, Fintype.card_fin] at h
  exact h

-- Between 1–8 and 10–14, and among distinct vertices in 5–9,
-- there is neither an edge nor a common neighbor.
private def far (x y : V) : Prop :=
  x ≠ y ∧ ((1 ≤ x.val ∧ x.val ≤ 8 ∧ 10 ≤ y.val) ∨
    (1 ≤ y.val ∧ y.val ≤ 8 ∧ 10 ≤ x.val) ∨
    (5 ≤ x.val ∧ x.val ≤ 9 ∧ 5 ≤ y.val ∧ y.val ≤ 9))

private instance : DecidableRel far := fun x y => by unfold far; infer_instance

private lemma far_dist {x y : V} (h : far x y) : H.edist x y = 2 := by
  have hgt : 2 < G.edist x y := by
    refine two_lt_edist_iff.mpr ⟨h.1, ?_, ?_⟩
    · intro ha
      simp only [G, far, ne_eq, Fin.ext_iff] at ha h
      omega
    · refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      rw [mem_commonNeighbors] at hz
      simp only [G, far, ne_eq, Fin.ext_iff] at hz h
      omega
  refine edist_eq_two_iff.mpr ⟨h.1, fun ha => hgt.not_ge ha.2, 0, ?_⟩
  rw [mem_commonNeighbors]
  unfold far at h
  have hx : 0 ≠ x := by rw [Ne, Fin.ext_iff, Fin.val_zero]; omega
  have hy : 0 ≠ y := by rw [Ne, Fin.ext_iff, Fin.val_zero]; omega
  exact ⟨(hub hx).symm, (hub hy).symm⟩

private lemma diam_sq : H.ediam = 2 := by
  apply le_antisymm
  · simpa [hub_ecc] using (H.ediam_le_two_mul_eccent 0)
  · rw [← far_dist (x := 1) (y := 10) (by decide)]
    exact edist_le_ediam

open scoped Classical in
private lemma peripheral :
    (Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices) = Finset.univ.erase 0 := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
    maxEccentricityVertices, Set.mem_ofPred_eq, diam_sq]
  constructor
  · rintro hx rfl
    simp [hub_ecc] at hx
  · intro hx
    have hf : ∀ v : V, v ≠ 0 → ∃ y, far v y := by decide
    obtain ⟨y, hy⟩ := hf x hx
    exact le_antisymm (eccent_le_ediam.trans_eq diam_sq)
      ((far_dist hy).symm.trans_le edist_le_eccent)

private def lower (x y : V) : ℕ := if x = y then 0 else if far x y then 2 else 1

private lemma lower_le (x y : V) : lower x y ≤ H.dist x y := by
  unfold lower
  split
  · exact Nat.zero_le _
  split
  · rename_i hf
    simp [SimpleGraph.dist, far_dist hf]
  · have hc : H.Connected := H.connected_of_ediam_ne_top (by simp [diam_sq])
    exact hc.pos_dist_of_ne (by assumption)

-- The 14 · 14 off-diagonal terms include 2 · 8 · 5 + 5 · 4 far pairs.
private lemma lower_sum : ∑ x ∈ Finset.univ.erase (0 : V), ∑ y, lower x y = 296 := by
  decide +kernel

private lemma total_dist :
    296 ≤ ∑ x ∈ Finset.univ.erase (0 : V), ∑ y, (H.dist x y : ℝ) := by
  have h : 296 ≤ ∑ x ∈ Finset.univ.erase (0 : V), ∑ y, H.dist x y := by
    rw [← lower_sum]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => lower_le x y
  exact_mod_cast h

-- An induced bipartite graph uses at most two vertices of each clique.
private lemma clique_bound {s : Finset V} (hs : (G.induce s).IsBipartite)
    (t : Finset V) (ht : t ⊆ s) (hc : G.IsClique t) : t.card ≤ 2 := by
  let f : t → (s : Set V) := fun x => ⟨x.val, ht x.property⟩
  have hf : Pairwise fun x y => (G.induce s).Adj (f x) (f y) := by
    intro x y hxy
    exact hc x.property y.property (fun h => hxy (Subtype.ext h))
  simpa using hs.card_le_of_pairwise_adj f hf

private lemma bipartite_size (s : Finset V) (hs : (G.induce s).IsBipartite) : s.card ≤ 8 := by
  let a := s.filter fun x => x.val ≤ 4
  let b := s.filter fun x => 9 ≤ x.val
  let p : Finset V := {5, 6, 7, 8}
  have ha : a.card ≤ 2 := by
    apply clique_bound hs a (Finset.filter_subset _ _)
    intro x hx y hy hxy
    exact ⟨hxy, Or.inl ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩⟩
  have hb : b.card ≤ 2 := by
    apply clique_bound hs b (Finset.filter_subset _ _)
    intro x hx y hy hxy
    exact ⟨hxy, Or.inr (Or.inl ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩)⟩
  have hp : p.card = 4 := by decide
  have cover : s ⊆ a ∪ b ∪ p := by
    intro x hx
    simp only [a, b, p, Finset.mem_union, Finset.mem_filter, hx, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  calc
    s.card ≤ (a ∪ b ∪ p).card := Finset.card_le_card cover
    _ ≤ (a ∪ b).card + p.card := Finset.card_union_le _ _
    _ ≤ 8 := by have := Finset.card_union_le a b; omega

private lemma b_bound : b G ≤ 8 := by
  have h : largestInducedBipartiteSubgraphSize G ≤ 8 := by
    refine csSup_le' ?_
    rintro _ ⟨s, hs, rfl⟩
    exact bipartite_size s hs
  unfold b
  exact_mod_cast h

-- A walk between opposite sides of a cut must cross it.
private lemma crossing {K : SimpleGraph V} {u v : V} (h : K.Reachable u v)
    (p : V → Prop) (hu : p u) (hv : ¬p v) :
    ∃ x y, p x ∧ ¬p y ∧ K.Adj x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => contradiction
  | @cons x z y hxz _ ih =>
    by_cases hz : p z
    · exact ih hz hv
    · exact ⟨x, z, hu, hz, hxz⟩

-- If deleting c separates u from v, every connected spanning subgraph has
-- a neighbor of c on each side.
private lemma cut_not_leaf {T : G.Subgraph} (ht : T.spanningCoe.Connected)
    (c u v : V) (p : V → Prop) (hu : u ≠ c) (hv : v ≠ c) (pu : p u) (pv : ¬p v)
    (sep : ∀ x y, x ≠ c → y ≠ c → G.Adj x y → p x → p y) :
    ¬∃! w, T.Adj c w := by
  intro h
  obtain ⟨x, y, ⟨hx, px⟩, ny, hxy⟩ :=
    crossing (ht u c) (fun z => z ≠ c ∧ p z) ⟨hu, pu⟩ (by simp)
  have hy : y = c := by
    by_contra hy
    exact ny ⟨hy, sep x y hx hy (T.adj_sub hxy) px⟩
  subst y
  obtain ⟨z, w, ⟨hz, nz⟩, nw, hzw⟩ :=
    crossing (ht v c) (fun z => z ≠ c ∧ ¬p z) ⟨hv, pv⟩ (by simp)
  have hw : w = c := by
    by_contra hw
    exact nw ⟨hw, fun pw => nz (sep w z hw hz (T.adj_sub hzw.symm) pw)⟩
  subst w
  exact nz ((h.unique hxy.symm hzw.symm) ▸ px)

private lemma internal {T : G.Subgraph} (ht : T.spanningCoe.Connected) (c : V)
    (hc : c.val ≤ 4 ∨ c.val = 9) : ¬∃! w, T.Adj c w := by
  by_cases hb : c.val = 0 ∨ c.val = 9
  · -- Both endpoints of the bridge separate the two cliques.
    refine cut_not_leaf ht c 10 1 (fun x => 9 ≤ x.val) ?_ ?_ (by decide) (by decide) ?_
    · rw [Ne, Fin.ext_iff]
      omega
    · rw [Ne, Fin.ext_iff]
      omega
    · intro x y hx hy hxy hp
      simp only [G, ne_eq, Fin.ext_iff] at hx hy hxy
      omega
  · -- Each remaining vertex of the first clique separates its own pendant.
    refine cut_not_leaf ht c ⟨c.val + 4, by omega⟩ 0 (fun x => x.val = c.val + 4)
      ?_ ?_ rfl ?_ ?_
    · rw [Ne, Fin.ext_iff]
      simp
    · rw [Ne, Fin.ext_iff, Fin.val_zero]
      omega
    · simp
    · intro x y hx hy hxy hp
      simp only [G, ne_eq, Fin.ext_iff] at hx hy hxy
      omega

open scoped Classical in
private lemma leaf_bound : Ls G ≤ 9 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨T, ⟨hspan, htree⟩, rfl⟩
  have ht : T.spanningCoe.Connected :=
    (T.spanningCoeEquivCoeOfSpanning hspan).connected_iff.mpr htree.connected
  let allowed := Finset.univ.filter fun x : V => 4 < x.val ∧ x.val ≠ 9
  have size : allowed.card = 9 := by decide
  have sub : (T.verts.toFinset.filter fun v => T.degree v = 1) ⊆ allowed := by
    intro v hv
    have hleaf := Subgraph.degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hn
    exact internal ht v (by omega) hleaf
  dsimp only
  exact_mod_cast (Finset.card_le_card sub).trans_eq size

open scoped Classical in
theorem conjecture184 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let H := graphSquare G
      let B := Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices
      (H.maxDegree : ℝ) +
          2 * ((∑ u ∈ B, ∑ v, (H.dist u v : ℝ)) / (B.card * (Fintype.card α - 1))) ≤
        Ls G + b G := by
  intro h
  have bad := h V G connected (by decide)
  dsimp only at bad
  rw [peripheral, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin] at bad
  have hdeg : (14 : ℝ) ≤ H.maxDegree := by exact_mod_cast large_degree
  norm_num only at bad
  linarith [total_dist, leaf_bound, b_bound]

end WrittenOnTheWallII.GraphConjecture184
