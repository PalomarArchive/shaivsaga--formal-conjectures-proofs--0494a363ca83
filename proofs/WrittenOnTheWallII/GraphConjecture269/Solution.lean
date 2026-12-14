/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Released under the Apache 2.0 license.
Adapted from Formal Conjectures for standalone verification.
The upstream material is licensed under Apache 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib

/-!
# Written on the Wall II - Conjecture 269

We refute WOWII Conjecture 269 (Graffiti.pc), which claimed that for every simple connected
$C_4$-free graph $G$ on at least two vertices,
$$\left\lceil 1 + \operatorname{dist}_{\mathrm{avg}}(C) \right\rceil \le \gamma_t(G),$$
where $C$ is the center of $G$, $\operatorname{dist}_{\mathrm{avg}}(C)$ is the average distance
between distinct vertices of $C$, and $\gamma_t(G)$ is the total domination number of $G$.

Following Qirui Zhu and Jiayuan Wang's smallest counterexample, we construct a 170-vertex connected
$C_4$-free graph using 6 mirror-symmetric vertex families: hubs $a_s, b_s$, leaves $l_s$, 21-vertex
pairs $p_{s,i}, x_{s,i}$, and 40-vertex pairs $u_{s,j}$ ($s \in \mathrm{Bool}$). The four hubs
totally dominate $G$, so $\gamma_t(G) \le 4$. An explicit closed-form 1-Lipschitz distance function
shows that $G$ has radius $4$ and 166-vertex center $C = V \setminus \{b_s, l_s\}$, with
$\operatorname{dist}_{\mathrm{avg}}(C) = 41087 / 13695 > 3$, giving
$\lceil 1 + \operatorname{dist}_{\mathrm{avg}}(C) \rceil = 5 > 4$.

*References:*
- [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
- Qirui Zhu and Jiayuan Wang, preprint: [doi:10.5281/zenodo.24724578](https://doi.org/10.5281/zenodo.24724578)
-/

@[expose] public section

namespace SimpleGraph

section Domination

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

end Domination

section VertexDistance

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The average distance between distinct vertices of a set `S`:
$\operatorname{dist}_{\operatorname{avg}}(S)$ is the mean of $\operatorname{dist}_G(u, v)$ over
all ordered pairs $(u, v)$ of distinct vertices of $S$. Returns `0` when $S$ contains fewer than
two vertices.

This is DeLaVina's `dist_avg(S)` invariant ("average distance between maximum degree
vertices" when `S = M`), used in WOWII conjecture 23. It is distinct from `distavg`,
which averages the distances from *all* vertices of `G` to the set. -/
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

/-! ### Explicit 170-vertex $C_4$-free counterexample -/

private inductive V269
  | a (s : Bool)
  | b (s : Bool)
  | l (s : Bool)
  | p (s : Bool) (i : Fin 21)
  | x (s : Bool) (i : Fin 21)
  | u (s : Bool) (j : Fin 40)
  deriving DecidableEq

private abbrev V269Code :=
  Bool ⊕ Bool ⊕ Bool ⊕ (Bool × Fin 21) ⊕ (Bool × Fin 21) ⊕ (Bool × Fin 40)

private def v269Equiv : V269 ≃ V269Code where
  toFun
    | .a s => .inl s
    | .b s => .inr (.inl s)
    | .l s => .inr (.inr (.inl s))
    | .p s i => .inr (.inr (.inr (.inl (s, i))))
    | .x s i => .inr (.inr (.inr (.inr (.inl (s, i)))))
    | .u s j => .inr (.inr (.inr (.inr (.inr (s, j)))))
  invFun
    | .inl s => .a s
    | .inr (.inl s) => .b s
    | .inr (.inr (.inl s)) => .l s
    | .inr (.inr (.inr (.inl (s, i)))) => .p s i
    | .inr (.inr (.inr (.inr (.inl (s, i))))) => .x s i
    | .inr (.inr (.inr (.inr (.inr (s, j))))) => .u s j
  left_inv v := by cases v <;> rfl
  right_inv c := by rcases c with s | s | s | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, j⟩ <;> rfl

private instance : Fintype V269 := Fintype.ofEquiv V269Code v269Equiv.symm

private instance : Nontrivial V269 := ⟨⟨.a false, .a true, by decide⟩⟩

private def adj269 : V269 → V269 → Prop
  | .a s, .b s' | .b s, .a s' => s = s'
  | .a s, .l s' | .l s, .a s' => s = s'
  | .a s, .p s' _ | .p s _, .a s' => s = s'
  | .p s i, .p s' i' => s ≠ s' ∧ i = i'
  | .x s _, .a s' | .a s, .x s' _ => s = s'
  | .x s i, .p s' i' | .p s i, .x s' i' => s = s' ∧ i = i'
  | .b s, .u s' _ | .u s _, .b s' => s = s'
  | .u s j, .u s' j' => s ≠ s' ∧ j = j'
  | _, _ => False

private def G269 : SimpleGraph V269 where
  Adj := adj269
  symm.symm u v h := by
    cases u <;> cases v <;> simp only [adj269] at h ⊢
    all_goals first | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl u := by cases u <;> simp [adj269]

/-! ### $C_4$-freeness and total domination upper bound -/

private lemma bool_ne_tri {a b c : Bool} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma no_two_common_neighbors {u v w₁ w₂ : V269}
    (huv : u ≠ v) (h1u : G269.Adj u w₁) (h1v : G269.Adj v w₁)
    (h2u : G269.Adj u w₂) (h2v : G269.Adj v w₂) : w₁ = w₂ := by
  cases u <;> cases w₁ <;>
    simp only [G269, adj269] at h1u <;>
  cases v <;>
    simp only [G269, adj269] at h1v <;>
  cases w₂ <;>
    simp only [G269, adj269] at h2u h2v <;>
  simp_all
  all_goals exact False.elim (bool_ne_tri huv h1u.1 h1v)

private lemma G269_c4_free :
    ¬ ∃ a b c d : V269, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G269.Adj a b ∧ G269.Adj b c ∧ G269.Adj c d ∧ G269.Adj d a := by
  rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, hab, hbc, hcd, hda⟩
  exact hbd (no_two_common_neighbors hac hab hbc.symm hda.symm hcd)

private lemma G269_totalDominationNumber_le : G269.totalDominationNumber ≤ 4 := by
  let D : Finset V269 := {.a false, .a true, .b false, .b true}
  have hD : G269.IsTotalDominating (D : Set V269) := by
    intro v
    cases v with
    | a s | u s _ => exact ⟨.b s, by cases s <;> simp [D], rfl⟩
    | b s | l s | p s _ | x s _ => exact ⟨.a s, by cases s <;> simp [D], rfl⟩
  exact Nat.sInf_le ⟨D, hD, by decide⟩

/-! ### Closed-form distance function -/

private def distFn : V269 → V269 → ℕ
  | .a s, .a s' => if s = s' then 0 else 3
  | .a s, .b s' | .b s, .a s' => if s = s' then 1 else 4
  | .a s, .l s' | .l s, .a s' => if s = s' then 1 else 4
  | .a s, .p s' _ | .p s _, .a s' => if s = s' then 1 else 2
  | .a s, .x s' _ | .x s _, .a s' => if s = s' then 1 else 3
  | .a s, .u s' _ | .u s _, .a s' => if s = s' then 2 else 3
  | .b s, .b s' => if s = s' then 0 else 3
  | .b s, .l s' | .l s, .b s' => if s = s' then 2 else 5
  | .b s, .p s' _ | .p s _, .b s' => if s = s' then 2 else 3
  | .b s, .x s' _ | .x s _, .b s' => if s = s' then 2 else 4
  | .b s, .u s' _ | .u s _, .b s' => if s = s' then 1 else 2
  | .l s, .l s' => if s = s' then 0 else 5
  | .l s, .p s' _ | .p s _, .l s' => if s = s' then 2 else 3
  | .l s, .x s' _ | .x s _, .l s' => if s = s' then 2 else 4
  | .l s, .u s' _ | .u s _, .l s' => if s = s' then 3 else 4
  | .p s i, .p s' i' => if s = s' then (if i = i' then 0 else 2) else (if i = i' then 1 else 3)
  | .p s i, .x s' i' | .x s i, .p s' i' =>
      if s = s' then (if i = i' then 1 else 2) else (if i = i' then 2 else 3)
  | .p s _, .u s' _ | .u s _, .p s' _ => if s = s' then 3 else 4
  | .x s i, .x s' i' => if s = s' then (if i = i' then 0 else 2) else (if i = i' then 3 else 4)
  | .x s _, .u s' _ | .u s _, .x s' _ => if s = s' then 3 else 4
  | .u s j, .u s' j' => if s = s' then (if j = j' then 0 else 2) else (if j = j' then 1 else 3)

private lemma distFn_self (v : V269) : distFn v v = 0 := by cases v <;> simp [distFn]

private lemma distFn_comm (u v : V269) : distFn u v = distFn v u := by
  cases u <;> cases v <;> simp only [distFn] <;> split_ifs <;> first | rfl | omega | simp_all

private lemma distFn_lipschitz {u v : V269} (h : G269.Adj u v) (w : V269) :
    distFn u w ≤ distFn v w + 1 := by
  cases u <;> cases v <;>
    simp only [G269, adj269] at h <;>
  cases w <;> simp only [distFn] <;> split_ifs <;> first | omega | (exfalso; simp_all)

private lemma distFn_le_walk_length {u w : V269} (p : G269.Walk u w) :
    distFn u w ≤ p.length := by
  induction p with
  | nil => simp [distFn_self]
  | cons h _ ih => exact (distFn_lipschitz h _).trans (Nat.add_le_add_right ih 1)

private lemma distFn_le_edist (u w : V269) : (distFn u w : ℕ∞) ≤ G269.edist u w :=
  le_iInf fun p => by exact_mod_cast distFn_le_walk_length p

private lemma edist_le_one {u v : V269} (h : G269.Adj u v) : G269.edist u v ≤ 1 := by
  simpa using G269.edist_le h.toWalk

private lemma edist_step {u w : V269} (v : V269) {k m : ℕ∞} (h : G269.Adj u v)
    (hvw : G269.edist v w ≤ k) (hkm : 1 + k ≤ m := by norm_num) : G269.edist u w ≤ m :=
  (G269.edist_triangle.trans (add_le_add (edist_le_one h) hvw)).trans hkm

private lemma edist_a_p (s s' : Bool) (i : Fin 21) :
    G269.edist (.a s) (.p s' i) ≤ (if s = s' then 1 else 2 : ℕ) := by
  split_ifs with h
  · subst h; exact edist_le_one rfl
  · exact edist_step (.p s i) rfl (edist_le_one ⟨h, rfl⟩)

private lemma edist_a_a (s s' : Bool) :
    G269.edist (.a s) (.a s') ≤ (if s = s' then 0 else 3 : ℕ) := by
  split_ifs with h
  · subst h; simp
  · exact edist_step (.p s 0) (k := 2) rfl (edist_step (.p s' 0) ⟨h, rfl⟩ (edist_le_one rfl))

private lemma edist_b_u (s s' : Bool) (j : Fin 40) :
    G269.edist (.b s) (.u s' j) ≤ (if s = s' then 1 else 2 : ℕ) := by
  split_ifs with h
  · subst h; exact edist_le_one rfl
  · exact edist_step (.u s j) rfl (edist_le_one ⟨h, rfl⟩)

private lemma edist_b_b (s s' : Bool) :
    G269.edist (.b s) (.b s') ≤ (if s = s' then 0 else 3 : ℕ) := by
  split_ifs with h
  · subst h; simp
  · exact edist_step (.u s 0) (k := 2) rfl (edist_step (.u s' 0) ⟨h, rfl⟩ (edist_le_one rfl))

private lemma edist_a_le (s : Bool) (w : V269) : G269.edist (.a s) w ≤ (distFn (.a s) w : ℕ∞) := by
  cases w with
  | a s' => exact edist_a_a s s'
  | b s' | l s' =>
    simp only [distFn]; split_ifs with h
    · subst h; exact edist_le_one rfl
    · rw [G269.edist_comm]
      exact edist_step (.a s') rfl (by simpa [h, eq_comm] using edist_a_a s' s)
  | p s' i => exact edist_a_p s s' i
  | x s' i =>
    simp only [distFn]; split_ifs with h
    · subst h; exact edist_le_one rfl
    · rw [G269.edist_comm]
      exact edist_step (.p s' i) (k := 2) ⟨rfl, rfl⟩
        (by rw [G269.edist_comm]; simpa [h] using edist_a_p s s' i)
  | u s' j =>
    simp only [distFn]; split_ifs with h
    · subst h; exact edist_step (.b s) rfl (edist_le_one rfl)
    · exact edist_step (.b s) rfl (by simpa [h] using edist_b_u s s' j)

private lemma edist_via_a {u w : V269} (s : Bool) (h : G269.Adj u (.a s))
    (hkm : (1 : ℕ∞) + (distFn (.a s) w : ℕ∞) ≤ (distFn u w : ℕ∞)) :
    G269.edist u w ≤ (distFn u w : ℕ∞) :=
  edist_step (.a s) h (edist_a_le s w) hkm

private lemma edist_b_le (s : Bool) (w : V269) : G269.edist (.b s) w ≤ (distFn (.b s) w : ℕ∞) := by
  cases w with
  | a s' => rw [G269.edist_comm, distFn_comm]; exact edist_a_le s' (.b s)
  | b s' => exact edist_b_b s s'
  | l s' | p s' _ | x s' _ =>
    exact edist_via_a s rfl (by simp only [distFn]; split_ifs <;> norm_num)
  | u s' j => exact edist_b_u s s' j

private lemma edist_l_le (s : Bool) (w : V269) : G269.edist (.l s) w ≤ (distFn (.l s) w : ℕ∞) := by
  cases w with
  | l s' =>
    simp only [distFn]; split_ifs with h
    · subst h; simp
    · exact edist_step (.a s) rfl (by simpa [distFn, h] using edist_a_le s (.l s'))
  | _ => exact edist_via_a s rfl (by simp only [distFn]; split_ifs <;> norm_num)

private lemma edist_p_x (s s' : Bool) (i i' : Fin 21) :
    G269.edist (.p s i) (.x s' i') ≤ (distFn (.p s i) (.x s' i') : ℕ∞) := by
  simp only [distFn]; split_ifs with hs hi hi
  · subst hs hi; exact edist_le_one ⟨rfl, rfl⟩
  · exact edist_step (.a s) rfl (by simpa [distFn, hs] using edist_a_le s (.x s' i'))
  · subst hi; exact edist_step (.p s' i) ⟨hs, rfl⟩ (edist_le_one ⟨rfl, rfl⟩)
  · exact edist_step (.p s' i) (k := 2) ⟨hs, rfl⟩ (edist_step (.a s') rfl (edist_le_one rfl))

private lemma edist_le_distFn (u w : V269) : G269.edist u w ≤ (distFn u w : ℕ∞) := by
  cases u with
  | a s => exact edist_a_le s w
  | b s => exact edist_b_le s w
  | l s => exact edist_l_le s w
  | p s i =>
    cases w with
    | a s' => rw [G269.edist_comm, distFn_comm]; exact edist_a_le s' (.p s i)
    | b s' => rw [G269.edist_comm, distFn_comm]; exact edist_b_le s' (.p s i)
    | l s' => rw [G269.edist_comm, distFn_comm]; exact edist_l_le s' (.p s i)
    | p s' i' =>
      simp only [distFn]; split_ifs with hs hi hi
      · subst hs hi; simp
      · exact edist_step (.a s) rfl (by simpa [hs] using edist_a_p s s' i')
      · subst hi; exact edist_le_one ⟨hs, rfl⟩
      · exact edist_step (.a s) rfl (by simpa [hs] using edist_a_p s s' i')
    | x s' i' => exact edist_p_x s s' i i'
    | u s' j => exact edist_via_a s rfl (by simp only [distFn]; split_ifs <;> norm_num)
  | x s i =>
    cases w with
    | a s' => rw [G269.edist_comm, distFn_comm]; exact edist_a_le s' (.x s i)
    | b s' => rw [G269.edist_comm, distFn_comm]; exact edist_b_le s' (.x s i)
    | l s' => rw [G269.edist_comm, distFn_comm]; exact edist_l_le s' (.x s i)
    | p s' i' => rw [G269.edist_comm, distFn_comm]; exact edist_p_x s' s i' i
    | x s' i' =>
      simp only [distFn]; split_ifs with hs hi hi
      · subst hs hi; simp
      · exact edist_step (.a s) rfl (by simpa [distFn, hs] using edist_a_le s (.x s' i'))
      · subst hi
        exact edist_step (.p s i) (k := 2) ⟨rfl, rfl⟩
          (edist_step (.p s' i) ⟨hs, rfl⟩ (edist_le_one ⟨rfl, rfl⟩))
      · exact edist_step (.a s) rfl (by simpa [distFn, hs] using edist_a_le s (.x s' i'))
    | u s' j => exact edist_via_a s rfl (by simp only [distFn]; split_ifs <;> norm_num)
  | u s j =>
    cases w with
    | a s' => rw [G269.edist_comm, distFn_comm]; exact edist_a_le s' (.u s j)
    | b s' => rw [G269.edist_comm, distFn_comm]; exact edist_b_le s' (.u s j)
    | l s' => rw [G269.edist_comm, distFn_comm]; exact edist_l_le s' (.u s j)
    | p s' i =>
      rw [G269.edist_comm, distFn_comm]
      exact edist_via_a s' rfl (by simp only [distFn]; split_ifs <;> norm_num)
    | x s' i =>
      rw [G269.edist_comm, distFn_comm]
      exact edist_via_a s' rfl (by simp only [distFn]; split_ifs <;> norm_num)
    | u s' j' =>
      simp only [distFn]; split_ifs with hs hj hj
      · subst hs hj; simp
      · exact edist_step (.b s) rfl (by simpa [hs] using edist_b_u s s' j')
      · subst hj; exact edist_le_one ⟨hs, rfl⟩
      · exact edist_step (.b s) rfl (by simpa [hs] using edist_b_u s s' j')

private lemma G269_edist_eq (u w : V269) : G269.edist u w = (distFn u w : ℕ∞) :=
  le_antisymm (edist_le_distFn u w) (distFn_le_edist u w)

private lemma G269_dist_eq (u w : V269) : G269.dist u w = distFn u w := by
  simp [SimpleGraph.dist, G269_edist_eq]

private lemma G269_connected : G269.Connected :=
  SimpleGraph.Connected.mk fun u w =>
    G269.reachable_of_edist_ne_top (by rw [G269_edist_eq]; exact ENat.natCast_ne_top _)

/-! ### Exact eccentricity, radius, and center -/

private lemma G269_eccent_eq :
    ∀ v : V269, G269.eccent v = match v with | .b _ | .l _ => 5 | _ => 4 := by
  intro v
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro w
    rw [G269_edist_eq]
    cases v <;> cases w <;> simp only [distFn] <;> split_ifs <;> norm_cast
  · cases v with
    | a s =>
      calc (4 : ℕ∞) = G269.edist (.a s) (.b (!s)) := by simp [G269_edist_eq, distFn]
        _ ≤ G269.eccent (.a s) := SimpleGraph.edist_le_eccent
    | b s =>
      calc (5 : ℕ∞) = G269.edist (.b s) (.l (!s)) := by simp [G269_edist_eq, distFn]
        _ ≤ G269.eccent (.b s) := SimpleGraph.edist_le_eccent
    | l s =>
      calc (5 : ℕ∞) = G269.edist (.l s) (.l (!s)) := by simp [G269_edist_eq, distFn]
        _ ≤ G269.eccent (.l s) := SimpleGraph.edist_le_eccent
    | p s i =>
      calc (4 : ℕ∞) = G269.edist (.p s i) (.u (!s) 0) := by simp [G269_edist_eq, distFn]
        _ ≤ G269.eccent (.p s i) := SimpleGraph.edist_le_eccent
    | x s i =>
      calc (4 : ℕ∞) = G269.edist (.x s i) (.b (!s)) := by simp [G269_edist_eq, distFn]
        _ ≤ G269.eccent (.x s i) := SimpleGraph.edist_le_eccent
    | u s j =>
      calc (4 : ℕ∞) = G269.edist (.u s j) (.l (!s)) := by simp [G269_edist_eq, distFn]
        _ ≤ G269.eccent (.u s j) := SimpleGraph.edist_le_eccent

private lemma G269_radius_eq : G269.radius = 4 := by
  apply le_antisymm
  · exact (SimpleGraph.radius_le_eccent (u := .a false)).trans (by rw [G269_eccent_eq])
  · refine le_iInf fun v => ?_
    rw [G269_eccent_eq]
    cases v <;> norm_num

private abbrev C269 := Bool ⊕ (Bool × Fin 21) ⊕ (Bool × Fin 21) ⊕ (Bool × Fin 40)

private def toCenter : C269 → V269
  | .inl s => .a s
  | .inr (.inl (s, i)) => .p s i
  | .inr (.inr (.inl (s, i))) => .x s i
  | .inr (.inr (.inr (s, j))) => .u s j

private lemma toCenter_injective : Function.Injective toCenter := by
  intro c₁ c₂ h
  rcases c₁ with s₁ | ⟨s₁, i₁⟩ | ⟨s₁, i₁⟩ | ⟨s₁, j₁⟩ <;>
  rcases c₂ with s₂ | ⟨s₂, i₂⟩ | ⟨s₂, i₂⟩ | ⟨s₂, j₂⟩ <;>
  simp_all [toCenter]

private lemma mem_center_iff_exists (v : V269) :
    v ∈ G269.center ↔ ∃ c : C269, toCenter c = v := by
  rw [SimpleGraph.mem_center_iff, G269_eccent_eq, G269_radius_eq]
  cases v with
  | a s => exact ⟨fun _ => ⟨.inl s, rfl⟩, fun _ => rfl⟩
  | b s | l s =>
    constructor
    · intro h; simp at h
    · rintro ⟨c, hc⟩
      rcases c with s' | ⟨s', i'⟩ | ⟨s', i'⟩ | ⟨s', j'⟩ <;> simp [toCenter] at hc
  | p s i => exact ⟨fun _ => ⟨.inr (.inl (s, i)), rfl⟩, fun _ => rfl⟩
  | x s i => exact ⟨fun _ => ⟨.inr (.inr (.inl (s, i))), rfl⟩, fun _ => rfl⟩
  | u s j => exact ⟨fun _ => ⟨.inr (.inr (.inr (s, j))), rfl⟩, fun _ => rfl⟩

/-! ### Exact center distance average -/

private lemma sum_fin_ite {n : ℕ} (i : Fin n) (a b : ℕ) :
    (∑ j : Fin n, if i = j then a else b) = a + (n - 1) * b := by
  have h1 : (Finset.univ.filter (fun j : Fin n => i = j)) = {i} := by
    ext j; simp [eq_comm]
  have h2 : (Finset.univ.filter (fun j : Fin n => ¬ i = j)).card = n - 1 := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j => i = j)
    rw [h1, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h1, Finset.card_singleton, h2]
  simp

private lemma sum_distFn_center (c : C269) :
    (∑ c' : C269, distFn (toCenter c) (toCenter c')) =
      match c with
      | .inl _ => 350
      | .inr (.inl _) => 487
      | .inr (.inr (.inl _)) => 510
      | .inr (.inr (.inr _)) => 495 := by
  rcases c with s | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, j⟩ <;> cases s <;>
    simp [toCenter, Fintype.sum_sum_type, Fintype.sum_prod_type, distFn, sum_fin_ite]

private lemma sum_center_total :
    (∑ c₁ : C269, ∑ c₂ : C269, distFn (toCenter c₁) (toCenter c₂)) = 82174 := by
  simp_rw [sum_distFn_center]
  simp [Fintype.sum_sum_type]

private lemma three_lt_distAvgSet_center : (3 : ℝ) < distAvgSet G269 G269.center := by
  unfold distAvgSet
  dsimp only
  open scoped Classical in
  let S : Finset V269 := G269.center.toFinset
  let pairs : Finset (V269 × V269) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  have hS : S = Finset.univ.image toCenter := by
    ext v; simp [S, Set.mem_toFinset, mem_center_iff_exists]
  have hScard : S.card = 166 := by
    rw [hS, Finset.card_image_of_injective _ toCenter_injective, Finset.card_univ]
    simp [C269]
  have hdiag_eq : (S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2) = S.image (fun v => (v, v)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image]
    constructor
    · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨w, hw, h⟩; cases h; exact ⟨⟨hw, hw⟩, rfl⟩
  have hdiag_card : ((S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2)).card = 166 := by
    rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hScard]
  have hpairs_card : pairs.card = 27390 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 ≠ p.2)
    rw [Finset.card_product, hScard, hdiag_card] at hsplit
    change pairs.card + 166 = 166 * 166 at hsplit
    omega
  have hpairs_ne : pairs.Nonempty := Finset.card_pos.mp (by rw [hpairs_card]; norm_num)
  have hsum_nat : (∑ p ∈ pairs, G269.dist p.1 p.2) = 82174 := by
    have hfull : (∑ p ∈ pairs, G269.dist p.1 p.2) = ∑ p ∈ S ×ˢ S, G269.dist p.1 p.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => p.1 ≠ p.2)]
      have hdiag : (∑ p ∈ (S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2), G269.dist p.1 p.2) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have heq : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
        simp [heq]
      rw [hdiag, add_zero]
    rw [hfull, Finset.sum_product, hS, Finset.sum_image (fun _ _ _ _ h => toCenter_injective h)]
    simp_rw [Finset.sum_image (fun _ _ _ _ h => toCenter_injective h), G269_dist_eq]
    exact sum_center_total
  have hsum_real : (∑ p ∈ pairs, (G269.dist p.1 p.2 : ℝ)) = 82174 := by
    exact_mod_cast hsum_nat
  change (3 : ℝ) < if pairs.Nonempty then (∑ p ∈ pairs, (G269.dist p.1 p.2 : ℝ)) / pairs.card else 0
  rw [ite_eq_left hpairs_ne, hsum_real, hpairs_card]
  norm_num

/-! ### Main refutation -/

/--
WOWII [Conjecture 269](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected $C_4$-free graph $G$ on at least two vertices,
$$\gamma_t(G) \ge \left\lceil 1 + \operatorname{dist}_{\mathrm{avg}}(C) \right\rceil,$$
where $\gamma_t(G)$ is the total domination number, $C$ is the center (the vertices of minimum
eccentricity), and $\operatorname{dist}_{\mathrm{avg}}(C)$ is the average distance between two
distinct vertices of $C$ ($0$ when $C$ has one vertex). The graph contains no $4$-cycle, induced
or not.

The claim is false: Qirui Zhu and Jiayuan Wang gave infinite families of counterexamples. The
smallest has 170 vertices: hubs $a_1, b_1, a_2, b_2$ with edges $a_1 b_1$ and $a_2 b_2$; for
$1 \le i \le 21$, a path $a_1 p_i q_i a_2$ with $x_i$ adjacent to $a_1, p_i$ and $z_i$ adjacent to
$a_2, q_i$; for $1 \le j \le 40$, a path $b_1 u_j v_j b_2$; and one leaf at each of $a_1$ and
$a_2$. The hubs totally dominate, so $\gamma_t \le 4$, while the average distance in the center
is $3 + 2/13695$, so the right side is $5$.
-/
theorem conjecture269 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected →
      (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ⌈1 + distAvgSet G G.center⌉ ≤ (G.totalDominationNumber : ℤ) := by
  intro hall
  have h := hall V269 G269 G269_connected G269_c4_free
  have hlt : (4 : ℝ) < 1 + distAvgSet G269 G269.center := by
    linarith [three_lt_distAvgSet_center]
  have hceil : (5 : ℤ) ≤ ⌈1 + distAvgSet G269 G269.center⌉ := by
    have : (4 : ℤ) < ⌈1 + distAvgSet G269 G269.center⌉ := by
      rw [Int.lt_ceil]; exact_mod_cast hlt
    omega
  have hdom : (G269.totalDominationNumber : ℤ) ≤ 4 := by
    exact_mod_cast G269_totalDominationNumber_le
  omega

end WrittenOnTheWallII.GraphConjecture269
