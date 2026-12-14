/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification. The game or graph definitions follow
Formal Conjectures. This file supplies new proofs and omits project attributes.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Game

/-!
# Cop number and affine incidence graphs

The game follows the definitions in Formal Conjectures. We prove the
Aigner–Fromme bound and the exact affine examples of Baird and Bonato.
A clique expansion gives examples at every order at least eight.
The proposed universal upper bound remains open.
-/

@[expose] public section

namespace MeynielConjecture

variable {V : Type*}

/-! ## Evasion in sparse neighborhoods -/

/-- A cop away from the robber covers at most one neighbor of the robber. -/
def SparseAround (G : SimpleGraph V) : Prop :=
  ∀ ⦃r v x y : V⦄, r ≠ v → G.Adj r x → G.Adj r y → Step G v x → Step G v y → x = y

/-- Every vertex has at least d distinct neighbors. -/
def ManyNeighbors (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ r, ∃ f : Fin d → V, Function.Injective f ∧ ∀ i, G.Adj r (f i)

/-- If each cop covers at most one neighbor, some neighbor is uncovered. -/
private theorem exists_uncovered_neighbor {V : Type*} {G : SimpleGraph V} {d k : ℕ}
    (hd : ManyNeighbors G d) (hk : k < d) (r : V) (covers : Fin k → V → Prop)
    (hu : ∀ i x y, G.Adj r x → G.Adj r y → covers i x → covers i y → x = y) :
    ∃ x, G.Adj r x ∧ ∀ i, ¬ covers i x := by
  obtain ⟨f, hf, ha⟩ := hd r
  by_contra! h
  choose g hg using fun j => h (f j) (ha j)
  have hinj : Function.Injective g := by
    intro a b hab
    apply hf
    exact hu (g b) _ _ (ha a) (ha b) (hab ▸ hg a) (hg b)
  exact hk.not_ge (by simpa using Fintype.card_le_of_injective g hinj)

/-- Fewer than `d` cops cannot catch a robber who can always move out of reach. -/
theorem not_copsWin_of_sparse {V : Type*} [Nonempty V] {G : SimpleGraph V} {d k : ℕ}
    (hs : SparseAround G) (hd : ManyNeighbors G d) (hk : k < d) : ¬ CopsWin G k := by
  have escape (c : Fin k → V) (r : V) (hr : ∀ i, c i ≠ r) :
      ∃ x, G.Adj r x ∧ ∀ i, ¬ Step G (c i) x :=
    exists_uncovered_neighbor hd hk r (fun i => Step G (c i))
      (fun i _ _ => hs (hr i).symm)
  -- At the start of each round, every cop is more than one step away.
  have evade (m : ℕ) (c : Fin k → V) (r : V) (hr : ∀ i, ¬ Step G (c i) r) :
      ¬ CopsCatchWithin G k m c r := by
    induction m generalizing c r with
    | zero =>
      rw [CopsCatchWithin]
      rintro ⟨i, hi⟩
      exact hr i (.inl hi)
    | succ m ih =>
      rw [CopsCatchWithin]
      rintro (⟨i, hi⟩ | ⟨c', hmove, hcatch⟩)
      · exact hr i (.inl hi)
      have hopen (i) : c' i ≠ r := fun hi => hr i (hi ▸ hmove i)
      rcases hcatch with ⟨i, hi⟩ | hcatch
      · exact hopen i hi
      obtain ⟨r', ha, hsafe⟩ := escape c' r hopen
      exact ih c' r' hsafe (hcatch r' (.inr ha))
  rintro ⟨c, hc⟩
  -- First avoid occupied vertices, then avoid everything the cops can reach.
  obtain ⟨v, _, hv⟩ := exists_uncovered_neighbor hd hk (Classical.arbitrary V)
    (fun i x => c i = x) (fun _ _ _ _ _ hx hy => hx.symm.trans hy)
  obtain ⟨r, _, hr⟩ := escape c v hv
  obtain ⟨m, hm⟩ := hc r
  exact evade m c r hr hm

/-- On a finite nonempty graph satisfying the local hypotheses, at least `d` cops are needed. -/
theorem le_copNumber_of_sparse {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {d : ℕ} (hs : SparseAround G) (hd : ManyNeighbors G d) : d ≤ copNumber G := by
  have hne : {k | CopsWin G k}.Nonempty := by
    let e := (Fintype.equivFin V).symm
    refine ⟨Fintype.card V, e, fun r => ⟨0, ?_⟩⟩
    rw [CopsCatchWithin]
    exact e.surjective r
  exact le_of_not_gt fun hk => not_copsWin_of_sparse hs hd hk (Nat.sInf_mem hne)

/-! ## Points and nonvertical lines over a finite field -/

def affineOn {K : Type} [Field K] (p l : K × K) : Prop :=
  p.2 = l.1 * p.1 + l.2

/-- The incidence graph of affine points and nonvertical lines over `K`. -/
def affineGraph (K : Type) [Field K] : SimpleGraph ((K × K) ⊕ (K × K)) where
  Adj
    | .inl p, .inr l | .inr l, .inl p => affineOn p l
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

lemma affine_inc {K : Type} [Field K] (x y a b : K) :
    (affineGraph K).Adj (.inl (x, y)) (.inr (a, b)) ↔ y = a * x + b :=
  Iff.rfl

variable {K : Type} [Field K]

/-- Two points on two lines force either the points or the lines to coincide. -/
private lemma affine_rectangle {p q l m : K × K}
    (hpl : affineOn p l) (hpm : affineOn p m) (hql : affineOn q l) (hqm : affineOn q m) :
    p = q ∨ l = m := by
  unfold affineOn at *
  have h : (l.1 - m.1) * (p.1 - q.1) = 0 := by
    calc
      _ = ((l.1 * p.1 + l.2) - (m.1 * p.1 + m.2)) -
          ((l.1 * q.1 + l.2) - (m.1 * q.1 + m.2)) := by ring
      _ = 0 := by rw [← hpl, ← hpm, ← hql, ← hqm]; simp
  rcases mul_eq_zero.mp h with ha | hx
  · have he := hpl.symm.trans hpm
    rw [sub_eq_zero.mp ha] at he
    exact Or.inr (Prod.ext (sub_eq_zero.mp ha) (add_left_cancel he))
  · exact Or.inl (Prod.ext (sub_eq_zero.mp hx) (by rw [hpl, hql, sub_eq_zero.mp hx]))

private lemma affine_sparse : SparseAround (affineGraph K) := by
  rintro (p | l) (q | m) (x | x) (y | y) hne hx hy hvx hvy <;>
    simp [Step, affineGraph] at *
  · exact (affine_rectangle hx hy hvx hvy).resolve_left hne
  · exact hvx.symm.trans hvy
  · exact hvx.symm.trans hvy
  · exact (affine_rectangle hx hvx hy hvy).resolve_right hne

private lemma affine_connected : (affineGraph K).Connected := by
  -- Every point lies on a line of slope one meeting the horizontal axis.
  have point (x y : K) :
      (affineGraph K).Reachable (.inr (0, 0)) (.inl (x, y)) := by
    have h₁ := (affine_inc (x - y) 0 0 0).mpr (by ring)
    have h₂ := (affine_inc (x - y) 0 1 (y - x)).mpr (by ring)
    have h₃ := (affine_inc x y 1 (y - x)).mpr (by ring)
    exact h₁.symm.reachable.trans (h₂.reachable.trans h₃.symm.reachable)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inr (0, 0), ?_⟩
  rintro (⟨x, y⟩ | ⟨a, b⟩)
  · exact point x y
  · exact (point 0 b).trans ((affine_inc 0 b a b).mpr (by simp)).reachable

private lemma affine_many [Fintype K] :
    ManyNeighbors (affineGraph K) (Fintype.card K) := by
  let e := (Fintype.equivFin K).symm
  rintro (⟨x, y⟩ | ⟨a, b⟩)
  · -- Choose the slope freely through a given point.
    refine ⟨fun i => .inr (e i, y - e i * x), ?_, ?_⟩
    · intro i j h
      exact e.injective (congrArg Prod.fst (Sum.inr.inj h))
    · intro i
      exact (affine_inc x y (e i) (y - e i * x)).mpr (by ring)
  · -- Choose the first coordinate freely on a given line.
    refine ⟨fun i => .inl (e i, a * e i + b), ?_, ?_⟩
    · intro i j h
      exact e.injective (congrArg Prod.fst (Sum.inl.inj h))
    · intro i
      exact ((affine_inc (e i) (a * e i + b) a b).mpr rfl).symm

private theorem affine_properties (K : Type) [Field K] [Fintype K] :
    (affineGraph K).Connected ∧ SparseAround (affineGraph K) ∧
      ManyNeighbors (affineGraph K) (Fintype.card K) :=
  ⟨affine_connected, affine_sparse, affine_many⟩

/-- Put one cop on each horizontal line. Against a nonhorizontal line, move
each cop to its intersection with the robber's line, covering every exit. -/
private theorem horizontal_strategy (K : Type) [Field K] [Fintype K]
    (G : SimpleGraph ((K × K) ⊕ (K × K)))
    (hi : ∀ x y a b : K, G.Adj (.inl (x, y)) (.inr (a, b)) ↔ y = a * x + b)
    (hr : ∀ l l' : K × K, ¬ G.Adj (.inr l) (.inr l')) :
    CopsWin G (Fintype.card K) := by
  let e := (Fintype.equivFin K).symm
  let c : Fin (Fintype.card K) → (K × K) ⊕ (K × K) := fun i => .inr (0, e i)
  have can_move (x y : K) : G.Adj (c (e.symm y)) (.inl (x, y)) := by
    apply SimpleGraph.Adj.symm
    exact (hi _ _ _ _).mpr (by simp)
  refine ⟨c, ?_⟩
  rintro (⟨x, y⟩ | ⟨a, b⟩)
  · -- Only the cop at height y needs to move.
    let c' := Function.update c (e.symm y) (.inl (x, y))
    refine ⟨1, Or.inr ⟨c', ?_, Or.inl ⟨e.symm y, by simp [c']⟩⟩⟩
    intro i
    by_cases h : i = e.symm y
    · subst i
      exact Or.inr (by simpa [c'] using can_move x y)
    · exact Or.inl (by simp [c', h])
  · by_cases ha : a = 0
    · exact ⟨0, ⟨e.symm b, by simp [c, ha]⟩⟩
    let p : Fin (Fintype.card K) → (K × K) ⊕ (K × K) :=
      fun i => .inl ((e i - b) / a, e i)
    have hp (i) : G.Adj (p i) (.inr (a, b)) := by
      apply (hi _ _ _ _).mpr
      rw [mul_div_cancel₀ _ ha, sub_add_cancel]
    refine ⟨2, Or.inr ⟨p, ?_, Or.inr ?_⟩⟩
    · intro i
      exact Or.inr (SimpleGraph.Adj.symm ((hi _ _ _ _).mpr (by simp)))
    · rintro r' (rfl | hadj)
      · exact Or.inr ⟨fun _ => .inr (a, b), fun i => Or.inr (hp i),
          Or.inl ⟨e.symm 0, rfl⟩⟩
      · rcases r' with ⟨x, y⟩ | l
        · have hy := (hi _ _ _ _).mp hadj.symm
          have hx : (y - b) / a = x := by
            rw [div_eq_iff ha, hy, add_sub_cancel_right, mul_comm]
          exact Or.inl ⟨e.symm y, by simp [p, hx]⟩
        · exact (hr _ _ hadj).elim

/-- The cop number of the affine incidence graph with the vertical lines
omitted is exactly the cardinality of the field. -/
theorem meyniel_conjecture.variants.affine_exact (K : Type) [Field K] [Fintype K] :
    (affineGraph K).Connected ∧ copNumber (affineGraph K) = Fintype.card K := by
  obtain ⟨hc, hs, hd⟩ := affine_properties K
  exact ⟨hc, le_antisymm
    (Nat.sInf_le (horizontal_strategy K (affineGraph K) affine_inc (fun _ _ h => h)))
    (le_copNumber_of_sparse hs hd)⟩

/-- For each prime p there is a connected graph with 2p² vertices and cop number p. -/
theorem meyniel_conjecture.variants.prime_examples (p : ℕ) (hp : p.Prime) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ Fintype.card V = 2 * p ^ 2 ∧ copNumber G = p := by
  let : Fact p.Prime := ⟨hp⟩
  let K := ZMod p
  obtain ⟨hc, he⟩ := meyniel_conjecture.variants.affine_exact (ZMod p)
  refine ⟨(K × K) ⊕ (K × K), inferInstance, affineGraph K, hc, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, K, ZMod.card]
    ring
  · simpa only [ZMod.card] using he

/-- The square-root order in Meyniel's proposed upper bound is necessary.
The equality is the integer form of c(G) = √(n / 2). -/
theorem meyniel_conjecture.variants.square_root_examples (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ N ≤ Fintype.card V ∧ Fintype.card V = 2 * copNumber G ^ 2 := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  obtain ⟨V, f, G, hc, hn, he⟩ := meyniel_conjecture.variants.prime_examples p hp
  refine ⟨V, f, G, hc, ?_, by rw [he, hn]⟩
  rw [hn]
  have h : p ≤ p ^ 2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right p hp.one_le
  omega

end MeynielConjecture

namespace MeynielConjecture

/-! ## The girth bound -/

open SimpleGraph SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

private theorem no_triangle (hg : 5 ≤ G.egirth) {r x y : V}
    (hx : G.Adj r x) (hy : G.Adj r y) (hxy : G.Adj x y) : False := by
  let w := cons hx (cons hxy (cons hy.symm nil))
  have hc : w.IsCycle := by
    rw [isCycle_iff_isPath_tail_and_le_length, isPath_def]
    simp [w, hx.ne.symm, hy.ne.symm, hxy.ne]
  have h := le_egirth.mp hg _ w hc
  exact (by decide : ¬ (5 : ENat) ≤ 3) h

private theorem sparse_of_girth (hg : 5 ≤ G.egirth) : SparseAround G := by
  intro r v x y hrv hx hy hvx hvy
  rcases hvx with rfl | hvx
  · rcases hvy with h | h
    · exact h
    · exact (no_triangle hg hx hy h).elim
  rcases hvy with rfl | hvy
  · exact (no_triangle hg hy hx hvx).elim
  by_contra hxy
  let w := cons hx (cons hvx.symm (cons hvy (cons hy.symm nil)))
  have hc : w.IsCycle := by
    rw [isCycle_iff_isPath_tail_and_le_length, isPath_def]
    simp [w, hx.ne.symm, hvx.ne.symm, hvy.ne, hy.ne.symm, hxy, hrv.symm]
  have h := le_egirth.mp hg _ w hc
  exact (by decide : ¬ (5 : ENat) ≤ 4) h

/-- Aigner–Fromme. For girth at least five the cop number is at least
the minimum degree. The extended girth includes forests. -/
theorem meyniel_conjecture.variants.girth_five_lower_bound [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : 5 ≤ G.egirth) :
    G.minDegree ≤ copNumber G := by
  apply le_copNumber_of_sparse (sparse_of_girth hg)
  intro x
  have h : Fintype.card (Fin G.minDegree) ≤ Fintype.card (G.neighborSet x) := by
    rw [Fintype.card_fin, card_neighborSet_eq_degree]
    exact G.minDegree_le_degree x
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨fun i => f i, Subtype.val_injective.comp f.injective, fun i => (f i).property⟩

variable {V W : Type*} {G : SimpleGraph V}

/-! ## Preserving the cop number when adding vertices -/

/-- Replace each vertex by a clique. Adjacent fibres are joined completely. -/
private def expand (G : SimpleGraph V) (π : W → V) : SimpleGraph W where
  Adj x y := x ≠ y ∧ Step G (π x) (π y)
  symm := ⟨by
    rintro x y ⟨hn, h | h⟩
    · exact ⟨hn.symm, Or.inl h.symm⟩
    · exact ⟨hn.symm, Or.inr h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem expand_step {π : W → V} {x y : W} :
    Step (expand G π) x y ↔ Step G (π x) (π y) := by
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact h.2
  · intro h
    by_cases he : x = y
    · exact Or.inl he
    · exact Or.inr ⟨he, h⟩

/-- Projecting the cops and lifting the robber shows that a clique expansion
does not decrease the cop number. -/
private theorem project_win {π : W → V} (ι : V → W) (hs : Function.LeftInverse π ι)
    {k : ℕ} (hw : CopsWin (expand G π) k) : CopsWin G k := by
  have go (m : ℕ) (c : Fin k → W) (r : V)
      (h : CopsCatchWithin (expand G π) k m c (ι r)) :
      CopsCatchWithin G k m (π ∘ c) r := by
    induction m generalizing c r with
    | zero =>
      rw [CopsCatchWithin] at *
      obtain ⟨i, hi⟩ := h
      exact ⟨i, (congrArg π hi).trans (hs r)⟩
    | succ m ih =>
      rw [CopsCatchWithin] at h ⊢
      rcases h with ⟨i, hi⟩ | ⟨c', hm, h'⟩
      · exact Or.inl ⟨i, (congrArg π hi).trans (hs r)⟩
      refine Or.inr ⟨π ∘ c', fun i => expand_step.mp (hm i), ?_⟩
      rcases h' with ⟨i, hi⟩ | h'
      · exact Or.inl ⟨i, (congrArg π hi).trans (hs r)⟩
      exact Or.inr fun r' hr' => ih c' r' (h' (ι r')
        (expand_step.mpr (by rw [hs r, hs r']; exact hr')))
  obtain ⟨c, hc⟩ := hw
  refine ⟨π ∘ c, fun r => ?_⟩
  obtain ⟨m, hm⟩ := hc (ι r)
  exact ⟨m, go m c r hm⟩

/-- Simulate the original game on representatives of the fibres. When a cop
and the robber project to the same vertex, at most one extra move is needed. -/
private theorem lift_win {π : W → V} (ι : V → W) (hs : Function.LeftInverse π ι)
    {k : ℕ} (hw : CopsWin G k) : CopsWin (expand G π) k := by
  have reach (c : Fin k → V) (r : W) (i : Fin k) (hi : c i = π r) :
      ∃ d : Fin k → W, (∀ j, Step (expand G π) ((ι ∘ c) j) (d j)) ∧ ∃ j, d j = r := by
    refine ⟨Function.update (ι ∘ c) i r, ?_, i, by simp⟩
    intro j
    by_cases hj : j = i
    · subst j
      apply expand_step.mpr
      exact Or.inl (by simp [hi, hs (π r)])
    · exact Or.inl (by simp [hj])
  have go (m : ℕ) (c : Fin k → V) (r : W) (h : CopsCatchWithin G k m c (π r)) :
      CopsCatchWithin (expand G π) k (m + 1) (ι ∘ c) r := by
    rw [CopsCatchWithin]
    induction m generalizing c r with
    | zero =>
      rw [CopsCatchWithin] at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨d, hm, hc⟩ := reach c r i hi
      exact Or.inr ⟨d, hm, Or.inl hc⟩
    | succ m ih =>
      rw [CopsCatchWithin] at h
      rcases h with ⟨i, hi⟩ | ⟨c', hm, h'⟩
      · obtain ⟨d, hmove, hc⟩ := reach c r i hi
        exact Or.inr ⟨d, hmove, Or.inl hc⟩
      rcases h' with ⟨i, hi⟩ | h'
      · refine Or.inr ⟨Function.update (ι ∘ c') i r, ?_, Or.inl ⟨i, by simp⟩⟩
        intro j
        apply expand_step.mpr
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self, Function.comp_apply, hs (c i), hi] using hm i
        · simpa only [Function.update_of_ne hj, Function.comp_apply, hs (c j), hs (c' j)] using hm j
      · refine Or.inr ⟨ι ∘ c', fun i => expand_step.mpr ?_, Or.inr ?_⟩
        · simpa only [Function.comp_apply, hs (c i), hs (c' i)] using hm i
        · intro r' hr'
          rw [CopsCatchWithin]
          exact ih c' r' (h' (π r') (expand_step.mp hr'))
  obtain ⟨c, hc⟩ := hw
  refine ⟨ι ∘ c, fun r => ?_⟩
  obtain ⟨m, hm⟩ := hc (π r)
  exact ⟨m + 1, go m c r hm⟩

universe u

variable {V : Type u} {W : Type*} {G : SimpleGraph V}

private theorem expand_connected {π : W → V} (ι : V → W) (hs : Function.LeftInverse π ι)
    (hc : G.Connected) : (expand G π).Connected := by
  let f : G →g expand G π :=
    ⟨ι, fun {x y} h => ⟨hs.injective.ne h.ne, Or.inr (by rw [hs x, hs y]; exact h)⟩⟩
  obtain ⟨u, hu⟩ := G.connected_iff_exists_forall_reachable.mp hc
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨f u, fun y => ((hu (π y)).map f).trans ?_⟩
  have h : Step (expand G π) (ι (π y)) y := expand_step.mpr (Or.inl (hs _))
  change (expand G π).Reachable (ι (π y)) y
  rcases h with h | h
  · rw [h]
  · exact h.reachable

/-- Any number of new vertices can be added to a connected graph while
preserving connectivity and cop number. Expand one vertex to a clique. -/
theorem meyniel_conjecture.variants.enlarge [Fintype V] (hc : G.Connected)
    (n : ℕ) (hn : Fintype.card V ≤ n) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ Fintype.card W = n ∧ copNumber H = copNumber G := by
  obtain ⟨v⟩ := hc.nonempty
  let π : V ⊕ Fin (n - Fintype.card V) → V := Sum.elim id (fun _ => v)
  have hs : Function.LeftInverse π Sum.inl := fun _ => rfl
  refine ⟨V ⊕ Fin (n - Fintype.card V), inferInstance, expand G π,
    expand_connected Sum.inl hs hc, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hn]
  · unfold copNumber
    congr 1
    ext k
    exact ⟨project_win Sum.inl hs, lift_win Sum.inl hs⟩

/-- Every order n ≥ 8 admits a connected graph with prime cop number p
and 2p² ≤ n < 8p². In particular the maximum cop number at each such
order exceeds √(n/8). -/
theorem meyniel_conjecture.variants.all_orders (n : ℕ) (hn : 8 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ Fintype.card V = n ∧
      (copNumber G).Prime ∧ 2 * copNumber G ^ 2 ≤ n ∧ n < 8 * copNumber G ^ 2 := by
  let m := (n / 8).sqrt
  have hm : 0 < m := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul m hm.ne'
  have lo : 2 * p ^ 2 ≤ n := calc
    _ ≤ 2 * (2 * m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi 2)
    _ = 8 * m ^ 2 := by ring
    _ ≤ n := by
      have h : m * m ≤ n / 8 := Nat.sqrt_le _
      rw [sq]
      omega
  have hi : n < 8 * p ^ 2 := by
    have h := (Nat.lt_succ_sqrt' (n / 8)).trans_le (Nat.pow_le_pow_left hlo 2)
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mp h
  obtain ⟨V, f, G, hc, hv, he⟩ := meyniel_conjecture.variants.prime_examples p hp
  obtain ⟨W, g, H, hc', hw, he'⟩ :=
    meyniel_conjecture.variants.enlarge hc n (hv.trans_le lo)
  exact ⟨W, g, H, hc', hw, by rw [he', he]; exact ⟨hp, lo, hi⟩⟩

end MeynielConjecture
