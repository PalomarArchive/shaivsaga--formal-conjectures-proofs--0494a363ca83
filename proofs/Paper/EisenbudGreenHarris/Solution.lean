/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section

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

end

open MvPolynomial

namespace EisenbudGreenHarris

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {k : Type*} [Field k]

open Finset
open scoped Classical
noncomputable section

private abbrev Exp (n : ℕ) := Fin n →₀ ℕ
private abbrev Fam (n : ℕ) := Finset (Exp n)
private abbrev unitExp (i : Fin n) : Exp n := Finsupp.single i 1
private abbrev lead (p : MvPolynomial (Fin n) k) := MonomialOrder.lex.degree p
private abbrev piece (I : Ideal (MvPolynomial (Fin n) k)) (e : ℕ) :=
  Submodule.restrictScalars k I ⊓ homogeneousSubmodule (Fin n) k e

private def layer (n e : ℕ) : Fam n := (Finsupp.finite_of_degree_eq e).toFinset
private def pivots (I : Ideal (MvPolynomial (Fin n) k)) (e : ℕ) : Fam n :=
  (layer n e).filter fun u => ∃ p : piece I e, p ≠ 0 ∧ lead p.val = u

private lemma pivot_mem {I : Ideal (MvPolynomial (Fin n) k)} {e : ℕ}
    {p : piece I e} (hp : p ≠ 0) : lead p.val ∈ pivots I e := by
  refine mem_filter.mpr ⟨?_, p, hp, rfl⟩
  have h : p.val.IsHomogeneous e := p.property.2
  have h' : p.val ≠ 0 := fun a => hp (Subtype.ext a)
  simpa [layer] using (show (lead p.val).degree = e from
    by_contra fun hne => (MonomialOrder.coeff_degree_ne_zero_iff.mpr h') (h.coeff_eq_zero hne))

private lemma pivot_deg {I : Ideal (MvPolynomial (Fin n) k)} {e : ℕ} {u : Exp n}
    (hu : u ∈ pivots I e) : u.degree = e := by
  simpa [layer] using (mem_filter.mp hu).1

private lemma mono_pivot {I : Ideal (MvPolynomial (Fin n) k)} {e : ℕ} {u : Exp n}
    (hu : u.degree = e) (hm : monomial u (1 : k) ∈ I) : u ∈ pivots I e := by
  let p : piece I e := ⟨monomial u 1, hm, isHomogeneous_monomial _ hu⟩
  have h : p ≠ 0 := fun a => one_ne_zero (monomial_eq_zero.mp (congrArg Subtype.val a))
  simpa [p, lead, MonomialOrder.degree_monomial] using pivot_mem h

private lemma pivot_step {I : Ideal (MvPolynomial (Fin n) k)} {e : ℕ} {u : Exp n}
    (hu : u ∈ pivots I e) (i : Fin n) : u + unitExp i ∈ pivots I (e + 1) := by
  obtain ⟨p, hp, rfl⟩ := (mem_filter.mp hu).2
  have h : p.val.IsHomogeneous e := p.property.2
  have hn : p.val ≠ 0 := fun a => hp (Subtype.ext a)
  let q : piece I (e + 1) :=
    ⟨p.val * X i, I.mul_mem_right _ p.property.1, h.mul (isHomogeneous_X _ _)⟩
  have hq : q ≠ 0 := fun a => mul_ne_zero hn (X_ne_zero i) (congrArg Subtype.val a)
  simpa [q, lead, MonomialOrder.degree_mul hn (X_ne_zero i), MonomialOrder.degree_X] using
    pivot_mem hq

-- Projection to the pivot coefficients is injective. For the opposite inequality,
-- take one witness per pivot and test a dependence at its greatest nonzero index.
private lemma hilbert_pivots (I : Ideal (MvPolynomial (Fin n) k)) (e : ℕ) :
    hilbertFunction I e = (pivots I e).card := by
  let V := piece I e
  let S := pivots I e
  let f : V →ₗ[k] (S → k) := LinearMap.pi fun u => (lcoeff k u.val).comp V.subtype
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro p h
    by_contra hp
    exact (MonomialOrder.coeff_degree_ne_zero_iff.mpr
      (show p.val ≠ 0 from fun a => hp (Subtype.ext a)))
        (congrFun h ⟨lead p.val, pivot_mem hp⟩)
  let := Module.Finite.of_injective f inj
  change Module.finrank k V = S.card
  refine le_antisymm ?_ ?_
  · simpa [Module.finrank_pi, S] using (LinearMap.finrank_le_finrank_of_injective inj)
  have ex (u : S) : ∃ p : V, p ≠ 0 ∧ lead p.val = u.val := (mem_filter.mp u.property).2
  choose g hn hg using ex
  have li : LinearIndependent k g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hi
    obtain ⟨u, hu, hm⟩ := (univ.filter fun j => c j ≠ 0).exists_max_image
      (fun j => toLex j.val) ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have h := congrArg ((lcoeff k u.val).comp V.subtype) hc
    rw [map_sum, map_zero, sum_eq_single u] at h
    · rw [map_smul, smul_eq_mul] at h
      have h' : lcoeff k u.val (g u).val ≠ 0 := by
        rw [← hg u]
        exact MonomialOrder.coeff_degree_ne_zero_iff.mpr (fun a => hn u (Subtype.ext a))
      exact mul_ne_zero (mem_filter.mp hu).2 h' h
    · intro j hj hju
      rw [map_smul, smul_eq_mul]
      by_cases h0 : c j = 0
      · rw [h0, zero_mul]
      apply mul_eq_zero_of_right
      apply MonomialOrder.coeff_eq_zero_of_lt (m := MonomialOrder.lex)
      change MonomialOrder.lex.toSyn (lead (g j).val) < MonomialOrder.lex.toSyn u.val
      rw [MonomialOrder.lex_lt_iff, hg]
      exact lt_of_le_of_ne (hm j (mem_filter.mpr ⟨hj, h0⟩))
        (fun a => hju (Subtype.ext (toLex.injective a)))
    · simp
  simpa [S] using li.fintype_card_le_finrank

-- A level of a box, with coordinates outside s held fixed at z.
private def grid (m : Fin n → ℕ) (s : Finset (Fin n)) (z : Fin n → ℕ) (e : ℕ) : Fam n :=
  (layer n e).filter fun x => (∀ i, x i < m i) ∧ ∀ i ∉ s, x i = z i

variable {m : Fin n → ℕ} {s : Finset (Fin n)} {z : Fin n → ℕ} {e : ℕ}
  {x y : Exp n} {i j : Fin n} {A B D E P Q : Fam n}

private lemma grid_iff : x ∈ grid m s z e ↔
    x.degree = e ∧ (∀ i, x i < m i) ∧ ∀ i ∉ s, x i = z i := by
  simp [grid, layer]

private lemma bump (hx : x ∈ grid m s z e) (hi : i ∈ s) (h : x i + 1 < m i) :
    x + unitExp i ∈ grid m s z (e + 1) := by
  obtain ⟨hd, hb, hf⟩ := grid_iff.mp hx
  refine grid_iff.mpr ⟨by simp [unitExp, hd], fun j => ?_, fun j hj => ?_⟩
  · by_cases hij : i = j
    · subst j; simpa [unitExp] using h
    · simpa [unitExp, Finsupp.single_apply, hij] using hb j
  · simpa [unitExp, Finsupp.single_apply, show i ≠ j by grind] using hf j hj

private lemma unbump (hy : y ∈ grid m s z (e + 1)) (hi : i ∈ s) (h : 0 < y i) :
    ∃ u ∈ grid m s z e, u + unitExp i = y := by
  obtain ⟨u, rfl⟩ := le_iff_exists_add'.mp
    (show unitExp i ≤ y from Finsupp.single_le_iff.mpr h)
  obtain ⟨hd, hb, hf⟩ := grid_iff.mp hy
  refine ⟨u, grid_iff.mpr ⟨by simpa [unitExp] using hd, fun j =>
    lt_of_le_of_lt (Nat.le_add_right _ _) (hb j), fun j hj => ?_⟩, rfl⟩
  simpa [unitExp, Finsupp.single_apply, show i ≠ j by grind] using hf j hj

private def rank (x : Exp n) := ((layer n x.degree).filter fun y => toLex y < toLex x).card
private def score (A : Fam n) := ∑ x ∈ A, rank x
private def Top (D A : Fam n) := ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ D → toLex x < toLex y → y ∈ A

private lemma better (hx : x ∈ A) (hy : y ∉ A) (hd : x.degree = y.degree)
    (hlt : toLex x < toLex y) :
    #(insert y (A.erase x)) = #A ∧ score A < score (insert y (A.erase x)) := by
  have h : rank x < rank y := by
    unfold rank
    rw [← hd]
    apply card_lt_card
    refine ⟨fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, lt_trans (mem_filter.mp ha).2 hlt⟩, fun h => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨by simp [layer], hlt⟩))).2
  have he : y ∉ A.erase x := fun H => hy (mem_of_mem_erase H)
  refine ⟨by rw [card_insert_of_notMem he, card_erase_add_one hx], ?_⟩
  unfold score
  rw [sum_insert he, ← add_sum_erase _ _ hx]
  exact Nat.add_lt_add_right h _

private lemma above (h : Top D B) (hB : B ⊆ D) (hc : #Q ≤ #B) (hx : x ∈ D)
    (hall : ∀ y ∈ D, toLex x ≤ toLex y → y ∈ Q) : x ∈ B := by
  by_contra hn
  have hs : insert x B ⊆ Q := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hall _ hx le_rfl
    exact hall _ (hB hy) (le_of_not_gt fun ht => hn (h hy hx ht))
  have := (card_le_card hs).trans hc
  rw [card_insert_of_notMem hn] at this
  omega

private lemma top_sub (ha : Top D A) (hb : Top D B) (hA : A ⊆ D) (hB : B ⊆ D)
    (hc : #A ≤ #B) : A ⊆ B := by
  intro x hx
  refine above hb hB hc (hA hx) fun y hy h => ?_
  rcases h.eq_or_lt with h | h
  · rwa [← toLex.injective h]
  exact ha hx hy h

private def Best (D A P : Fam n) := P ⊆ D ∧ #P = #A ∧
  ∀ U ⊆ D, #U = #A → score U ≤ score P

private lemma best_exists (hA : A ⊆ D) : ∃ P, Best D A P := by
  obtain ⟨P, hp, hm⟩ := (D.powerset.filter fun U => #U = #A).exists_max_image score
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr hA, rfl⟩⟩
  obtain ⟨hs, hc⟩ := mem_filter.mp hp
  exact ⟨P, mem_powerset.mp hs, hc, fun U hU he => hm U (mem_filter.mpr ⟨mem_powerset.mpr hU, he⟩)⟩

private lemma Best.top (hb : Best (grid m s z e) A P) : Top (grid m s z e) P := by
  intro x hx y hy h
  by_contra hn
  obtain ⟨hc, hs⟩ := better hx hn
    ((grid_iff.mp (hb.1 hx)).1.trans (grid_iff.mp hy).1.symm) h
  exact hs.not_ge (hb.2.2 _ (insert_subset hy (erase_subset _ _ |>.trans hb.1)) (hc.trans hb.2.1))

private def Links (s : Finset (Fin n)) (E A B : Fam n) :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃i⦄, i ∈ s → x + unitExp i ∈ E → x + unitExp i ∈ B

-- Two consecutive levels can be rearranged simultaneously, keeping every
-- edge from the lower family inside the upper one.
private def CL (m : Fin n → ℕ) (s : Finset (Fin n)) :=
  ∀ (z : Fin n → ℕ) (e : ℕ) (A B P Q : Fam n),
    A ⊆ grid m s z e → B ⊆ grid m s z (e+1) → Links s (grid m s z (e+1)) A B →
    Best (grid m s z e) A P → Best (grid m s z (e+1)) B Q →
    Links s (grid m s z (e+1)) P Q

private def cut (i : Fin n) (t : ℕ) (A : Fam n) := A.filter fun x => x i = t

private lemma slice (hi : i ∈ s) (t : ℕ) :
    cut i t (grid m s z e) = grid m (s.erase i) (Function.update z i t) e := by
  ext u
  simp only [cut, mem_filter, grid_iff, mem_erase, Function.update_apply]
  grind

private lemma sliced (i : Fin n) (hA : A ⊆ grid m s z e) :
    ∃ P ⊆ grid m s z e, #P = #A ∧
    ∀ t, Best (cut i t (grid m s z e)) (cut i t A) (cut i t P) := by
  have ex (t : ℕ) := best_exists (filter_subset_filter (fun u : Exp n => u i = t) hA)
  choose C h using ex
  let P := (grid m s z e).filter fun u => u ∈ C (u i)
  have hb (t : ℕ) : Best (cut i t (grid m s z e)) (cut i t A) (cut i t P) := by
    have he : cut i t P = C t := by
      ext u
      simp only [cut, mem_filter, P]
      constructor
      · rintro ⟨⟨_, hu⟩, rfl⟩; exact hu
      · intro hu
        obtain ⟨hg, he⟩ := mem_filter.mp ((h t).1 hu)
        exact ⟨⟨hg, by rwa [he]⟩, he⟩
    rw [he]
    exact h t
  have hs : P ⊆ grid m s z e := filter_subset _ _
  have maps {U : Fam n} (hU : U ⊆ grid m s z e) : ∀ u ∈ U, u i ∈ range (m i) :=
    fun _ hu => mem_range.mpr ((grid_iff.mp (hU hu)).2.1 i)
  refine ⟨P, hs, ?_, hb⟩
  rw [card_eq_sum_card_fiberwise (f := fun u : Exp n => u i) (maps hs),
      card_eq_sum_card_fiberwise (f := fun u : Exp n => u i) (maps hA)]
  exact sum_congr rfl fun t _ => (hb t).2.1

-- Compression in all the fibers over i respects the edges parallel to i:
-- translation identifies consecutive fibers in the two levels.
private lemma slice_links (hi : i ∈ s) (ih : CL m (s.erase i))
    (ha : A ⊆ grid m s z e) (hb : B ⊆ grid m s z (e+1))
    (hl : Links s (grid m s z (e+1)) A B)
    (hp : ∀ t, Best (cut i t (grid m s z e)) (cut i t A) (cut i t P))
    (hq : ∀ t, Best (cut i t (grid m s z (e+1))) (cut i t B) (cut i t Q)) :
    Links s (grid m s z (e+1)) P Q := by
  intro x hx j hj hxy
  have px := hp (x i)
  have xp : x ∈ cut i (x i) P := mem_filter.mpr ⟨hx, rfl⟩
  by_cases he : j = i
  · subst j
    have q := hq (x i + 1)
    have hxy' : x + unitExp i ∈ cut i (x i+1) (grid m s z (e+1)) :=
      mem_filter.mpr ⟨hxy, by simp [unitExp]⟩
    have hi' : x i + 1 < m i := by simpa [unitExp] using (grid_iff.mp hxy).2.1 i
    let f := fun u : Exp n => u + unitExp i
    have inj : Function.Injective f := fun _ _ h => add_right_cancel h
    have hc : #((cut i (x i) P).image f) ≤ #(cut i (x i+1) Q) := by
      rw [card_image_of_injective _ inj, px.2.1, q.2.1, ← card_image_of_injective (cut i (x i) A) inj]
      apply card_le_card
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      obtain ⟨hu, he⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hl hu hi (bump (ha hu) hi (he.symm ▸ hi')), by simp [f, unitExp, he]⟩
    have pt : Top (cut i (x i) (grid m s z e)) (cut i (x i) P) := by
      rw [slice hi] at px ⊢; exact px.top
    have qt : Top (cut i (x i+1) (grid m s z (e+1))) (cut i (x i+1) Q) := by
      rw [slice hi] at q ⊢; exact q.top
    suffices x + unitExp i ∈ cut i (x i+1) Q from (mem_filter.mp this).1
    apply above qt q.1 hc hxy'
    intro y hy ht
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    obtain ⟨u, hu, rfl⟩ := unbump hy hi (by omega)
    have he' : u i = x i := by simpa [unitExp] using he
    refine mem_image.mpr ⟨u, ?_, rfl⟩
    have hle : toLex x ≤ toLex u := le_of_add_le_add_right
      (show toLex x + toLex (unitExp i) ≤ toLex u + toLex (unitExp i) from ht)
    rcases hle.eq_or_lt with h | h
    · rwa [← toLex.injective h]
    exact pt xp (mem_filter.mpr ⟨hu, he'⟩) h
  · have q := hq (x i)
    have al := filter_subset_filter (fun u : Exp n => u i = x i) ha
    have bl := filter_subset_filter (fun u : Exp n => u i = x i) hb
    have l : Links (s.erase i) (cut i (x i) (grid m s z (e+1))) (cut i (x i) A) (cut i (x i) B) := by
      intro u hu k hk hk'
      exact mem_filter.mpr ⟨hl (mem_filter.mp hu).1 (mem_of_mem_erase hk) (mem_filter.mp hk').1,
        (mem_filter.mp hk').2⟩
    have hh : x + unitExp j ∈ cut i (x i) (grid m s z (e+1)) :=
      mem_filter.mpr ⟨hxy, by simp [unitExp, he]⟩
    unfold cut at px q l hh
    unfold cut at xp
    have sl (r : ℕ) := slice (m := m) (e := r) (z := z) hi (x i)
    unfold cut at sl
    rw [sl] at px q l hh al bl
    exact (mem_filter.mp (ih _ _ _ _ _ _ al bl l px q xp (mem_erase.mpr ⟨he, hj⟩) hh)).1

private def Opt (s : Finset (Fin n)) (D E A B : Fam n) :=
  ∀ U ⊆ D, #U = #A → ∀ V ⊆ E, #V ≤ #B → Links s E U V → score U ≤ score A

-- Among feasible families choose one of maximal sum of lexicographic ranks.
private lemma optimum (ha : A ⊆ D) (hb : B ⊆ E) (hl : Links s E A B) :
    ∃ U ⊆ D, #U = #A ∧ ∃ V ⊆ E, #V ≤ #B ∧ Links s E U V ∧ Opt s D E U V := by
  obtain ⟨U, hu, hm⟩ := (D.powerset.filter fun U => #U = #A ∧
    ∃ V ⊆ E, #V ≤ #B ∧ Links s E U V).exists_max_image score
      ⟨A, mem_filter.mpr ⟨mem_powerset.mpr ha, rfl, B, hb, le_rfl, hl⟩⟩
  obtain ⟨hd, hc, V, hv, hle, huv⟩ := mem_filter.mp hu
  refine ⟨U, mem_powerset.mp hd, hc, V, hv, hle, huv, ?_⟩
  intro X hX hxc Y hY hyc hxy
  exact hm _ (mem_filter.mpr ⟨mem_powerset.mpr hX, hxc.trans hc, Y, hY, hyc.trans hle, hxy⟩)

private def Compressed (s : Finset (Fin n)) (D A : Fam n) :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ D → toLex x < toLex y → y ∉ A → ∀ i ∈ s, x i ≠ y i

-- Compressing every slice in one direction preserves feasibility by induction.
-- If a slice had an inversion, this would strictly improve the score.
private lemma compressed (ih : ∀ i ∈ s, CL m (s.erase i))
    (ha : A ⊆ grid m s z e) (hb : B ⊆ grid m s z (e+1))
    (hl : Links s (grid m s z (e+1)) A B)
    (ho : Opt s (grid m s z e) (grid m s z (e+1)) A B) :
    Compressed s (grid m s z e) A := by
  intro x hx y hy hlt hn i hi he
  obtain ⟨U, hu, huc, hU⟩ := sliced i ha
  obtain ⟨V, hv, hvc, hV⟩ := sliced i hb
  have hle := ho _ hu huc _ hv hvc.le (slice_links hi (ih i hi) ha hb hl hU hV)
  have splitSum {W : Fam n} (hw : W ⊆ grid m s z e) :
      (∑ t ∈ range (m i), score (cut i t W)) = score W :=
    sum_fiberwise_of_maps_to (g := fun u : Exp n => u i)
      (fun _ h => mem_range.mpr ((grid_iff.mp (hw h)).2.1 i)) _
  apply hle.not_gt
  rw [← splitSum ha, ← splitSum hu]
  have sub (t : ℕ) : cut i t A ⊆ cut i t (grid m s z e) := filter_subset_filter _ ha
  refine sum_lt_sum (fun t _ => (hU t).2.2 _ (sub t) rfl)
    ⟨x i, mem_range.mpr ((grid_iff.mp (ha hx)).2.1 i), ?_⟩
  obtain ⟨hc, hs⟩ := better (show x ∈ cut i (x i) A from mem_filter.mpr ⟨hx, rfl⟩)
    (show y ∉ cut i (x i) A from fun h => hn (mem_filter.mp h).1)
    ((grid_iff.mp (ha hx)).1.trans (grid_iff.mp hy).1.symm) hlt
  exact hs.trans_le ((hU _).2.2 _ (insert_subset (mem_filter.mpr ⟨hy, he.symm⟩)
    ((erase_subset _ _).trans (sub _))) hc)

-- A transfer of t units from i to j preserves the degree and every other coordinate.
private lemma move (hx : x ∈ grid m s z e) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (t : ℕ) (ht : t ≤ x i) (hb : x j + t < m j) :
    ∃ u ∈ grid m s z e, u i + t = x i ∧ u j = x j + t ∧ ∀ k, k ≠ i → k ≠ j → u k = x k := by
  obtain ⟨v, rfl⟩ := le_iff_exists_add'.mp
    (show Finsupp.single i t ≤ x from Finsupp.single_le_iff.mpr ht)
  obtain ⟨hd, hc, hf⟩ := grid_iff.mp hx
  refine ⟨v + Finsupp.single j t, grid_iff.mpr ⟨by simpa using hd, ?_, ?_⟩,
    by simp [hne.symm], by simp [hne], ?_⟩
  · intro k
    by_cases h : j = k
    · subst k; simpa [Finsupp.single_apply, hne] using hb
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h), add_zero]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) (hc k)
  · intro k hk
    simpa [Finsupp.single_apply, show i ≠ k by grind, show j ≠ k by grind] using hf k hk
  · intro k h g
    simp [h.symm, g.symm]

private lemma earlier {u v : Exp n} {a : Fin n} (hu : u ∈ grid m s z e)
    (hv : v ∈ grid m s z e) (ha : ∀ k ∈ s, a ≤ k) (h : u a < v a) :
    toLex u < toLex v := by
  refine ⟨a, fun k hk => ?_, h⟩
  have hn : k ∉ s := fun he => hk.not_ge (ha _ he)
  exact ((grid_iff.mp hu).2.2 k hn).trans ((grid_iff.mp hv).2.2 k hn).symm

private lemma equal_degree {u v : Exp n} (hd : u.degree = v.degree) (h : u ≤ v) : u = v := by
  obtain ⟨w, rfl⟩ := le_iff_exists_add.mp h
  have : w = 0 := (Finsupp.degree_eq_zero_iff _).mp (by simpa using hd.symm)
  rw [this, add_zero]

private lemma diff_pair {u v : Exp n} (hu : u ∈ grid m s z e) (hv : v ∈ grid m s z e)
    (hlt : toLex u < toLex v) :
    ∃ a ∈ s, ∃ b ∈ s, a < b ∧ u a < v a ∧ v b < u b := by
  obtain ⟨a, h, ha⟩ := Finsupp.Lex.lt_iff.mp hlt
  have mem (i) (he : u i ≠ v i) : i ∈ s := by
    by_contra hn
    exact he (((grid_iff.mp hu).2.2 i hn).trans ((grid_iff.mp hv).2.2 i hn).symm)
  have hn : ¬u ≤ v := fun hle => hlt.ne (congrArg toLex
    (equal_degree ((grid_iff.mp hu).1.trans (grid_iff.mp hv).1.symm) hle))
  change ¬∀ i, u i ≤ v i at hn
  push Not at hn
  obtain ⟨b, hb⟩ := hn
  refine ⟨a, mem _ ha.ne, b, mem _ hb.ne', ?_, ha, hb⟩
  rcases lt_trichotomy a b with h' | rfl | h'
  · exact h'
  · exact (hb.not_ge ha.le).elim
  · exact (hb.ne' (h b h')).elim

-- If an inversion survives every proper compression, its last coordinate
-- increases. The middle coordinate lets us interpolate between the two terms.
private lemma last_rises (ha : A ⊆ grid m s z e) (hc : Compressed s (grid m s z e) A)
    (hx : x ∈ A) (hy : y ∈ grid m s z e) (hn : y ∉ A) (hlt : toLex x < toLex y)
    {a b : Fin n} (hA : a ∈ s) (hB : b ∈ s) (hab : a < b)
    (hmin : ∀ i ∈ s, a ≤ i) (hmax : ∀ i ∈ s, i ≤ b)
    (mid : ∃ j ∈ s, a < j ∧ j < b) : x b < y b := by
  have gx := ha hx
  have ne := hc hx hy hlt hn
  have ha' : x a < y a := lt_of_le_of_ne
    (le_of_not_gt fun h => hlt.asymm (earlier hy gx hmin h)) (ne a hA)
  by_contra! h
  have hb := lt_of_le_of_ne h (ne b hB).symm
  have block {u : Exp n} (hu : u ∈ grid m s z e) (h1 : toLex x < toLex u)
      (h2 : toLex u < toLex y) (h3 : ∃ j ∈ s, x j = u j) (h4 : ∃ j ∈ s, u j = y j) : False := by
    obtain ⟨j, hj, hj'⟩ := h3
    obtain ⟨k, hk, hk'⟩ := h4
    exact hc (by_contra fun h => hc hx hu h1 h j hj hj') hy h2 hn k hk hk'
  have middle (j) (hj : j ∈ s) (aj : a < j) (jb : j < b) : y j < x j := by
    by_contra! h
    have h' := lt_of_le_of_ne h (ne j hj)
    by_cases ht : y j - x j ≤ x b
    · obtain ⟨u, hu, _, uj, eq⟩ := move gx hB hj jb.ne' _ ht
        (by have := (grid_iff.mp hy).2.1 j; omega)
      have ua := eq a hab.ne aj.ne
      refine block hu ⟨j, fun k hk => (eq k (hk.trans jb).ne hk.ne).symm, ?_⟩
        (earlier hu hy hmin (by omega)) ⟨a, hA, ua.symm⟩ ⟨j, hj, by omega⟩
      change x j < u j; omega
    · obtain ⟨u, hu, uj, ub, eq⟩ := move hy hj hB jb.ne (x b - y b) (by omega)
        (by have := (grid_iff.mp gx).2.1 b; omega)
      have ua := eq a aj.ne hab.ne
      refine block hu (earlier gx hu hmin (by omega)) ⟨j, fun k hk => eq k hk.ne (hk.trans jb).ne, ?_⟩
        ⟨b, hB, by omega⟩ ⟨a, hA, ua⟩
      change u j < y j; omega
  obtain ⟨j, hj, aj, jb⟩ := mid
  let t := x b - y b
  have small : x a + t < y a := by
    by_contra! hh
    have he : y + Finsupp.single b t = x + Finsupp.single a t := by
      apply equal_degree
      · simp [(grid_iff.mp gx).1, (grid_iff.mp hy).1]
      intro k
      by_cases ka : k = a
      · subst k; simpa [Finsupp.single_apply, hab.ne'] using hh
      by_cases kb : k = b
      · subst k; simp [hab.ne, t, Nat.add_sub_of_le h]
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne kb, Finsupp.single_eq_of_ne ka, add_zero]
      by_cases hk : k ∈ s
      · exact (middle k hk (lt_of_le_of_ne (hmin k hk) (Ne.symm ka)) (lt_of_le_of_ne (hmax k hk) kb)).le
      rw [(grid_iff.mp gx).2.2 k hk, (grid_iff.mp hy).2.2 k hk]
    have hje : y j = x j := by
      simpa [Finsupp.single_apply, aj.ne, jb.ne'] using DFunLike.congr_fun he j
    exact (middle _ hj aj jb).ne hje
  obtain ⟨u, hu, ub, ua, eq⟩ := move gx hB hA hab.ne' t (Nat.sub_le _ _)
    (small.trans ((grid_iff.mp hy).2.1 a))
  dsimp [t] at ub ua small
  exact block hu (earlier gx hu hmin (by omega)) (earlier hu hy hmin (by omega))
    ⟨j, hj, (eq j jb.ne aj.ne').symm⟩ ⟨b, hB, by omega⟩

private lemma shift_lt {u v : Exp n} (h : u + unitExp i = v + unitExp j) (hij : i < j) :
    toLex u < toLex v := by
  by_contra! hn
  exact (show toLex (v + unitExp j) < toLex (u + unitExp i) from
    add_lt_add_of_le_of_lt hn (Finsupp.Lex.single_lt_iff.mpr hij)).ne (congrArg toLex h.symm)

-- Exchange x for y. There is at most one new upper neighbor, and one
-- neighbor of x whose only predecessor in A was x.
private lemma exchange (ha : A ⊆ grid m s z e) (hl : Links s E A B)
    (ho : Opt s (grid m s z e) E A B)
    (hx : x ∈ A) (hy : y ∈ grid m s z e) (hn : y ∉ A) (hlt : toLex x < toLex y)
    (hi : i ∈ s) (hp : x + unitExp i ∈ E)
    (loss : ∀ u ∈ A, ∀ k ∈ s, u + unitExp k = x + unitExp i → u = x)
    (j : Fin n) (gain : ∀ k ∈ s, k ≠ j → y + unitExp k ∈ E →
      ∃ u ∈ A, (u ≠ x ∨ k = i) ∧ ∃ r ∈ s, u + unitExp r = y + unitExp k) : False := by
  let V := insert (y + unitExp j) (B.erase (x + unitExp i)) ∩ E
  have hvcard : #V ≤ #B := (card_le_card (inter_subset_left)).trans
    ((card_insert_le _ _).trans (card_erase_add_one (hl hx hi hp)).le)
  obtain ⟨he, hs⟩ := better hx hn ((grid_iff.mp (ha hx)).1.trans (grid_iff.mp hy).1.symm) hlt
  apply hs.not_ge
  apply ho _ (insert_subset hy ((erase_subset _ _).trans ha)) he V inter_subset_right hvcard
  have keep (u) (hu : u ∈ A) (hne : u ≠ x) (k) (hk : k ∈ s) (h : u + unitExp k ∈ E) :
      u + unitExp k ∈ V :=
    mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨fun eq => hne (loss _ hu _ hk eq), hl hu hk h⟩), h⟩
  intro u hu k hk he'
  rcases mem_insert.mp hu with heq | hu
  · subst u
    by_cases h : k = j
    · subst k; exact mem_inter.mpr ⟨mem_insert_self .., he'⟩
    obtain ⟨v, hv, hne, r, hr, eq⟩ := gain k hk h he'
    have hmem : y + unitExp k ∈ B := by
      rw [← eq] at he' ⊢
      exact hl hv hr he'
    refine mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨?_, hmem⟩), he'⟩
    intro heq
    rcases hne with hvx | hki
    · exact hvx (loss _ hv _ hr (eq.trans heq))
    rw [hki] at heq
    exact hlt.ne (congrArg toLex (add_right_cancel heq).symm)
  exact keep u (mem_of_mem_erase hu) (ne_of_mem_erase hu) k hk he'

private lemma opt_top (hm : Monotone m) (ha : A ⊆ grid m s z e)
    (hl : Links s (grid m s z (e+1)) A B)
    (ho : Opt s (grid m s z e) (grid m s z (e+1)) A B)
    (hc : Compressed s (grid m s z e) A) : Top (grid m s z e) A := by
  intro u hu v hv huv
  by_contra hn
  obtain ⟨x, hx, low⟩ := A.exists_min_image toLex ⟨u, hu⟩
  obtain ⟨y, hy', high⟩ := (grid m s z e \ A).exists_max_image toLex ⟨v, mem_sdiff.mpr ⟨hv, hn⟩⟩
  obtain ⟨hy, ny⟩ := mem_sdiff.mp hy'
  have hlt := (low u hu).trans_lt (huv.trans_le (high v (mem_sdiff.mpr ⟨hv, hn⟩)))
  obtain ⟨p, hp, q, hq, hpq, _, _⟩ := diff_pair (ha hx) hy hlt
  obtain ⟨a, hA, hmin⟩ := s.exists_min_image id ⟨p, hp⟩
  obtain ⟨b, hB, hmax⟩ := s.exists_max_image id ⟨q, hq⟩
  change ∀ k ∈ s, a ≤ k at hmin
  change ∀ k ∈ s, k ≤ b at hmax
  have hab := (hmin _ hp).trans_lt (hpq.trans_le (hmax _ hq))
  have loss (w) (hw : w ∈ A) (k) (hk : k ∈ s) (he : w + unitExp k = x + unitExp b) : w = x := by
    rcases (hmax k hk).eq_or_lt with rfl | h
    · exact add_right_cancel he
    exact ((low _ hw).not_gt (shift_lt he h)).elim
  have gain (hpos : 0 < y b) (k) (hk : k ∈ s) (hne : k ≠ b)
      (hg : y + unitExp k ∈ grid m s z (e+1)) :
      ∃ w ∈ A, toLex y < toLex w ∧ ∃ r ∈ s, w + unitExp r = y + unitExp k := by
    obtain ⟨w, hw, h⟩ := unbump hg hB (by simpa [unitExp, Finsupp.single_apply, hne] using hpos)
    have ht := shift_lt h.symm (lt_of_le_of_ne (hmax k hk) hne)
    exact ⟨w, by_contra fun hn => ht.not_ge (high _ (mem_sdiff.mpr ⟨hw, hn⟩)), ht, b, hB, h⟩
  by_cases mid : ∃ j ∈ s, a < j ∧ j < b
  · have hr := last_rises ha hc hx hy ny hlt hA hB hab hmin hmax mid
    refine exchange ha hl ho hx hy ny hlt hB
      (bump (ha hx) hB (lt_of_le_of_lt (Nat.succ_le_of_lt hr) ((grid_iff.mp hy).2.1 b))) loss b ?_
    intro k hk hne hg
    obtain ⟨w, hw, ht, h⟩ := gain (by omega) k hk hne hg
    exact ⟨w, hw, Or.inl (fun h => (hlt.trans ht).ne (congrArg toLex h.symm)), h⟩
  have pair (k) (hk : k ∈ s) : k = a ∨ k = b := by
    exact or_iff_not_imp_left.mpr fun h => by_contra fun h' =>
      mid ⟨k, hk, lt_of_le_of_ne (hmin k hk) (Ne.symm h), lt_of_le_of_ne (hmax k hk) h'⟩
  have coord {w r : Exp n} (hw : w ∈ grid m s z e) (hr : r ∈ grid m s z e)
      (h : toLex w < toLex r) : w a < r a ∧ r b < w b := by
    obtain ⟨i, hi, j, hj, hij, ha, hb⟩ := diff_pair hw hr h
    rcases pair i hi with rfl | rfl <;> rcases pair j hj with rfl | rfl <;> grind

  -- With two free coordinates, move an endpoint of a block across a gap.
  by_cases hcase : 0 < y b ∨ m a ≤ y a + 1
  · obtain ⟨w, hw, hwmax⟩ := (A.filter fun w => toLex w < toLex y).exists_max_image toLex
      ⟨x, mem_filter.mpr ⟨hx, hlt⟩⟩
    obtain ⟨hw, hwlt⟩ := mem_filter.mp hw
    have hwa := (coord (ha hw) hy hwlt).1
    refine exchange ha hl ho hw hy ny hwlt hA
      (bump (ha hw) hA (lt_of_le_of_lt (Nat.succ_le_of_lt hwa) ((grid_iff.mp hy).2.1 a))) ?_ b ?_
    · intro r hr k hk he
      rcases pair k hk with rfl | rfl
      · exact add_right_cancel he
      have hwr := shift_lt he.symm hab
      have he' : w a + 1 = r a := by
        simpa [unitExp, Finsupp.single_apply, hab.ne'] using DFunLike.congr_fun he.symm a
      rcases lt_trichotomy (toLex r) (toLex y) with h | h | h
      · exact (hwr.not_ge (hwmax r (mem_filter.mpr ⟨hr, h⟩))).elim
      · exact (ny (toLex.injective h ▸ hr)).elim
      · have := (coord hy (ha hr) h).1; omega
    · intro k hk hne hg
      have he := (pair k hk).resolve_right hne
      subst k
      have hbound : y a + 1 < m a := by simpa [unitExp] using (grid_iff.mp hg).2.1 a
      obtain ⟨r, hr, ht, h⟩ := gain (hcase.resolve_right hbound.not_ge) a hA hne hg
      exact ⟨r, hr, Or.inl (fun h => (hwlt.trans ht).ne (congrArg toLex h.symm)), h⟩
  push Not at hcase
  have hab' : x b ≤ y a := by
    by_contra! h
    have he : y + Finsupp.single b (y a) = x + Finsupp.single a (y a) := by
      apply equal_degree
      · simp [(grid_iff.mp (ha hx)).1, (grid_iff.mp hy).1]
      intro k
      by_cases hk : k ∈ s
      · rcases pair k hk with rfl | rfl <;> simp [hab.ne, hab.ne']
        omega
      simp [show a ≠ k by grind, show b ≠ k by grind,
        (grid_iff.mp (ha hx)).2.2 k hk, (grid_iff.mp hy).2.2 k hk]
    have := DFunLike.congr_fun he b
    simp [hab.ne] at this
    omega
  obtain ⟨w, hw, hwmin⟩ := ((grid m s z e \ A).filter fun w => toLex x < toLex w).exists_min_image
    toLex ⟨y, mem_filter.mpr ⟨hy', hlt⟩⟩
  obtain ⟨hw, hxw⟩ := mem_filter.mp hw
  obtain ⟨hw, nw⟩ := mem_sdiff.mp hw
  refine exchange ha hl ho hx hw nw hxw hB
    (bump (ha hx) hB ((lt_of_le_of_lt (Nat.succ_le_succ hab') hcase.2).trans_le (hm hab.le))) loss a ?_
  intro k hk hne hg
  have he := (pair k hk).resolve_left hne
  subst k
  have hxa := (coord (ha hx) hw hxw).1
  obtain ⟨r, hr, hrw⟩ := unbump hg hA (by simp [unitExp, hab.ne']; omega)
  have hrlt := shift_lt hrw hab
  have hra : r a + 1 = w a := by
    simpa [unitExp, Finsupp.single_apply, hab.ne'] using DFunLike.congr_fun hrw a
  have hxr : toLex x ≤ toLex r := le_of_not_gt fun h => by
    have := (coord hr (ha hx) h).1; omega
  refine ⟨r, ?_, Or.inr rfl, a, hA, hrw⟩
  by_contra hn
  have hne' : toLex x ≠ toLex r := fun h => hn (toLex.injective h ▸ hx)
  exact hrlt.not_ge (hwmin _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hr, hn⟩, lt_of_le_of_ne hxr hne'⟩))

-- Delete one unit at a coordinate where y exceeds x. If removing it at
-- the first difference would go too far, a later excess is available.
private lemma parent_of_lt (hy : y ∈ grid m s z (e+1)) (hx : x.degree = e)
    (hd : ∀ i ∉ s, x i = z i) (hlt : toLex x < toLex y) :
    ∃ u ∈ grid m s z e, toLex x ≤ toLex u ∧ ∃ i ∈ s, u + unitExp i = y := by
  obtain ⟨a, h, ha⟩ := Finsupp.Lex.lt_iff.mp hlt
  change ∀ k < a, x k = y k at h
  change x a < y a at ha
  have mem (i) (hi : x i < y i) : i ∈ s := by
    by_contra hn
    exact hi.ne ((hd i hn).trans ((grid_iff.mp hy).2.2 i hn).symm)
  have ex : ∃ i, x i < y i ∧ toLex (x + unitExp i) ≤ toLex y := by
    by_cases h' : ∃ j, a < j ∧ x j < y j
    · obtain ⟨j, hj, hj'⟩ := h'
      refine ⟨j, hj', le_of_lt ⟨a, fun k hk => ?_, ?_⟩⟩
      · change (x + unitExp j) k = y k
        simp [unitExp, (hk.trans hj).ne', h k hk]
      · change (x + unitExp j) a < y a
        simpa [unitExp, Finsupp.single_apply, hj.ne'] using ha
    refine ⟨a, ha, ?_⟩
    by_cases hbig : x a + 1 < y a
    · refine le_of_lt ⟨a, fun k hk => ?_, ?_⟩
      · change (x + unitExp a) k = y k
        simp [unitExp, hk.ne', h k hk]
      · exact (by simpa [unitExp] using hbig : (x + unitExp a) a < y a)
    have he : y = x + unitExp a := by
      apply equal_degree (by simp [unitExp, hx, (grid_iff.mp hy).1])
      intro k
      rcases lt_trichotomy k a with hk | rfl | hk
      · simp [unitExp, hk.ne', h k hk]
      · simpa [unitExp] using le_of_not_gt hbig
      exact (le_of_not_gt fun ht => h' ⟨_, hk, ht⟩).trans (Nat.le_add_right _ _)
    exact le_of_eq (congrArg toLex he.symm)
  obtain ⟨i, hi, he⟩ := ex
  obtain ⟨u, hu, rfl⟩ := unbump hy (mem i hi) (by omega)
  exact ⟨u, hu, le_of_add_le_add_right
    (show toLex x + toLex (unitExp i) ≤ toLex u + toLex (unitExp i) from he), i, mem i hi, rfl⟩

private lemma cl_box (hm : Monotone m) (s : Finset (Fin n)) : CL m s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro z e A B P Q ha hb hl hp hq
    obtain ⟨U, hu, huc, V, hv, hvc, l, opt⟩ := optimum ha hb hl
    have comp := compressed (fun i hi => ih _ (erase_ssubset hi)) hu hv l opt
    have top := opt_top hm hu l opt comp
    have hsub := top_sub hp.top top hp.1 hu (hp.2.1.trans huc.symm).le
    intro x hx i hi he
    have gx := grid_iff.mp (hp.1 hx)
    refine above hq.top hq.1 (hvc.trans hq.2.1.ge) he fun y hy h => ?_
    have hlt : toLex x < toLex (x + unitExp i) := by
      refine ⟨i, fun j hj => ?_, ?_⟩
      · change x j = (x + unitExp i) j
        simp [unitExp, hj.ne']
      · change x i < (x + unitExp i) i; simp [unitExp]
    obtain ⟨w, hw, hle, j, hj, rfl⟩ := parent_of_lt hy gx.1 gx.2.2 (hlt.trans_le h)
    refine l ?_ hj hy
    rcases hle.eq_or_lt with eq | ht
    · exact hsub (toLex.injective eq ▸ hx)
    exact top (hsub hx) hw ht

variable {c : ℕ}

private def box (hc : c ≤ n) (d : Fin c → ℕ) (e : ℕ) : Fam n :=
  (layer n e).filter fun x => ∀ i, x (Fin.castLE hc i) < d i

private lemma in_box {hc : c ≤ n} {d : Fin c → ℕ} :
    x ∈ box hc d e ↔ x.degree = e ∧ ∀ i, x (Fin.castLE hc i) < d i := by
  simp [box, layer]

-- Truncate the unrestricted variables above both degrees under consideration.
private lemma truncate_box (hc : c ≤ n) (d : Fin c → ℕ) (hd : Monotone d) (e : ℕ) :
    ∃ m : Fin n → ℕ, Monotone m ∧ ∀ t ≤ e+1, box hc d t = grid m univ 0 t := by
  let M := e + 2 + univ.sup d
  let m := fun i : Fin n => if h : i.val < c then d ⟨i.val, h⟩ else M
  refine ⟨m, ?_, ?_⟩
  · intro i j hij
    unfold m
    split_ifs with hi hj hj
    · exact hd (show (⟨i.val, hi⟩ : Fin c) ≤ ⟨j.val, hj⟩ from hij)
    · exact (Finset.le_sup (f := d) (mem_univ _)).trans (Nat.le_add_left _ _)
    · exact (hi (lt_of_le_of_lt hij hj)).elim
    · exact le_rfl
  intro t ht
  ext u
  simp [grid_iff, in_box]
  intro he
  constructor
  · intro h i
    unfold m
    split_ifs with hi
    · exact h ⟨i.val, hi⟩
    · have := Finsupp.le_degree i u
      unfold M
      omega
  intro h i
  simpa [m, i.isLt] using h (Fin.castLE hc i)

private def mons (k : Type*) [Field k] (S : Set (Exp n)) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span ((fun x => monomial x (1 : k)) '' S)

private lemma mons_mem {S : Set (Exp n)} : monomial x (1 : k) ∈ mons k S ↔ ∃ u ∈ S, u ≤ x := by
  simp [mons, mem_ideal_span_monomial_image, support_monomial]

private lemma mons_pivot {S : Set (Exp n)} (hx : x ∈ pivots (mons k S) e) :
    ∃ u ∈ S, u ≤ x := by
  obtain ⟨p, hn, rfl⟩ := (mem_filter.mp hx).2
  exact mem_ideal_span_monomial_image.mp p.property.1 _
    (MonomialOrder.degree_mem_support (fun h => hn (Subtype.ext h)))

private def powers (hc : c ≤ n) (d : Fin c → ℕ) : Set (Exp n) :=
  Set.range fun i => Finsupp.single (Fin.castLE hc i) (d i)

private lemma pure_eq (hc : c ≤ n) (d : Fin c → ℕ) :
    purePowersIdeal (k := k) hc d = mons k (powers hc d) := by
  simp only [purePowersIdeal, mons, powers, ← Set.range_comp', X_pow_eq_monomial]

private lemma count_box {hc : c ≤ n} {d : Fin c → ℕ} {I : Ideal (MvPolynomial (Fin n) k)}
    (h : purePowersIdeal hc d ≤ I) (e : ℕ) :
    hilbertFunction I e = #(layer n e \ box hc d e) + #(pivots I e ∩ box hc d e) := by
  have he : pivots I e \ box hc d e = layer n e \ box hc d e := by
    ext u
    simp only [mem_sdiff]
    constructor
    · exact fun ⟨hu, hn⟩ => ⟨(mem_filter.mp hu).1, hn⟩
    rintro ⟨hu, hn⟩
    have hd : u.degree = e := by simpa [layer] using hu
    have hbad : ¬∀ i, u (Fin.castLE hc i) < d i := fun hf => hn (in_box.mpr ⟨hd, hf⟩)
    push Not at hbad
    obtain ⟨i, hi⟩ := hbad
    refine ⟨mono_pivot hd (h ?_), hn⟩
    rw [pure_eq, mons_mem]
    exact ⟨_, ⟨i, rfl⟩, Finsupp.single_le_iff.mpr hi⟩
  rw [hilbert_pivots, ← he, card_sdiff_add_card_inter]

private lemma upper_of_bump {S : Set (Exp n)} (h : ∀ x ∈ S, ∀ i, x + unitExp i ∈ S) :
    IsUpperSet S := by
  suffices hs : ∀ (v x : Exp n), x ∈ S → x + v ∈ S by
    intro x y hxy hx
    obtain ⟨v, rfl⟩ := le_iff_exists_add.mp hxy
    exact hs v x hx
  intro v x hx
  induction v using Finsupp.induction_linear generalizing x with
  | zero => simpa
  | add a b ha hb => rw [← add_assoc]; exact hb _ (ha _ hx)
  | single i r =>
    induction r with
    | zero => simpa
    | succ r ih =>
      rw [Finsupp.single_add, ← add_assoc]
      exact h _ ih _

public section

-- The cut is defined on every monomial, including those excluded by the
-- powers. Deleting one unit in the box proves that this extension is an ideal.
theorem eisenbud_green_harris.variants.clements_lindstrom {c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ)
    (hd : Monotone d) (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k)) (hIp : purePowersIdeal hc d ≤ I) :
    ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e := by
  -- Intersecting with each homogeneous submodule already suffices for the argument.
  have _homogeneous := hI
  let A := fun e => pivots I e ∩ box hc d e
  have sub (e) : A e ⊆ box hc d e := inter_subset_right
  choose T ht using fun e => best_exists (sub e)
  have top (e) : Top (box hc d e) (T e) := by
    obtain ⟨m, _, eq⟩ := truncate_box hc d hd e
    have b := ht e
    rw [eq e (by omega)] at b ⊢
    exact b.top
  have links (e) : Links univ (box hc d (e+1)) (T e) (T (e+1)) := by
    obtain ⟨m, hm, eq⟩ := truncate_box hc d hd e
    have h : Links univ (box hc d (e+1)) (A e) (A (e+1)) :=
      fun _ hx _ _ hg => mem_inter.mpr ⟨pivot_step (mem_inter.mp hx).1 _, hg⟩
    have hc' := cl_box hm univ 0 e (A e) (A (e+1)) (T e) (T (e+1))
    rw [← eq e (by omega), ← eq _ le_rfl] at hc'
    exact hc' (sub _) (sub _) h (ht _) (ht _)
  let S : Set (Exp n) := {x | ∀ y ∈ box hc d x.degree, y ∉ T x.degree → toLex y < toLex x}
  have inside {e} {x : Exp n} (hx : x ∈ box hc d e) : x ∈ S ↔ x ∈ T e := by
    simp only [S, Set.mem_ofPred_eq, (in_box.mp hx).1]
    refine ⟨fun h => by_contra fun hn => (lt_irrefl _ (h x hx hn)), ?_⟩
    intro hx' y hy hn
    apply lt_of_not_ge
    intro h
    rcases h.eq_or_lt with he | hl
    · exact hn (toLex.injective he ▸ hx')
    exact hn (top _ hx' hy hl)
  have up : IsUpperSet S := by
    apply upper_of_bump
    intro x hx i
    change ∀ y ∈ box hc d (x + unitExp i).degree, y ∉ T (x + unitExp i).degree →
      toLex y < toLex (x + unitExp i)
    rw [map_add, Finsupp.degree_single]
    intro y hy hn
    by_contra! h
    have hxy : toLex x < toLex y := lt_of_lt_of_le
      (show toLex x < toLex (x + unitExp i) from
        ⟨i, fun j hj => by change x j = (x + unitExp i) j; simp [unitExp, hj.ne'],
         by change x i < (x + unitExp i) i; simp [unitExp]⟩) h
    obtain ⟨m, _, eq⟩ := truncate_box hc d hd x.degree
    have gy := hy
    rw [eq _ le_rfl] at gy
    obtain ⟨u, hu, hle, j, hj, rfl⟩ := parent_of_lt gy (x := x) rfl (by simp) hxy
    rw [← eq _ (Nat.le_succ _)] at hu
    exact hn (links _ (by_contra fun hn => hle.not_gt (hx u hu hn)) hj hy)
  have memL (x : Exp n) : monomial x (1 : k) ∈ mons k S ↔ x ∈ S :=
    mons_mem.trans ⟨fun ⟨_, hu, h⟩ => up h hu, fun hx => ⟨x, hx, le_rfl⟩⟩
  refine ⟨mons k S, ⟨⟨S, rfl⟩, ?_⟩, ?_⟩
  · intro u v he hlt hv
    apply (memL _).mpr
    intro y hy hn
    rw [he] at hy hn
    exact ((memL _ |>.mp hv) y hy hn).trans hlt
  intro e
  have hJ : purePowersIdeal hc d ≤ mons k S + purePowersIdeal hc d := le_sup_right
  rw [count_box hIp, count_box hJ]
  change _ + (A e).card = _
  rw [← (ht e).2.1]
  have hsum : mons k S + purePowersIdeal hc d = mons k (S ∪ powers hc d) := by
    rw [pure_eq, Ideal.add_eq_sup]
    simp only [mons, Set.image_union, Ideal.span_union]
  apply congrArg (Nat.add _)
  apply congrArg Finset.card
  ext x
  constructor
  · intro hx
    have hx' := (ht e).1 hx
    exact mem_inter.mpr ⟨mono_pivot (in_box.mp hx').1
      ((show mons k S ≤ mons k S + purePowersIdeal hc d from le_sup_left)
        ((memL x).mpr ((inside hx').mpr hx))), hx'⟩
  intro hx
  obtain ⟨hp, hg⟩ := mem_inter.mp hx
  rw [hsum] at hp
  obtain ⟨u, hu, hle⟩ := mons_pivot hp
  rcases hu with hu | ⟨i, rfl⟩
  · exact (inside hg).mp (up hle hu)
  exact ((in_box.mp hg).2 i).not_ge (Finsupp.single_le_iff.mp hle) |>.elim

theorem eisenbud_green_harris.variants.macaulay (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k)) :
    ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction L e := by
  have h : purePowersIdeal (k := k) (Nat.zero_le n) Fin.elim0 = ⊥ := by
    simp [purePowersIdeal]
  simpa [h] using eisenbud_green_harris.variants.clements_lindstrom
    (Nat.zero_le n) Fin.elim0 (by intro i; exact Fin.elim0 i) I hI (h.le.trans bot_le)

end
end
end EisenbudGreenHarris
