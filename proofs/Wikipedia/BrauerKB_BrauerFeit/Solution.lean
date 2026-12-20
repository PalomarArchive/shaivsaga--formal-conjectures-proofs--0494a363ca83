module

public import Mathlib

@[expose] public section

namespace BrauerKBConjecture

/-- Subring of algebraic integers inside $\mathbb{C}$. -/
def AlgIntRing : Subring ℂ := (integralClosure ℤ ℂ).toSubring

/-- Membership $z \in R_{\mathfrak{P}}$ in the localization of `AlgIntRing` at an ideal
$\mathfrak{P}$. -/
def InLocalRing (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Membership $z \in \mathfrak{P} R_{\mathfrak{P}}$ in the maximal ideal of the localized ring. -/
def InLocalMaxIdeal (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, a ∈ P ∧ b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Predicate that $\chi : G \to \mathbb{C}$ is the character of a finite-dimensional irreducible
complex representation of $G$. -/
def IsIrrCharacter (G : Type*) [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
    Representation.IsIrreducible ρ ∧ χ = ρ.character

open scoped Classical in
/-- Group-algebra coefficient at $g \in G$ of the central idempotent
$e_B = \sum_{\chi \in B} e_\chi$. -/
noncomputable def blockIdempotentCoeff {G : Type*} [Group G] [Fintype G]
    (B : Finset (G → ℂ)) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ χ ∈ B, χ 1 * χ g⁻¹

open scoped Classical in
/-- Central character value $\omega_\chi(\hat{x}) = |\operatorname{cl}_G(x)| \chi(x) / \chi(1)$. -/
noncomputable def centralCharVal {G : Type*} [Group G] [Fintype G]
    (χ : G → ℂ) (x : G) : ℂ :=
  ((Finset.univ.filter (fun g : G => IsConj x g)).card : ℂ) * χ x / χ 1

/-- Osima's characterization (Isaacs 1976, Theorem 15.27) of a $p$-block
$B \subseteq \operatorname{Irr}(G)$ relative to a maximal ideal $\mathfrak{P}$ of `AlgIntRing`
containing $p$. -/
def IsPBlock {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) : Prop :=
  p.Prime ∧ P.IsMaximal ∧ (p : AlgIntRing) ∈ P ∧ B.Nonempty ∧
    (∀ χ ∈ B, IsIrrCharacter G χ) ∧
    (∀ g : G, InLocalRing P (blockIdempotentCoeff B g)) ∧
    ∀ B' ⊂ B, B'.Nonempty → ∃ g : G, ¬ InLocalRing P (blockIdempotentCoeff B' g)

/-- Brauer's defect-class characterization (Isaacs 1976, Definition 15.35) of a defect subgroup
$D \le G$ of a $p$-block $B$: $D$ is a Sylow $p$-subgroup of $C_G(x)$ for an element $x \in G$ whose
conjugacy class is a defect class for $B$. -/
def IsDefectGroup {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ ∃ x : G,
    ¬ InLocalMaxIdeal P (blockIdempotentCoeff B x) ∧
    (∃ χ ∈ B, ¬ InLocalMaxIdeal P (centralCharVal χ x)) ∧
    D ≤ Subgroup.centralizer {x} ∧
    ∀ Q : Subgroup G, IsPGroup p Q → D ≤ Q → Q ≤ Subgroup.centralizer {x} → Q = D

/- Proof outline

For a class function f with algebraic integer values, Schur's lemma gives a scalar
eigen f ψ on each irreducible ψ. Block minimality makes the property of being a
unit at P uniform across B. Applied to the defect class, this shows that
|D| ψ(1) / |G| belongs to the local ring for each ψ in B.

We construct an indicator M from the action on colorings of G with sum 1 over
the field of p elements. For any irreducible χ, the expansion of Mχ in irreducible
characters has coefficients q(ψ) with p-power denominators. The permutation
character on Sylow cosets supplies a χ for which |D| q(ψ) is a nonzero integer
for every ψ in B. Orthogonality and M² = M give ∑ q(ψ)² = q(χ). Omitting χ from
the sum leaves q(χ) - q(χ)² ≤ 1/4, which gives the bound for every defect. -/

open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Fintype G] {p : ℕ} {P : Ideal AlgIntRing}
  {B : Finset (G → ℂ)} {D : Subgroup G} {χ ψ : G → ℂ}

-- Allow the representation space to vary when passing to invariant subspaces.
private def atom (χ : G → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
    (ρ : Representation ℂ G V), Representation.IsIrreducible ρ ∧ χ = ρ.character

private lemma to_atom (h : IsIrrCharacter G χ) : atom χ := by
  obtain ⟨d, ρ, hρ, rfl⟩ := h
  exact ⟨_, _, _, inferInstance, ρ, hρ, rfl⟩

private lemma char_int (hχ : atom χ) (x : G) : χ x ∈ AlgIntRing := by
  obtain ⟨V, _, _, _, ρ, _, rfl⟩ := hχ
  change IsIntegral ℤ (LinearMap.trace ℂ _ (ρ x))
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IsIntegral.multiset_sum
  intro z hz
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ x) z |>.mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hz)).exists_hasEigenvector
  have he := hv.pow_apply (Fintype.card G)
  rw [← map_pow, pow_card_eq_one, map_one, Module.End.one_apply] at he
  apply IsIntegral.of_pow (Fintype.card_pos (α := G))
  rw [smul_left_injective ℂ hv.2 (he.symm.trans (one_smul ℂ v).symm)]
  exact isIntegral_one

private lemma class_card (x : G) :
    (Finset.univ.filter (fun g : G => IsConj x g)).card *
      Nat.card (Subgroup.centralizer {x}) = Fintype.card G := by
  classical
  rw [← Fintype.card_subtype, Subgroup.nat_card_centralizer_nat_card_stabilizer,
    Nat.card_eq_fintype_card]
  convert! MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  · ext y
    simp only [ConjAct.mem_orbit_conjAct, isConj_comm]

private lemma defect_index [Fact p.Prime] {H : Subgroup G} (hp : IsPGroup p D)
    (hle : D ≤ H) (hm : ∀ Q : Subgroup G, IsPGroup p Q → D ≤ Q → Q ≤ H → Q = D) :
    ∃ m : ℕ, ¬ p ∣ m ∧ Nat.card H = Nat.card D * m := by
  let S : Sylow p H := {
    toSubgroup := D.subgroupOf H
    isPGroup' := hp.comap_subtype
    is_maximal' := by
      intro Q hQ hle'
      apply Subgroup.map_subtype_inj.mp
      rw [Subgroup.map_subgroupOf_eq_of_le hle]
      apply hm _ (hQ.map H.subtype) _ (Subgroup.map_subtype_le Q)
      rw [← Subgroup.map_subgroupOf_eq_of_le hle]
      exact Subgroup.map_mono hle' }
  refine ⟨S.index, S.not_dvd_index, ?_⟩
  have hc : Nat.card S = Nat.card D := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  rw [← hc]
  exact S.toSubgroup.card_mul_index.symm

private lemma degree_ne (hχ : IsIrrCharacter G χ) : χ 1 ≠ 0 := by
  obtain ⟨d, ρ, hρ, rfl⟩ := hχ
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) _
  have : Nontrivial (Fin d → ℂ) := ρ.asModuleEquiv.injective.nontrivial
  rw [Representation.char_one]
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := Fin d → ℂ)).ne'

private def eigen (f χ : G → ℂ) := (∑ x : G, f x * χ x) / χ 1

private lemma eigen_action (hχ : IsIrrCharacter G χ) (f : G → ℂ)
    (hf : ∀ g x, f (g * x * g⁻¹) = f x) (y : G) :
    eigen f χ * χ y = ∑ x : G, f x * χ (x * y) := by
  have h1 := degree_ne hχ
  obtain ⟨d, ρ, hρ, rfl⟩ := hχ
  let T := ∑ x : G, f x • ρ x
  let U : Representation.IntertwiningMap ρ ρ := ⟨T, by
    intro g
    change T * ρ g = ρ g * T
    unfold T
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (MulAut.conj g).symm.toEquiv _ _ fun x => ?_
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_symm_apply,
      smul_mul_assoc, mul_smul_comm, ← map_mul]
    rw [show f (g⁻¹ * x * g) = f x by simpa using hf g⁻¹ x]
    simp [mul_assoc]⟩
  obtain ⟨z, hz⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 U
  have he : z • (1 : Module.End ℂ (Fin d → ℂ)) = T := by
    rw [Representation.IntertwiningMap.algebraMap_apply] at hz
    exact congrArg Representation.IntertwiningMap.toLinearMap hz
  have ht (g : G) : z * ρ.character g = ∑ x : G, f x * ρ.character (x * g) := by
    have hh := congrArg (fun A => LinearMap.trace ℂ _ (A * ρ g)) he
    simpa [T, Finset.sum_mul, smul_mul_assoc, Representation.character] using hh
  unfold eigen
  rw [show (∑ x, f x * ρ.character x) = z * ρ.character 1 by simpa using (ht 1).symm,
      mul_div_cancel_right₀ _ h1]
  exact ht y

-- The scalar preserves the finitely generated module spanned by the character values.
private lemma eigen_int (hχ : IsIrrCharacter G χ) (f : G → ℂ)
    (hf : ∀ g x, f (g * x * g⁻¹) = f x) (hi : ∀ x, f x ∈ AlgIntRing) :
    eigen f χ ∈ AlgIntRing := by
  let N := Submodule.span AlgIntRing (Set.range χ)
  have hn : N ≠ ⊥ := by
    intro h
    have ht : χ 1 ∈ N := Submodule.subset_span ⟨1, rfl⟩
    exact degree_ne hχ (by simpa [h] using ht)
  have hI : IsIntegral AlgIntRing (eigen f χ) := by
    apply isIntegral_of_smul_mem_submodule N hn (Submodule.fg_span (Set.finite_range χ))
    intro a ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨y, rfl⟩ := hb
      rw [smul_eq_mul, eigen_action hχ f hf]
      exact N.sum_mem fun x _ => N.smul_mem (⟨f x, hi x⟩ : AlgIntRing)
        (Submodule.subset_span (Set.mem_range_self (x * y)))
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact N.add_mem ha hb
    | smul c a _ ha => rw [smul_comm]; exact N.smul_mem c ha
  change IsIntegral ℤ _
  have : Algebra.IsIntegral ℤ AlgIntRing :=
    ⟨fun a => IsIntegral.tower_bot (B := ℂ) (fun _ _ h => Subtype.ext h) a.property⟩
  exact isIntegral_trans _ hI

private def loc (P : Ideal AlgIntRing) [hp : P.IsPrime] : Subring ℂ where
  carrier := {z | InLocalRing P z}
  zero_mem' := ⟨0, 1, hp.one_notMem, by simp⟩
  one_mem' := ⟨1, 1, hp.one_notMem, by simp⟩
  neg_mem' := by
    rintro z ⟨a, b, hb, e⟩
    exact ⟨-a, b, hb, by simp [e]⟩
  add_mem' := by
    rintro z w ⟨a, b, hb, e⟩ ⟨c, d, hd, u⟩
    exact ⟨a * d + c * b, b * d, hp.mul_notMem hb hd, by push_cast; rw [← e, ← u]; ring⟩
  mul_mem' := by
    rintro z w ⟨a, b, hb, e⟩ ⟨c, d, hd, u⟩
    exact ⟨a * c, b * d, hp.mul_notMem hb hd, by push_cast; rw [← e, ← u]; ring⟩

private lemma in_loc [hp : P.IsPrime] {x : ℂ} (h : x ∈ AlgIntRing) : x ∈ loc P :=
  ⟨⟨x, h⟩, 1, hp.one_notMem, by simp⟩

private lemma inv_loc [P.IsPrime] {x : AlgIntRing} (h : x ∉ P) : (x : ℂ)⁻¹ ∈ loc P := by
  have hn : (x : ℂ) ≠ 0 := fun e => h ((show x = 0 from Subtype.ext e).symm ▸ P.zero_mem)
  exact ⟨1, x, h, by simp [hn]⟩

private lemma max_iff [hp : P.IsPrime] (x : AlgIntRing) :
    InLocalMaxIdeal P (x : ℂ) ↔ x ∈ P := by
  constructor
  · rintro ⟨a, b, ha, hb, e⟩
    rw [← show x * b = a from Subtype.ext e] at ha
    exact (hp.mem_or_mem ha).resolve_right hb
  · intro h
    exact ⟨x, 1, h, hp.one_notMem, by simp⟩

-- The weighted sum of the primitive idempotents has coefficients in the local ring.
-- Evaluating at all g lets us replace g⁻¹ by g.
private def admissible (P : Ideal AlgIntRing) [P.IsPrime] (B : Finset (G → ℂ))
    (u : (G → ℂ) → ℂ) : Prop :=
  ∀ g : G, (Fintype.card G : ℂ)⁻¹ * (∑ χ ∈ B, u χ * χ 1 * χ g) ∈ loc P

private lemma adm_sub [P.IsPrime] {u v : (G → ℂ) → ℂ} {a : ℂ}
    (hu : admissible P B u) (hv : admissible P B v) (ha : a ∈ loc P) :
    admissible P B (fun χ => u χ - a * v χ) := by
  intro g
  convert (loc P).sub_mem (hu g) ((loc P).mul_mem ha (hv g)) using 1
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private lemma adm_eigen [P.IsPrime] (hB : IsPBlock p P B)
    (f : G → ℂ) (hf : ∀ g x, f (g * x * g⁻¹) = f x) (hi : ∀ x, f x ∈ AlgIntRing)
    {u : (G → ℂ) → ℂ} (hu : admissible P B u) :
    admissible P B (fun χ => eigen f χ * u χ) := by
  intro g
  have h (χ : G → ℂ) (hχ : χ ∈ B) :
      eigen f χ * u χ * χ 1 * χ g = ∑ x : G, f x * (u χ * χ 1 * χ (x * g)) := by
    rw [show eigen f χ * u χ * χ 1 * χ g = u χ * χ 1 * (eigen f χ * χ g) by ring,
      eigen_action (hB.2.2.2.2.1 χ hχ) f hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_comm, Finset.mul_sum]
  apply (loc P).sum_mem
  intro x _
  rw [← Finset.mul_sum, mul_left_comm]
  exact (loc P).mul_mem (in_loc (hi x)) (hu (x * g))

private lemma adm_prod [P.IsPrime] {ι : Type} {s : Finset ι}
    {w : ι → (G → ℂ) → ℂ}
    (hw : ∀ i ∈ s, ∀ u, admissible P B u → admissible P B (fun χ => w i χ * u χ))
    (u) (hu : admissible P B u) :
    admissible P B (fun χ => (∏ i ∈ s, w i χ) * u χ) := by
  induction s using Finset.induction_on with
  | empty => simpa using hu
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, mul_assoc]
    exact hw i (by simp) _ (ih (fun j hj => hw j (by simp [hj])))

-- Let S consist of the φ in B whose scalar lies in P. The product t vanishes
-- on S and is a unit on its complement. Multiplying 1 - t(φ)/t(η) over η in
-- B outside S selects exactly S, so Osima's criterion forces S to be empty or all of B.
private lemma uniform (hB : IsPBlock p P B) (f : G → ℂ)
    (hf : ∀ g x, f (g * x * g⁻¹) = f x) (hi : ∀ x, f x ∈ AlgIntRing)
    (hχ : χ ∈ B) (hx : ¬ InLocalMaxIdeal P (eigen f χ)) (hψ : ψ ∈ B) :
    ¬ InLocalMaxIdeal P (eigen f ψ) := by
  have hp := hB.2.1.isPrime
  let v (φ : G → ℂ) : AlgIntRing :=
    if h : φ ∈ B then ⟨eigen f φ, eigen_int (hB.2.2.2.2.1 φ h) f hf hi⟩ else 0
  have hv (φ) (h : φ ∈ B) : (v φ : ℂ) = eigen f φ := by simp [v, h]
  let S := B.filter fun φ => v φ ∈ P
  let t (φ) := ∏ η ∈ S, (v φ - v η)
  have ne (φ) (h : φ ∈ B \ S) : t φ ∉ P := by
    intro h'
    obtain ⟨η, hη, he⟩ := Ideal.IsPrime.prod_mem_iff.mp h'
    have hh := (Finset.mem_sdiff.mp h)
    exact hh.2 (Finset.mem_filter.mpr ⟨hh.1, by
      simpa using P.add_mem he (Finset.mem_filter.mp hη).2⟩)
  have ht (u) (hu : admissible P B u) :
      admissible P B (fun φ => (t φ : ℂ) * u φ) := by
    have hvp (φ) : (t φ : ℂ) = ∏ η ∈ S, ((v φ : ℂ) - (v η : ℂ)) :=
      map_prod AlgIntRing.subtype (fun η => v φ - v η) S
    simp only [hvp]
    refine adm_prod (s := S) (w := fun η φ => (v φ : ℂ) - (v η : ℂ)) ?_ u hu
    intro η _ u hu
    have he := adm_sub (adm_eigen hB f hf hi hu) hu (in_loc (v η).property)
    intro g
    convert he g using 1
    congr 1
    refine Finset.sum_congr rfl fun φ hφ => ?_
    simp only [hv φ hφ, sub_mul]
  let w (η φ : G → ℂ) := 1 - (t η : ℂ)⁻¹ * (t φ : ℂ)
  have h1 : admissible P B (fun _ => 1) := by
    intro g
    simpa only [one_mul, inv_inv, blockIdempotentCoeff] using! hB.2.2.2.2.2.1 g⁻¹
  have hsel : admissible P B (fun φ => (∏ η ∈ B \ S, w η φ) * 1) := by
    refine adm_prod (s := B \ S) (w := w) ?_ _ h1
    intro η hη u hu
    simp only [w, sub_mul, one_mul, mul_assoc]
    exact adm_sub hu (ht u hu) (inv_loc (ne η hη))
  intro h
  rw [← hv _ hψ, max_iff] at h
  rw [← hv _ hχ, max_iff] at hx
  obtain ⟨g, hg⟩ := hB.2.2.2.2.2.2 S (Finset.filter_ssubset.mpr ⟨χ, hχ, hx⟩)
    ⟨ψ, Finset.mem_filter.mpr ⟨hψ, h⟩⟩
  apply hg
  change blockIdempotentCoeff S g ∈ loc P
  unfold blockIdempotentCoeff
  convert hsel g⁻¹ using 1
  congr 1
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  by_cases hφ' : v φ ∈ P
  · have hs : φ ∈ S := Finset.mem_filter.mpr ⟨hφ, hφ'⟩
    have ht0 : t φ = 0 := Finset.prod_eq_zero hs (sub_self _)
    simp [w, ht0, hφ']
  · have hs : φ ∈ B \ S := Finset.mem_sdiff.mpr ⟨hφ, by simp [S, hφ']⟩
    have hne : (t φ : ℂ) ≠ 0 := fun e =>
      ne φ hs ((show t φ = 0 from Subtype.ext e).symm ▸ P.zero_mem)
    have hw : w φ φ = 0 := by simp [w, hne]
    have hw' : ∏ η ∈ B \ S, w η φ = 0 := Finset.prod_eq_zero hs hw
    simp [hφ', show ∏ η ∈ B \ B.filter (fun z => v z ∈ P), w η φ = 0 from hw']

-- For the class of x write |C_G(x)| = |D| m. Both m and the class scalar a
-- are units at P, and |D| ψ(1) / |G| = ψ(x) / (a m).
private lemma defect_local (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D)
    [P.IsPrime] (hψ : ψ ∈ B) :
    (Nat.card D : ℂ) * ψ 1 / Fintype.card G ∈ loc P := by
  obtain ⟨hp, x, _, ⟨χ, hχ, hx⟩, hle, hm⟩ := hD
  have : Fact p.Prime := ⟨hB.1⟩
  obtain ⟨m, hm', hc⟩ := defect_index hp hle hm
  have hmn : (m : AlgIntRing) ∉ P := Ideal.IsPrime.notMem_of_isCoprime_of_mem
    (hB.1.coprime_iff_not_dvd.mpr hm').cast hB.2.2.1
  let f (g : G) : ℂ := if IsConj x g then 1 else 0
  have hf (g y : G) : f (g * y * g⁻¹) = f y := by
    have he : IsConj y (g * y * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
    simp only [f, show IsConj x (g * y * g⁻¹) ↔ IsConj x y from
      ⟨fun h => h.trans he.symm, fun h => h.trans he⟩]
  have hi (y : G) : f y ∈ AlgIntRing := by unfold f; split <;> simp
  have he (φ) (hφ : φ ∈ B) : eigen f φ = centralCharVal φ x := by
    unfold eigen centralCharVal f
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    intro y hy
    obtain ⟨g, rfl⟩ := isConj_iff.mp (Finset.mem_filter.mp hy).2
    obtain ⟨d, ρ, _, rfl⟩ := hB.2.2.2.2.1 φ hφ
    exact ρ.char_conj _ _
  have hψ' := hB.2.2.2.2.1 ψ hψ
  let a : AlgIntRing := ⟨eigen f ψ, eigen_int hψ' f hf hi⟩
  have ha : a ∉ P := (max_iff a).not.mp (uniform hB f hf hi hχ (by rwa [he χ hχ]) hψ)
  have ha0 : (a : ℂ) ≠ 0 := fun e => ha ((show a = 0 from Subtype.ext e).symm ▸ P.zero_mem)
  have he' : (a : ℂ) = centralCharVal ψ x := he ψ hψ
  have hn := class_card x
  rw [hc] at hn
  have hg : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 from fun e => hm' (e ▸ dvd_zero p))
  have h1 := degree_ne hψ'
  have ha' := (eq_div_iff h1).mp he'
  have hh : (Nat.card D : ℂ) * ψ 1 / Fintype.card G = ψ x * (a : ℂ)⁻¹ * (m : ℂ)⁻¹ := by
    field_simp
    rw [← hn, Nat.cast_mul, Nat.cast_mul]
    linear_combination (Nat.card D : ℂ) * m * ha'
  rw [hh, ← Subring.coe_natCast AlgIntRing m]
  exact (loc P).mul_mem
    ((loc P).mul_mem (in_loc (char_int (to_atom hψ') x)) (inv_loc ha)) (inv_loc hmn)

-- An element of ℤ[1/p] that belongs to the local ring at P is an integer.
private lemma local_integer [hp : P.IsPrime] (hB : IsPBlock p P B)
    {q : ℂ} (hq : q ∈ loc P) {n : ℕ} {z : ℤ} (he : (p : ℂ) ^ n * q = z) :
    ∃ k : ℤ, q = k := by
  induction n generalizing z with
  | zero => exact ⟨z, by simpa using he⟩
  | succ n ih =>
    have hq' : (p : ℂ) ^ n * q ∈ loc P := (loc P).mul_mem ((loc P).pow_mem
      (natCast_mem (loc P) _) _) hq
    rw [pow_succ', mul_assoc] at he
    obtain ⟨a, b, hb, ha⟩ := hq'
    have hz : (z : AlgIntRing) ∈ P := by
      have hu : (z : AlgIntRing) * b = p * a := by
        apply Subtype.ext
        push_cast
        rw [← he, ← ha, mul_assoc]
      exact (hp.mem_or_mem (hu.symm ▸ P.mul_mem_right a hB.2.2.1 :
        (z : AlgIntRing) * b ∈ P)).resolve_right hb
    have hd : (p : ℤ) ∣ z := by
      by_contra hn
      have hh := (Nat.prime_iff_prime_int.mp hB.1).coprime_iff_not_dvd.mpr hn
      exact Ideal.IsPrime.notMem_of_isCoprime_of_mem
        (by simpa using hh.map (Int.castRingHom AlgIntRing) : IsCoprime (p : AlgIntRing) z)
        hB.2.2.1 hz
    obtain ⟨k, rfl⟩ := hd
    apply ih (z := k)
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hB.1.ne_zero : (p : ℂ) ≠ 0)
    simpa using he

-- Virtual characters. Maschke's theorem supplies the complements in the induction.
private abbrev virt (G : Type) [Group G] := Submodule.span ℤ {χ : G → ℂ | atom χ}

private lemma decompose {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ G V) : ρ.character ∈ virt G := by
  by_cases hs : Subsingleton V
  · have hz : ρ.character = 0 := by
      ext g
      rw [Representation.character, Subsingleton.elim (ρ g) 0, map_zero]; rfl
    rw [hz]
    exact (virt G).zero_mem
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hs
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)⟩
  by_cases hh : ∀ s : Subrepresentation ρ, s = ⊥ ∨ s = ⊤
  · exact Submodule.subset_span (show atom _ from ⟨_, _, _, inferInstance, ρ, ⟨hh⟩, rfl⟩)
  push Not at hh
  obtain ⟨s, hs, ht⟩ := hh
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨t, hst⟩ := exists_isCompl s
  have hc : IsCompl s.toSubmodule t.toSubmodule :=
    IsCompl.of_le (congrArg Subrepresentation.toSubmodule hst.inf_eq_bot).le
      (congrArg Subrepresentation.toSubmodule hst.sup_eq_top).ge
  let e := Submodule.prodEquivOfIsCompl _ _ hc
  have he : ρ.character = s.toRepresentation.character + t.toRepresentation.character := by
    funext g
    have heq : ρ g = e.conj ((s.toRepresentation g).prodMap (t.toRepresentation g)) := by
      apply LinearMap.ext
      intro x
      obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      exact map_add (ρ g) (u : V) (v : V)
    rw [Pi.add_apply, Representation.character, heq, LinearMap.trace_conj',
      LinearMap.trace_prodMap']
    rfl
  have ht' : t ≠ ⊤ := fun h => hs (by simpa [h] using hst.inf_eq_bot)
  rw [he]
  exact (virt G).add_mem (decompose s.toRepresentation) (decompose t.toRepresentation)
termination_by Module.finrank ℂ V
decreasing_by
  · exact Submodule.finrank_lt fun h => ht (Subrepresentation.toSubmodule_injective h)
  · exact Submodule.finrank_lt fun h => ht' (Subrepresentation.toSubmodule_injective h)

private lemma mul_virt {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ G V) {f : G → ℂ} (hf : f ∈ virt G) :
    ρ.character * f ∈ virt G := by
  induction hf using Submodule.span_induction with
  | mem χ hχ =>
    obtain ⟨W, _, _, _, σ, _, rfl⟩ := (show atom χ from hχ)
    rw [← Representation.char_tensor]
    exact decompose _
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact (virt G).add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact (virt G).smul_mem c ha

private def pair (f g : G → ℂ) :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * g x⁻¹

private lemma orthogonal (hχ : atom χ) (hψ : atom ψ) :
    pair χ ψ = if χ = ψ then 1 else 0 := by
  obtain ⟨V, _, _, _, ρ, _, rfl⟩ := hχ
  obtain ⟨W, _, _, _, σ, _, rfl⟩ := hψ
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0)
  unfold pair
  rw [← Nat.card_eq_fintype_card, Representation.char_orthonormal]
  by_cases h : ρ.character = σ.character
  · rw [ite_eq_left h]
    have he := Representation.char_orthonormal ρ ρ
    rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩] at he
    rw [← Representation.char_orthonormal, ← h]
    exact he
  · rw [ite_eq_right h, ite_eq_right (fun ⟨e⟩ => h (Representation.char_iso e).symm)]

private def perm (G X : Type) [Group G] [MulAction G X] :
    Representation ℂ G (X → ℂ) where
  toFun g := { toFun := fun f x => f (g⁻¹ • x)
               map_add' := by intros; rfl
               map_smul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_smul]

omit [Fintype G] in
private lemma fixed (X : Type) [Fintype X] [MulAction G X] (g : G) :
    (perm G X).character g = (Nat.card {x : X // g • x = x} : ℂ) := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ X),
    Matrix.trace, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [perm, Pi.single_apply, inv_smul_eq_iff, @eq_comm X x (g • x)]

private abbrev Colors (G : Type) [Fintype G] (p : ℕ) :=
  {f : G → ZMod p // ∑ x, f x = 1}

private instance colorAction : MulAction G (Colors G p) where
  smul g f := ⟨fun x => f.1 (x * g), (Equiv.sum_comp (Equiv.mulRight g) f.1).trans f.2⟩
  one_smul f := Subtype.ext (funext fun x => congrArg f.1 (mul_one x))
  mul_smul g h f := Subtype.ext (funext fun x => congrArg f.1 (mul_assoc x g h).symm)

-- Translation by a fixed coloring identifies all fixed colorings with a subgroup
-- of the additive group of functions G → ZMod p.
private lemma color_pow [hp : Fact p.Prime] (g : G) (f : Colors G p) (hf : g • f = f) :
    ∃ i ≤ Fintype.card G, (perm G (Colors G p)).character g = (p : ℂ) ^ i := by
  let H : AddSubgroup (G → ZMod p) := {
    carrier := {a | (∑ x, a x) = 0 ∧ ∀ x, a (x * g) = a x}
    zero_mem' := by simp
    add_mem' := by
      rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      simp [Finset.sum_add_distrib, ha, hb, ha', hb']
    neg_mem' := by
      rintro a ⟨ha, ha'⟩
      simp [ha, ha'] }
  have hi (x : G) : f.1 (x * g) = f.1 x := congrFun (congrArg Subtype.val hf) x
  let e : {x : Colors G p // g • x = x} ≃ H := {
    toFun u := ⟨u.1.1 - f.1, by
      have hu (x : G) : u.1.1 (x * g) = u.1.1 x := congrFun (congrArg Subtype.val u.2) x
      exact ⟨by simp [Finset.sum_sub_distrib, f.2, u.1.2], by simp [hi, hu]⟩⟩
    invFun a := ⟨⟨a.1 + f.1, by simp [Finset.sum_add_distrib, a.2.1, f.2]⟩,
      Subtype.ext (funext fun x => congrArg₂ (· + ·) (a.2.2 x) (hi x))⟩
    left_inv u := Subtype.ext (Subtype.ext (sub_add_cancel _ _))
    right_inv a := Subtype.ext (add_sub_cancel_right _ _) }
  have hd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G → ZMod p), Fintype.card_fun, ZMod.card] at hd
  obtain ⟨i, hle, he⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  exact ⟨i, hle, by rw [fixed, Nat.card_congr e, he, Nat.cast_pow]⟩

-- A fixed coloring is constant on cosets of ⟨g⟩. If p divides the order of g,
-- the sum on each such coset is zero.
private lemma color_order [Fact p.Prime] (g : G) (f : Colors G p) (hf : g • f = f) :
    ¬ p ∣ orderOf g := by
  intro hd
  let H := Subgroup.zpowers g
  have hz : (Fintype.card H : ZMod p) = 0 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hi (x : G) (h : H) : f.1 (x * h.1) = f.1 x := by
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr h.property
    change g ^ n = h.1 at hn
    rw [← hn]
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (congrFun (congrArg Subtype.val hf) (x * g ^ n)).trans ih
  let j : (G ⧸ H) × H → G := fun a => a.1.out * a.2.1
  have hj : Function.Bijective j := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, Nat.card_congr Subgroup.groupEquivQuotientProdSubgroup.symm⟩
    rintro ⟨a, b⟩ ⟨c, d⟩ (h : a.out * b.1 = c.out * d.1)
    have ht := congrArg (fun x : G => (x : G ⧸ H)) h
    simp only [QuotientGroup.mk_mul_of_mem _ b.2, QuotientGroup.mk_mul_of_mem _ d.2,
      Quotient.out_eq'] at ht
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  have hs := f.2
  rw [← (Equiv.ofBijective j hj).sum_comp f.1,
    Fintype.sum_prod_type] at hs
  apply zero_ne_one (α := ZMod p)
  rw [← hs]
  symm
  apply Finset.sum_eq_zero
  intro q _
  change ∑ h : H, f.1 (q.out * h.1) = 0
  simp [hi, nsmul_eq_mul, hz]

private def mask (p : ℕ) (g : G) : ℂ :=
  if ∃ f : Colors G p, g • f = f then 1 else 0

private lemma mask_inv (g : G) : mask p g⁻¹ = mask p g := by
  simp only [mask, inv_smul_eq_iff]
  simp only [eq_comm]

private lemma mask_conj (y g : G) : mask p (y * g * y⁻¹) = mask p g := by
  unfold mask
  congr 1
  apply propext
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨y⁻¹ • f, by rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at hf; exact hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨y • f, by simp [mul_smul, hf]⟩

-- If A counts fixed colorings then ∏ᵢ (pⁱ - A) is zero on the support of A
-- and equals p ^ (∑ i) elsewhere. Tensor products realize the factors on characters.
private lemma masked [hp : Fact p.Prime] (hχ : atom χ) :
    ∃ n : ℕ, (p ^ n : ℕ) • (mask p * χ) ∈ virt G := by
  let ρ := perm G (Colors G p)
  let S := Finset.range (Fintype.card G + 1)
  have hv : χ ∈ virt G := Submodule.subset_span hχ
  have ha (s : Finset ℕ) : (fun g => (∏ i ∈ s, ((p : ℂ) ^ i - ρ.character g)) * χ g)
      ∈ virt G := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      convert (virt G).sub_mem ((virt G).nsmul_mem ih (p ^ i)) (mul_virt ρ ih) using 1
      funext g
      simp [hi, sub_mul, mul_assoc, nsmul_eq_mul]
  refine ⟨∑ i ∈ S, i, ?_⟩
  convert (virt G).sub_mem ((virt G).nsmul_mem hv (p ^ (∑ i ∈ S, i))) (ha S) using 1
  funext g
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, nsmul_eq_mul, Nat.cast_pow, mask]
  split
  · rename_i h
    obtain ⟨f, hf⟩ := h
    obtain ⟨i, hi, he⟩ := color_pow g f hf
    have hz : ∏ i ∈ S, ((p : ℂ) ^ i - ρ.character g) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) (sub_eq_zero.mpr he.symm)
    simp [hz]
  · rename_i h
    have he : ρ.character g = 0 := by
      unfold ρ
      rw [fixed, Nat.card_eq_zero.mpr (.inl ⟨fun f => h ⟨f.1, f.2⟩⟩)]
      simp
    simp [he, Finset.prod_pow_eq_pow_sum S (fun i => i) (p : ℂ)]

private def cut (p : ℕ) (χ : G → ℂ) (g : G) := mask p g * χ g⁻¹

private lemma cut_class (p : ℕ) (hχ : atom χ) (y g : G) :
    cut p χ (y * g * y⁻¹) = cut p χ g := by
  obtain ⟨V, _, _, _, ρ, _, rfl⟩ := hχ
  simp [cut, mask_conj, ← mul_assoc]

private lemma cut_int (p : ℕ) (hχ : atom χ) (g : G) : cut p χ g ∈ AlgIntRing := by
  unfold cut mask
  split <;> simp [char_int hχ]

-- Only the identity can fix both a coloring and a coset of a Sylow p-subgroup.
private lemma sylow_cut [hp : Fact p.Prime] (S : Sylow p G) (hψ : IsIrrCharacter G ψ) :
    eigen (cut p (perm G (G ⧸ S.toSubgroup)).character) ψ = S.index := by
  let H := S.toSubgroup
  have h1 : mask p (1 : G) = 1 := by
    have f : Colors G p := ⟨fun g => if g = 1 then 1 else 0, by simp⟩
    exact ite_eq_left ⟨f, one_smul _ _⟩
  unfold eigen
  rw [Finset.sum_eq_single (1 : G)]
  · rw [cut, h1, one_mul, inv_one, Representation.char_one, Module.finrank_pi,
      mul_div_cancel_right₀ _ (degree_ne hψ), Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  · intro g _ hn
    unfold cut mask
    split
    · rename_i he
      obtain ⟨f, hf⟩ := he
      have he : IsEmpty {x : G ⧸ H // g⁻¹ • x = x} := by
        constructor
        rintro ⟨x, hx⟩
        have hx' : g • x = x := (inv_smul_eq_iff.mp hx).symm
        induction x using QuotientGroup.induction_on with
        | _ y =>
          have hy : y⁻¹ * (g * y) ∈ H := QuotientGroup.eq.mp hx'.symm
          obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp S.isPGroup' ⟨_, hy⟩
          rw [Subgroup.orderOf_mk, ← mul_assoc] at hk
          have heq : orderOf (y⁻¹ * g * y) = orderOf g := by
            simpa using orderOf_injective (MulAut.conj y⁻¹).toMonoidHom
              (MulAut.conj y⁻¹).injective g
          rw [heq] at hk
          cases k with
          | zero => exact hn (orderOf_eq_one_iff.mp (hk.trans (pow_zero p)))
          | succ k => exact color_order g f hf (hk.symm ▸ dvd_pow_self p (Nat.succ_ne_zero k))
      rw [fixed, Nat.card_eq_zero.mpr (.inl he)]
      simp
    · simp
  · simp

-- The index of S is a unit. At least one irreducible term in the expansion of
-- the permutation character contributes a unit, and uniformity propagates it.
private lemma pick (hB : IsPBlock p P B) :
    ∃ χ : G → ℂ, atom χ ∧ ∀ ψ ∈ B, ¬ InLocalMaxIdeal P (eigen (cut p χ) ψ) := by
  have := hB.2.1.isPrime
  have : Fact p.Prime := ⟨hB.1⟩
  obtain ⟨ψ, hψ⟩ := hB.2.2.2.1
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  let ρ := perm G (G ⧸ S.toSubgroup)
  obtain ⟨a, s, hs, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp (decompose ρ)
  have ho : ∃ χ ∈ s, ¬ InLocalMaxIdeal P (eigen (cut p χ) ψ) := by
    by_contra! h
    have hh : ∀ χ ∈ s, ∃ b : AlgIntRing, b ∈ P ∧ (b : ℂ) = eigen (cut p χ) ψ := by
      intro χ hχ
      have ha : atom χ := hs hχ
      let z : AlgIntRing := ⟨_, eigen_int (hB.2.2.2.2.1 _ hψ) _
        (cut_class p ha) (cut_int p ha)⟩
      exact ⟨z, (max_iff z).mp (h χ hχ), rfl⟩
    choose! b hb hbe using hh
    have hm : ∑ χ ∈ s, (a χ : AlgIntRing) * b χ ∈ P :=
      P.sum_mem fun χ hχ => P.mul_mem_left _ (hb χ hχ)
    have hsum : (∑ χ ∈ s, (a χ : AlgIntRing) * b χ) = (S.index : AlgIntRing) := by
      apply Subtype.ext
      rw [Subring.coe_natCast, ← sylow_cut S (hB.2.2.2.2.1 _ hψ)]
      change (AlgIntRing.subtype (∑ χ ∈ s, (a χ : AlgIntRing) * b χ)) = eigen (cut p ρ.character) ψ
      rw [← he, map_sum]
      simp only [eigen, cut, Finset.sum_apply, Pi.smul_apply]
      simp only [zsmul_eq_mul, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      change ((a χ : AlgIntRing) : ℂ) * (b χ : ℂ) = _
      rw [hbe χ hχ]
      simp only [eigen, cut, Subring.coe_intCast, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem
      (hB.1.coprime_iff_not_dvd.mpr S.not_dvd_index).cast hB.2.2.1 (hsum ▸ hm)
  obtain ⟨χ, hχ, h⟩ := ho
  exact ⟨χ, hs hχ, fun _ hφ => uniform hB _ (cut_class p (hs hχ)) (cut_int p (hs hχ)) hψ h hφ⟩

private lemma pair_symm (f g : G → ℂ) : pair f g = pair g f := by
  unfold pair
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by simp [mul_comm]

private lemma expand_pair (s : Finset (G → ℂ)) (q : (G → ℂ) → ℚ)
    {f : G → ℂ} (he : ∀ g, f g = ∑ φ ∈ s, (q φ : ℂ) * φ g) (ψ : G → ℂ) :
    pair f ψ = ∑ φ ∈ s, (q φ : ℂ) * pair φ ψ := by
  simp only [pair, he, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

-- Include B and χ in the finite expansion, allowing zero coefficients.
-- Symmetry of the pairing and invariance of the indicator under inversion
-- identify the squared norm of the projection with its χ coefficient.
private lemma projection [hp : Fact p.Prime] (hχ : atom χ) (hb : ∀ ψ ∈ B, atom ψ) :
    ∃ (s : Finset (G → ℂ)) (q : (G → ℂ) → ℚ) (n : ℕ),
      B ⊆ s ∧ χ ∈ s ∧ (∑ φ ∈ s, q φ ^ 2) = q χ ∧
      ∀ ψ ∈ B, pair ψ (mask p * χ) = (q ψ : ℂ) ∧ ∃ a : ℤ, (p : ℂ) ^ n * (q ψ : ℂ) = a := by
  obtain ⟨n, hn⟩ := masked (p := p) hχ
  obtain ⟨t, ht, ht'⟩ := Submodule.mem_span_finite_of_mem_span hn
  let s := insert χ (B ∪ t)
  have hs : ∀ φ ∈ s, atom φ := by
    intro φ hφ
    simp only [s, Finset.mem_insert, Finset.mem_union] at hφ
    rcases hφ with rfl | h | h
    · exact hχ
    · exact hb _ h
    · exact ht h
  have hbs : B ⊆ s := fun x hx => by simp [s, hx]
  have hxs : χ ∈ s := by simp [s]
  have ht'' : (↑t : Set (G → ℂ)) ⊆ ↑s := fun x hx => by
    simp [s, show x ∈ t from hx]
  obtain ⟨a, _, ha⟩ := Submodule.mem_span_finset.mp (Submodule.span_mono ht'' ht')
  let q (φ) := (a φ : ℚ) / (p : ℚ) ^ n
  have hpn : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hqa (φ) : (p : ℂ) ^ n * (q φ : ℂ) = a φ := by
    simp only [q, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast]
    field_simp
  have he (g : G) : (mask p * χ : G → ℂ) g = ∑ φ ∈ s, (q φ : ℂ) * φ g := by
    apply mul_left_cancel₀ hpn
    have ha' := congrFun ha g
    simp only [Finset.sum_apply, Pi.smul_apply] at ha'
    simp only [nsmul_eq_mul, zsmul_eq_mul, Nat.cast_pow] at ha'
    rw [← ha', Finset.mul_sum]
    exact Finset.sum_congr rfl fun φ _ => by rw [← mul_assoc, hqa]
  have coeff (ψ) (hψ : ψ ∈ s) : pair ψ (mask p * χ) = (q ψ : ℂ) := by
    rw [pair_symm, expand_pair s q he, Finset.sum_eq_single_of_mem ψ hψ]
    · simp [orthogonal (hs ψ hψ) (hs ψ hψ)]
    · intro φ hφ hne
      simp [orthogonal (hs φ hφ) (hs ψ hψ), hne]
  refine ⟨s, q, n, hbs, hxs, ?_, fun ψ hψ => ⟨coeff ψ (hbs hψ), a ψ, hqa ψ⟩⟩
  have hid : pair (mask p * χ) (mask p * χ) = pair χ (mask p * χ) := by
    unfold pair
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Pi.mul_apply, mask_inv]
    unfold mask
    split <;> simp
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_sum, ← coeff χ hxs, ← hid, expand_pair s q he]
  exact Finset.sum_congr rfl fun φ hφ => by rw [Rat.cast_pow, sq, coeff φ hφ]

private lemma contribution (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D)
    (hχ : atom χ) (hψ : ψ ∈ B) (hu : ¬ InLocalMaxIdeal P (eigen (cut p χ) ψ))
    {q : ℚ} (he : pair ψ (mask p * χ) = (q : ℂ))
    {n : ℕ} {a : ℤ} (ha : (p : ℂ) ^ n * (q : ℂ) = a) :
    1 ≤ ((Nat.card D : ℚ) * q) ^ 2 := by
  have hp := hB.2.1.isPrime
  have hψ' := hB.2.2.2.2.1 ψ hψ
  have ht : (Nat.card D : ℂ) * (q : ℂ) =
      ((Nat.card D : ℂ) * ψ 1 / Fintype.card G) * eigen (cut p χ) ψ := by
    rw [← he]
    unfold pair eigen
    simp only [Pi.mul_apply, mask_inv, cut]
    have h1 := degree_ne hψ'
    have h2 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    field_simp
    exact Finset.sum_congr rfl fun x _ => by ring
  have hl : (Nat.card D : ℂ) * (q : ℂ) ∈ loc P := by
    rw [ht]
    exact (loc P).mul_mem (defect_local hB hD hψ) (in_loc
      (eigen_int hψ' _ (cut_class p hχ) (cut_int p hχ)))
  obtain ⟨k, hk⟩ := local_integer hB hl (n := n) (z := (Nat.card D : ℤ) * a) (by
    push_cast; rw [mul_left_comm, ha])
  have hne : eigen (cut p χ) ψ ≠ 0 := fun h =>
    hu ⟨0, 1, P.zero_mem, hp.one_notMem, by simp [h]⟩
  have hk' : k ≠ 0 := by
    rw [ht] at hk
    have hd : (Nat.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hg : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    exact fun h => mul_ne_zero (div_ne_zero (mul_ne_zero hd (degree_ne hψ')) hg) hne
      (hk.trans (by simp [h]))
  have hq : (Nat.card D : ℚ) * q = k := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact hk
  rw [hq]
  exact_mod_cast Int.add_one_le_of_lt (sq_pos_of_ne_zero hk')

end

theorem brauer_feit_quadratic_bound {G : Type} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G)
    (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D) :
    (B.card : ℚ) ≤ (1 / 4 : ℚ) * (Nat.card D : ℚ) ^ 2 + 1 := by
  classical
  have : Fact p.Prime := ⟨hB.1⟩
  obtain ⟨χ, hχ, hu⟩ := pick hB
  obtain ⟨s, q, n, hbs, hxs, hs, hq⟩ := projection (p := p) (B := B) hχ
    (fun ψ hψ => to_atom (hB.2.2.2.2.1 ψ hψ))
  -- The argument does not require the chosen χ to belong to B.
  have hcard : B.card ≤ (B.erase χ).card + 1 := by
    have := Finset.pred_card_le_card_erase (s := B) (a := χ)
    omega
  have hle : ((B.erase χ).card : ℚ) ≤
      (Nat.card D : ℚ) ^ 2 * (q χ - q χ ^ 2) := by
    calc
      _ = ∑ _ψ ∈ B.erase χ, (1 : ℚ) := by simp
      _ ≤ ∑ ψ ∈ B.erase χ, ((Nat.card D : ℚ) * q ψ) ^ 2 := by
        refine Finset.sum_le_sum fun ψ hψ => ?_
        have h := (Finset.mem_erase.mp hψ).2
        obtain ⟨he, a, ha⟩ := hq ψ h
        exact contribution hB hD hχ h (hu ψ h) he ha
      _ ≤ ∑ ψ ∈ s.erase χ, ((Nat.card D : ℚ) * q ψ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase χ hbs)
          fun _ _ _ => sq_nonneg _
      _ = _ := by
        simp only [mul_pow, ← Finset.mul_sum]
        rw [Finset.sum_erase_eq_sub hxs, hs]
  have hc : (B.card : ℚ) ≤ ((B.erase χ).card : ℚ) + 1 := by exact_mod_cast hcard
  linarith [sq_nonneg ((Nat.card D : ℚ) * (q χ - 1 / 2))]

end BrauerKBConjecture
