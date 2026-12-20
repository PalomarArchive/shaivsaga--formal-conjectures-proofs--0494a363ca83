module

public import Mathlib

@[expose] public section

namespace MvPolynomial
variable {n : ℕ} {k : Type*} [Field k]

noncomputable def hilbertFunction (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) : ℕ :=
  Module.finrank k ↥(Submodule.restrictScalars k I ⊓ homogeneousSubmodule (Fin n) k d)

end MvPolynomial

namespace FrobergConjecture
def frobergRawCoeff (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (t : ℕ) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
    if ∑ j ∈ S, d j ≤ t then
      (-1 : ℤ) ^ S.card *
        (Nat.choose (n + (t - ∑ j ∈ S, d j) - 1) (t - ∑ j ∈ S, d j) : ℤ)
    else 0

def frobergTruncatedCoeff (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (t : ℕ) : ℕ :=
  if ∀ u ≤ t, 0 < frobergRawCoeff n d u then (frobergRawCoeff n d t).toNat else 0

noncomputable def quotientHilbertFunction {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (t : ℕ) : ℕ :=
  Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K t) -
    MvPolynomial.hilbertFunction I t

variable {K : Type*} [Field K]
section Perturbation
open Module LinearMap Filter
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
  [FiniteDimensional K W]

/-- Rescale the columns indexed by the kernel before specializing a pencil. -/
private lemma pencil (A B : V →ₗ[K] W) : ∀ᶠ s : K in cofinite, finrank K ↥(range A ⊔ (ker A).map B) ≤ finrank K (range (s • A + B)) := by
  let F := A.coprod (B.comp (ker A).subtype); let P := range F; obtain ⟨r, hr⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective P.subtype (ker_eq_bot.mpr P.subtype_injective); let L : P →ₗ[K] V := (LinearMap.fst K V (ker A)).comp r
  let E : Module.End K P := -(π.comp (B.comp L)); have hp : range A ⊔ (ker A).map B = P := by simp [P, F, range_coprod, range_comp]
  rw [hp]; have he : ∀ᶠ s : K in cofinite, ¬ E.HasEigenvalue s := by
    simpa only [Filter.eventually_iff, Filter.mem_cofinite, Set.compl_ofPred, not_not] using E.finite_hasEigenvalue
  filter_upwards [he] with s hs; let D := s • A + B; let M := L + s • ((ker A).subtype.comp ((LinearMap.snd K V (ker A)).comp r)); apply LinearMap.finrank_le_finrank_of_injective (f := D.rangeRestrict.comp M)
  rw [← ker_eq_bot, ker_eq_bot']; intro x hx; by_contra hn; apply hs; refine Module.End.hasEigenvalue_of_hasEigenvector (show E.HasEigenvector s x from ⟨?_, hn⟩); rw [Module.End.mem_eigenspace_iff]
  have hF : A (L x) + B (r x).2 = (x : W) := congrArg Subtype.val (LinearMap.congr_fun hr x); have hD : s • (x : W) + B (L x) = 0 := by
    have h : D (M x) = 0 := congrArg Subtype.val hx; have hz : A (r x).2 = 0 := (r x).2.property; change s • A (L x + s • ((r x).2 : V)) + B (L x + s • ((r x).2 : V)) = 0 at h
    rw [map_add, map_smul, hz, smul_zero, add_zero, map_add, map_smul] at h; rw [← hF, smul_add, add_assoc, add_comm (s • B _)]; exact h
  have hπx : π x = x := LinearMap.congr_fun hπ x; change -π (B (L x)) = s • x; rw [← neg_eq_iff_add_eq_zero.mpr hD, map_neg, map_smul, hπx, neg_neg]
private lemma tangent [Infinite K] (A B : V →ₗ[K] W) (h : ∀ s : K, finrank K (range (s • A + B)) ≤ finrank K (range A)) : (ker A).map B ≤ range A := by
  obtain ⟨s, hs⟩ := (pencil A B).exists; exact le_sup_right.trans (Submodule.eq_of_le_of_finrank_le le_sup_left (hs.trans (h s))).ge
/-- In the constant range, a rank defect would give an invariant kernel. -/
private lemma translated_rank [Infinite K] {L ι : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [Fintype ι] (D : Submodule K (ι → L)) (U : ι → Submodule K L)
    (x : L) (η : L →ₗ[K] K) (cyclic : ∀ b, (∀ n : ℕ, η (x ^ n * b) = 0) → b = 0)
    (hd : ∀ b : ι → L, (∀ i, ∀ u ∈ U i, η (u * b i) = 0) → b ∈ D ∧ x • b ∈ D ∧ ∀ i, η (b i) = 0)
    (M : (ι → L) → D →ₗ[K] L) (hm : ∀ a (v : D), M a v = ∑ i, a i * v.val i) :
    ∃ a, (∀ i, a i ∈ U i) ∧ (Function.Injective (M a) ∨ Function.Surjective (M a)) := by
  classical
  let R (a : ι → L) := finrank K (range (M a)); let S := (Finset.range (finrank K L + 1)).filter fun n => ∃ a, (∀ i, a i ∈ U i) ∧ R a = n; have memR (a) (ha : ∀ i, a i ∈ U i) : R a ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)), a, ha, rfl⟩
  have hs : S.Nonempty := ⟨_, memR (fun _ => 0) (fun i => (U i).zero_mem)⟩; obtain ⟨a, haU, he⟩ := (Finset.mem_filter.mp (S.max'_mem hs)).2; refine ⟨a, haU, ?_⟩; let A := M a; have ha := hm a
  have opt (i) (u) (hu : u ∈ U i) (s : K) : finrank K (range (s • A + (LinearMap.mulLeft K u).comp ((LinearMap.proj i).comp D.subtype))) ≤ finrank K (range A) := by
    let b : ι → L := fun j => s • a j + if i = j then u else 0; have hb (j) : b j ∈ U j := by
      apply (U j).add_mem ((U j).smul_mem s (haU j)); split
      next h => subst j; exact hu
      next => exact (U j).zero_mem
    have hM : s • A + (LinearMap.mulLeft K u).comp ((LinearMap.proj i).comp D.subtype) = M b := by
      ext v; simp [A, hm, b, add_mul, ite_mul, Finset.sum_add_distrib, Finset.smul_sum]
    rw [hM]; exact (Finset.le_max' S _ (memR b hb)).trans_eq he.symm
  change Function.Injective A ∨ Function.Surjective A; by_cases h : Function.Surjective A
  · exact Or.inr h
  left; let T : L →ₗ[K] Module.Dual K (range A) :=
    { toFun := fun c => (η.comp (LinearMap.mulLeft K c)).comp (range A).subtype
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp }
  have hT : ¬ Function.Injective T := by
    intro ht; have hi := LinearMap.finrank_le_finrank_of_injective ht; rw [Subspace.dual_finrank_eq] at hi; apply h; rw [← range_eq_top]; exact Submodule.eq_of_le_of_finrank_le le_top (by simpa using hi)
  rw [← ker_eq_bot, ker_eq_bot', not_forall] at hT; obtain ⟨c, hc⟩ := hT; push Not at hc; let X := (ker A).map D.subtype; have mem (v : ι → L) : v ∈ X ↔ v ∈ D ∧ ∑ i, a i * v i = 0 := by
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.property, (ha w).symm.trans hw⟩
    · rintro ⟨hv, hz⟩; exact ⟨⟨v, hv⟩, LinearMap.mem_ker.mpr ((ha _).trans hz), rfl⟩
  have step (v) (hv : v ∈ X) : c • v ∈ X ∧ x • c • v ∈ X ∧ ∀ i, η ((c • v) i) = 0 := by
    obtain ⟨w, hw, rfl⟩ := hv; have hh := hd (c • w.val) (by
      intro i u hu; have r : u * w.val i ∈ range A := tangent A _ (opt i u hu) ⟨w, hw, rfl⟩; have he := LinearMap.congr_fun hc.1 (⟨_, r⟩ : range A); change η (c * (u * w.val i)) = 0 at he
      simpa [mul_left_comm u c] using he)
    have sc (z : L) (v : ι → L) (e : ∑ i, a i * v i = 0) : ∑ i, a i * (z • v) i = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum, e, mul_zero]
    have hz := sc c w.val ((ha w).symm.trans hw); exact ⟨(mem _).mpr ⟨hh.1, hz⟩, (mem _).mpr ⟨hh.2.1, sc x _ hz⟩, hh.2.2⟩
  let C : X →ₗ[K] X := (c • X.subtype).codRestrict X (fun v => (step _ v.property).1); have hC : Function.Injective C := fun v w hcw =>
    Subtype.ext (smul_right_injective _ hc.2 (congrArg Subtype.val hcw))
  have stable (v) (hv : v ∈ X) : x • v ∈ X ∧ ∀ i, η (v i) = 0 := by
    obtain ⟨w, hw⟩ := (LinearMap.surjective_of_injective hC) ⟨v, hv⟩; rw [← show c • w.val = v from congrArg Subtype.val hw]; exact (step w.val w.property).2
  rw [← ker_eq_bot, ker_eq_bot']; intro v hv; have hpow (n : ℕ) : (x ^ n) • v.val ∈ X := by
    induction n with
    | zero => simpa using (show v.val ∈ X from ⟨v, hv, rfl⟩)
    | succ n ih => rw [pow_succ', mul_smul]; exact (stable _ ih).1
  exact Subtype.ext (funext fun i => cyclic _ fun n => (stable _ (hpow n)).2 i)
end Perturbation
local notation "qHF" => quotientHilbertFunction
local notation "rawCoeff" => frobergRawCoeff
local notation "truncCoeff" => frobergTruncatedCoeff
local notation "piece" => MvPolynomial.homogeneousSubmodule
open Finset MvPolynomial
variable {n r : ℕ}
private noncomputable def slice (n t : ℕ) : Finset (Fin n →₀ ℕ) := univ.finsuppAntidiag t
private lemma in_slice {m : Fin n →₀ ℕ} {t : ℕ} : m ∈ slice n t ↔ m.degree = t := by
  simp [slice, mem_finsuppAntidiag, Finsupp.degree_eq_sum]
private lemma supported_rank (K : Type*) [Field K] (s : Finset (Fin n →₀ ℕ)) : Module.finrank K (AddMonoidAlgebra.supported K K (s : Set (Fin n →₀ ℕ))) = s.card := by
  rw [(AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]; exact Fintype.card_coe s
private def divisors (a : Fin r → Fin n →₀ ℕ) (m : Fin n →₀ ℕ) := univ.filter fun j => a j ≤ m
private noncomputable def standard (a : Fin r → Fin n →₀ ℕ) (t : ℕ) := (slice n t).filter fun m => divisors a m = ∅
private lemma no_div {a : Fin r → Fin n →₀ ℕ} {m : Fin n →₀ ℕ} : divisors a m = ∅ ↔ ¬∃ j, a j ≤ m := by
  simp [divisors, filter_eq_empty_iff]
private lemma monomial_count (K : Type*) [Field K] (a : Fin r → Fin n →₀ ℕ) (t : ℕ) : qHF (Ideal.span (Set.range (fun j => monomial (a j) (1 : K)))) t = (standard a t).card := by
  let I := Ideal.span (Set.range (fun j => monomial (a j) (1 : K))); have h : piece (Fin n) K t = AddMonoidAlgebra.supported K K (slice n t : Set (Fin n →₀ ℕ)) := by
    rw [homogeneousSubmodule_eq_finsupp_supported]; congr 1; ext; exact in_slice.symm
  have he : Submodule.restrictScalars K I ⊓ piece (Fin n) K t = AddMonoidAlgebra.supported K K (↑((slice n t).filter fun m => ∃ j, a j ≤ m) : Set (Fin n →₀ ℕ)) := by
    rw [h]; ext p; change p ∈ I ∧ (∀ m ∈ p.support, m ∈ slice n t) ↔ ∀ m ∈ p.support, m ∈ (slice n t).filter fun m => ∃ j, a j ≤ m; have hr : Set.range (fun j => monomial (a j) (1 : K)) =
        (fun u => monomial u (1 : K)) '' Set.range a := Set.range_comp (fun u => monomial u (1 : K)) a
    simp only [I, hr, mem_ideal_span_monomial_image, Set.mem_range, mem_filter]; grind
  unfold quotientHilbertFunction hilbertFunction; rw [he, h, supported_rank, supported_rank]; have hcard := card_filter_add_card_filter_not (s := slice n t) (fun m => ∃ j, a j ≤ m)
  simp only [standard, no_div]; omega
private lemma shift_count (a : Fin n →₀ ℕ) (t : ℕ) : #((slice n t).filter fun m => a ≤ m) = if a.degree ≤ t then (n + (t - a.degree) - 1).choose (t - a.degree) else 0 := by
  split
  next ha =>
    have h : #((slice n t).filter fun m => a ≤ m) = #(slice n (t - a.degree)) := by
      symm; refine card_bij (fun m _ => a + m) ?_ ?_ ?_
      · intro m hm; rw [in_slice] at hm; simp [in_slice, hm, Nat.add_sub_of_le ha]
      · intro m _ k _ h; exact add_left_cancel h
      · intro m hm; rw [mem_filter, in_slice] at hm; obtain ⟨k, rfl⟩ := le_iff_exists_add.mp hm.2; refine ⟨k, in_slice.mpr ?_, rfl⟩; rw [map_add] at hm; omega
    rw [h]; simp [slice, card_finsuppAntidiag_nat_eq_choose]
  next ha =>
    rw [card_eq_zero, filter_eq_empty_iff]; exact fun m hm h => ha ((Finsupp.degree_mono h).trans_eq (in_slice.mp hm))
private noncomputable def weight (a : Fin r → Fin n →₀ ℕ) (m : Fin n →₀ ℕ) : ℤ := ∑ s ∈ (univ : Finset (Fin r)).powerset, if ∑ j ∈ s, a j ≤ m then (-1 : ℤ) ^ s.card else 0
private lemma raw_weight {d : Fin r → ℕ} (a : Fin r → Fin n →₀ ℕ) (ha : ∀ j, (a j).degree = d j) (t : ℕ) : rawCoeff n d t = ∑ m ∈ slice n t, weight a m := by
  unfold weight frobergRawCoeff; rw [sum_comm (s := slice n t)]; refine sum_congr rfl fun s _ => ?_; rw [← sum_filter, sum_const, nsmul_eq_mul, shift_count, map_sum]; simp only [ha]; split <;> simp [*, mul_comm]
private lemma weight_eq {a : Fin r → Fin n →₀ ℕ} {m : Fin n →₀ ℕ} (h : ∀ s ⊆ divisors a m, ∑ j ∈ s, a j ≤ m) : weight a m = if divisors a m = ∅ then 1 else 0 := by
  unfold weight; rw [← sum_filter, ← sum_powerset_neg_one_pow_card]; congr 1; ext s; simp only [mem_filter, mem_powerset, subset_univ, true_and]; refine ⟨fun hs j hj => mem_filter.mpr ⟨mem_univ _, ?_⟩, h s⟩
  exact (single_le_sum (f := a) (fun _ _ => zero_le) hj).trans hs
private lemma standard_down {a : Fin r → Fin n →₀ ℕ} {u t : ℕ} (h : (standard a t).Nonempty) (hu : u ≤ t) : (standard a u).Nonempty := by
  obtain ⟨m, hm⟩ := h; rw [standard, mem_filter, in_slice, no_div] at hm; obtain ⟨k, hk, hku⟩ := Finsupp.exists_le_degree_eq m u (hu.trans_eq hm.1.symm)
  refine ⟨k, mem_filter.mpr ⟨in_slice.mpr hku, no_div.mpr ?_⟩⟩; rintro ⟨j, hj⟩; exact hm.2 ⟨j, hj.trans hk⟩
private lemma trunc_of_count {d : Fin r → ℕ} (a : Fin r → Fin n →₀ ℕ) (h : ∀ t, (standard a t).Nonempty → rawCoeff n d t = (standard a t).card)
    (hz : ∀ t, (standard a t) = ∅ → ∃ u ≤ t, rawCoeff n d u ≤ 0)
    (t : ℕ) : (standard a t).card = truncCoeff n d t := by
  unfold frobergTruncatedCoeff; by_cases ht : (standard a t).Nonempty
  · have hpos : ∀ u ≤ t, 0 < rawCoeff n d u := by
      intro u hu; rw [h u (standard_down ht hu)]; exact_mod_cast card_pos.mpr (standard_down ht hu)
    rw [ite_eq_left hpos, h t ht, Int.toNat_natCast]
  · obtain ⟨u, hu, hle⟩ := hz t (not_nonempty_iff_eq_empty.mp ht); rw [ite_eq_right (fun hh => (hh u hu).not_ge hle), not_nonempty_iff_eq_empty.mp ht, card_empty]
private lemma regular_count {d : Fin r → ℕ} (e : Fin r → Fin n) (t : ℕ) (hin : ∀ i j, d i ≤ t → d j ≤ t → e i = e j → i = j) :
    rawCoeff n d t = (standard (fun j => Finsupp.single (e j) (d j)) t).card := by
  let a := fun j => Finsupp.single (e j) (d j); rw [raw_weight a (by simp [a])]; change _ = ((#(standard a t) : ℕ) : ℤ); unfold standard; rw [← sum_boole]
  refine sum_congr rfl fun m hm => weight_eq fun s hs => ?_; have hd (i) (hi : i ∈ s) : d i ≤ t := by simpa [a, in_slice.mp hm] using Finsupp.degree_mono (mem_filter.mp (hs hi)).2
  intro i; rw [Finsupp.finsetSum_apply]; by_cases hi : ∃ j ∈ s, e j = i
  · obtain ⟨j, hj, rfl⟩ := hi; rw [sum_eq_single_of_mem j hj]
    · exact (mem_filter.mp (hs hj)).2 _
    · intro k hk hkj; have hne : e k ≠ e j := fun h => hkj (hin _ _ (hd k hk) (hd j hj) h); simp [a, hne]
  · push Not at hi; rw [sum_eq_zero fun j hj => by simp [a, hi j hj]]
    exact Nat.zero_le _
private def realizes (K : Type*) [Field K] (n : ℕ) (d : Fin r → ℕ) : Prop := ∃ f : Fin r → MvPolynomial (Fin n) K, (∀ j, (f j).IsHomogeneous (d j)) ∧
    ∀ t, qHF (Ideal.span (Set.range f)) t = truncCoeff n d t
private lemma regular_case (K : Type*) [Field K] (d : Fin r → ℕ) (hr : r ≤ n) : realizes K n d := by
  let e := Fin.castLEEmb hr; let a := fun j => Finsupp.single (e j) (d j); refine ⟨fun j => monomial (a j) 1, fun j => isHomogeneous_monomial _ (by simp [a]), ?_⟩
  intro t; rw [monomial_count]; refine trunc_of_count a (fun u _ => regular_count e u (fun _ _ _ _ h => e.injective h)) ?_ t
  exact fun u hu => ⟨u, le_rfl, by rw [regular_count (d := d) e u (fun _ _ _ _ h => e.injective h)]; change (↑(standard a u).card : ℤ) ≤ 0; simp [hu]⟩
private lemma covered_weight {a : Fin r → Fin n →₀ ℕ} {m : Fin n →₀ ℕ} (h : ∃ j, a j ≤ m) (hp : ∀ i j, i ≠ j → ¬ a i + a j ≤ m) : weight a m ≤ 0 := by
  obtain ⟨k, hk⟩ := h; let U := (univ : Finset (Fin r)).powerset; have zero : (∑ s ∈ U, if s ⊆ {k} then (-1 : ℤ) ^ s.card else 0) = 0 := by
    rw [← sum_filter]; have hs : U.filter (fun s => s ⊆ {k}) = ({k} : Finset (Fin r)).powerset := by
      ext; simp [U]
    rw [hs, sum_powerset_neg_one_pow_card_of_nonempty (singleton_nonempty _)]
  rw [← zero]; refine sum_le_sum fun s _ => ?_; by_cases hs : s ⊆ {k}
  · have hle : ∑ i ∈ s, a i ≤ m := (sum_le_sum_of_subset (f := a) hs).trans (by simpa using hk)
    simp [hs, hle]
  rw [ite_eq_right hs]; split
  next hsum =>
    have hc : s.card ≤ 1 := by
      by_contra! hc; obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hc; have hh : a i + a j ≤ m := by
        rw [← sum_pair (f := a) hij]; exact (sum_le_sum_of_subset (s := {i,j}) (t := s) (f := a) (by intro l hl; simp only [mem_insert, mem_singleton] at hl; grind)).trans hsum
      exact hp i j hij hh
    have hne : s ≠ ∅ := fun he => hs (he ▸ empty_subset _); have h1 : s.card = 1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); omega
    simp [h1]
  next => exact le_rfl
private lemma cutoff_case (K : Type*) [Field K] {d : Fin r → ℕ} (a : Fin r → Fin n →₀ ℕ) (ha : ∀ j, (a j).degree = d j) (c : ℕ) (hlocal : ∀ m : Fin n →₀ ℕ, m.degree ≤ c → (∃ i, a i ≤ m) → weight a m = 0 ∨
      ((∀ i j, i ≠ j → ¬ a i + a j ≤ m) ∧ (m.degree < c → ∀ i j, a i ≤ m → a j ≤ m → i = j)))
    (hcover : ∀ m : Fin n →₀ ℕ, m.degree = c → ∃ i, a i ≤ m) :
    ∀ t, qHF (Ideal.span (Set.range (fun i => monomial (a i) (1 : K)))) t = truncCoeff n d t := by
  intro t; rw [monomial_count]; refine trunc_of_count a ?_ ?_ t
  · intro u hu; have huc : u < c := by
      by_contra! hc; obtain ⟨m, hm⟩ := standard_down hu hc; rw [standard, mem_filter, in_slice, no_div] at hm; exact hm.2 (hcover m hm.1)
    rw [raw_weight a ha]; unfold standard; rw [← sum_boole]; refine sum_congr rfl fun m hm => ?_; have hm' := (in_slice.mp hm).trans_lt huc; by_cases hex : ∃ i, a i ≤ m
    case neg =>
      apply weight_eq; rw [no_div.mpr hex]; intro s hs; simp [subset_empty.mp hs]
    rcases hlocal m hm'.le hex with hz | ⟨_, huniq⟩
    · simp [hz, no_div, hex]
    apply weight_eq; intro s hs; rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · simp [he]
    have hi' := (mem_filter.mp (hs hi)).2; have hs' : s ⊆ {i} := by
      intro j hj; exact mem_singleton.mpr (huniq hm' j i (mem_filter.mp (hs hj)).2 hi')
    exact (sum_le_sum_of_subset (f := a) hs').trans (by simpa using hi')
  · intro u hu; refine ⟨min u c, min_le_left _ _, ?_⟩; rw [raw_weight a ha]; refine sum_nonpos fun m hm => ?_; have hex : ∃ i, a i ≤ m := by
      rw [in_slice] at hm; rcases le_total c u with h | h
      · exact hcover m (hm.trans (min_eq_right h))
      by_contra hn; have : m ∈ standard a u := mem_filter.mpr ⟨in_slice.mpr (hm.trans (min_eq_left h)), no_div.mpr hn⟩; simp [hu] at this
    rcases hlocal m ((in_slice.mp hm).trans_le (min_le_right _ _)) hex with hz | ⟨hp, _⟩
    · exact hz.le
    · exact covered_weight hex hp
private lemma full_slice (K : Type*) [Field K] (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j) (hn : 1 ≤ n) (c : ℕ) (hc : ∀ i, c ≤ d i) (h : (n + c - 1).choose c ≤ #{i | d i = c}) : realizes K n d := by
  classical
  let s := univ.filter fun i => d i = c; obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card ↥(slice n c) ≤ Fintype.card ↥s by
      rw [Fintype.card_coe, Fintype.card_coe]; simpa [slice, card_finsuppAntidiag_nat_eq_choose] using h)
  let a : Fin r → Fin n →₀ ℕ := fun i =>
    if hi : ∃ m, (e m).val = i then hi.choose.val else Finsupp.single ⟨0, hn⟩ (d i)
  have ha (i) : (a i).degree = d i := by
    unfold a; split
    next hi =>
      rw [in_slice.mp hi.choose.property, ← hi.choose_spec]; exact (mem_filter.mp (e hi.choose).property).2.symm
    next => simp
  refine ⟨fun i => monomial (a i) 1, fun i => isHomogeneous_monomial _ (ha i), cutoff_case K a ha c ?_ ?_⟩
  · rintro m hm ⟨k, hk⟩; have hle := Finsupp.degree_mono hk; rw [ha] at hle; refine Or.inr ⟨fun i j _ hij => ?_, fun hlt => False.elim ((hlt.trans_le (hc k)).not_ge hle)⟩
    have hh := Finsupp.degree_mono hij; rw [map_add, ha, ha] at hh; exact (lt_of_le_of_lt (hm.trans (hc i)) (Nat.lt_add_of_pos_right (hd j))).not_ge hh
  · intro m hm; let x : ↥(slice n c) := ⟨m, in_slice.mpr hm⟩; have hx : ∃ y, (e y).val = (e x).val := ⟨x, rfl⟩; exact ⟨(e x).val, by unfold a; rw [dite_eq_left hx, e.injective (Subtype.ext hx.choose_spec)]⟩
/-- Place intervals to cover the row of length `w`, with disjoint intervals after deleting the last point from each. -/
private lemma pack (v : Fin r → ℕ) (s : Finset (Fin r)) (w : ℕ) (hl : ∑ j ∈ s, (v j - 1) < w) (hu : w ≤ ∑ j ∈ s, v j) : ∃ p : Fin r → ℕ, (∀ i ∈ s, p i + v i ≤ w) ∧ (∀ x < w, ∃ i ∈ s, p i ≤ x ∧ x < p i + v i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i + (v i - 1) ≤ p j ∨ p j + (v j - 1) ≤ p i := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hl hu; omega
  | @insert i s his ih =>
    rw [sum_insert his] at hl hu; by_cases hzero : ∑ j ∈ s, v j = 0
    · have hz := sum_eq_zero_iff_of_nonneg (f := v) (s := s) (by intros; omega) |>.mp hzero
      have hi : w = v i := by omega
      refine ⟨fun _ => 0, ?_, fun x hx => ⟨i, mem_insert_self _ _, by simp, by simpa using hx.trans_eq hi⟩, ?_⟩
      · intro j hj; dsimp only; rcases mem_insert.mp hj with rfl | h
        · omega
        · have := hz j h; omega
      · intro j hj k hk hne; dsimp only; rcases mem_insert.mp hj with rfl | h
        · have := hz k (mem_of_mem_insert_of_ne hk hne.symm); omega
        · have := hz j h; omega
    have hlt : (∑ j ∈ s, (v j - 1)) < ∑ j ∈ s, v j := by
      obtain ⟨j, hj, hv⟩ := not_forall₂.mp (mt sum_eq_zero hzero); exact sum_lt_sum (fun _ _ => Nat.sub_le _ _) ⟨j, hj, by omega⟩
    let q := min (v i) (w - 1 - ∑ j ∈ s, (v j - 1)); have hq : q ≤ v i ∧ v i - 1 ≤ q ∧ q ≤ w := by unfold q; omega
    obtain ⟨p, hp, hc, hd⟩ := ih (w - q) (by unfold q; omega) (by unfold q; omega)
    refine ⟨fun j => if j = i then 0 else q + p j, ?_, ?_, ?_⟩
    · intro j hj; dsimp only; split
      next h => subst j; omega
      next h => have := hp j (mem_of_mem_insert_of_ne hj h); omega
    · intro x hx; by_cases h : x < q
      · exact ⟨i, mem_insert_self _ _, by simp, by simp; omega⟩
      obtain ⟨j, hj, hjp, hjv⟩ := hc (x - q) (by omega)
      have hji : j ≠ i := by rintro rfl; contradiction
      refine ⟨j, mem_insert_of_mem hj, ?_, ?_⟩ <;> simp only [ite_eq_right hji] <;> omega
    · intro j hj k hk hne; by_cases hji : j = i
      · subst j; simp [hne.symm]; omega
      by_cases hki : k = i
      · subst k; simp [hji]; omega
      have := hd j (mem_of_mem_insert_of_ne hj hji) k (mem_of_mem_insert_of_ne hk hki) hne; simp only [ite_eq_right hji, ite_eq_right hki]; omega
private lemma binary_data (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j) (s : Finset (Fin r)) (hr : 1 < s.card) : ∃ (c : ℕ) (p : Fin r → ℕ), (∀ i ∈ s, p i ≤ d i) ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c < d i + d j) ∧
      (∀ x y : ℕ, x + y < c → ∀ i ∈ s, ∀ j ∈ s, p i ≤ x → d i - p i ≤ y → p j ≤ x → d j - p j ≤ y → i = j) ∧
      (∀ x y : ℕ, x + y = c → ∃ i ∈ s, p i ≤ x ∧ d i - p i ≤ y) := by
  have pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i + d j - 1 + 1 ≤ ∑ k ∈ s, (d i + d j - 1 + 1 - d k) := by
    intro i hi j hj hij; refine le_trans ?_ (sum_le_sum_of_subset (s := {i, j}) (t := s) (by intro l hl; simp only [mem_insert, mem_singleton] at hl; grind))
    rw [sum_pair hij]; have := hd i; have := hd j; omega
  have he : ∃ c : ℕ, c + 1 ≤ ∑ j ∈ s, (c + 1 - d j) := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hr; exact ⟨_, pair i hi j hj hij⟩
  let c := Nat.find he; let v := fun j => c + 1 - d j; have hl : ∑ j ∈ s, (v j - 1) < c + 1 := by
    have hh : (fun j => v j - 1) = (fun j => c - d j) := by funext j; unfold v; omega
    rw [hh]; by_cases hc : c = 0
    · simp [hc]
    have h := Nat.find_min he (show c - 1 < c by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at h; omega
  obtain ⟨p, hp, hc, hs⟩ := pack v s (c + 1) hl (Nat.find_spec he); refine ⟨c, p, ?_, ?_, ?_, ?_⟩
  · intro i hi; have h := hp i hi; unfold v at h; omega
  · intro i hi j hj hij; have h : c ≤ d i + d j - 1 := Nat.find_min' he (pair i hi j hj hij); have := hd i; omega
  · intro x y hxy i hi j hj hxi hyi hxj hyj; by_contra hne; have h := hs i hi j hj hne; unfold v at h; omega
  · intro x y hxy; obtain ⟨i, hi, hxi, hyi⟩ := hc x (by omega); unfold v at hyi
    exact ⟨i, hi, hxi, by omega⟩
private lemma binary_case (K : Type*) [Field K] (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j) (hr : 2 < r) : ∃ a : Fin r → Fin 2 →₀ ℕ, (∀ i, (a i).degree = d i) ∧ ∀ t, qHF
        (Ideal.span (Set.range (fun i => monomial (a i) (1 : K)))) t = truncCoeff 2 d t := by
  obtain ⟨c, p, hpd, hpair, hs, hc⟩ := binary_data d hd univ (by simp; omega)
  let a := fun i => Finsupp.equivFunOnFinite.symm ![p i, d i - p i]; have ha (i) : (a i).degree = d i := by
    simp [a, Finsupp.degree_eq_sum, Fin.sum_univ_two, Nat.add_sub_of_le (hpd i (mem_univ _))]
  have hdiv (i) (m : Fin 2 →₀ ℕ) : a i ≤ m ↔ p i ≤ m 0 ∧ d i - p i ≤ m 1 := by
    simp [a, Finsupp.le_def, Fin.forall_fin_two]
  refine ⟨a, ha, cutoff_case K a ha c ?_ ?_⟩
  · intro m hmc _; right; constructor
    · intro i j hij hijm; have h := hpair i (mem_univ _) j (mem_univ _) hij; have hh := Finsupp.degree_mono hijm; rw [map_add, ha, ha] at hh; omega
    intro hm i j hi hj; rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm; rw [hdiv] at hi hj; exact hs _ _ hm i (mem_univ _) j (mem_univ _) hi.1 hi.2 hj.1 hj.2
  · intro m hm; rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm; obtain ⟨i, _, hi⟩ := hc _ _ hm; exact ⟨i, (hdiv i m).mpr hi⟩
/-- A divisor in a coordinate unused by the other generators pairs off the subsets. -/
private lemma cancel_pure {a : Fin r → Fin n →₀ ℕ} {m : Fin n →₀ ℕ} (k : Fin r) (l : Fin n) (hk : a k ≤ m) (h0 : ∀ i, i ≠ k → a i l = 0) (hp : ∀ x, x ≠ l → a k x = 0) : weight a m = 0 := by
  unfold weight; let s := (univ : Finset (Fin r)).erase k; have e : (univ : Finset (Fin r)) = insert k s := (insert_erase (mem_univ _)).symm
  rw [e, sum_powerset_insert (show k ∉ s by simp [s]), ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_; have hkt : k ∉ t := fun h => (mem_erase.mp (mem_powerset.mp ht h)).1 rfl; have hiff : a k + ∑ j ∈ t, a j ≤ m ↔ ∑ j ∈ t, a j ≤ m := by
    refine ⟨fun h => le_trans (le_add_self) h, fun h x => ?_⟩; rw [Finsupp.add_apply]; by_cases hx : x = l
    · subst x; rw [Finsupp.finsetSum_apply, sum_eq_zero (fun j hj => h0 j (by grind)), add_zero]
      exact hk l
    · rw [hp x hx, zero_add]; exact h x
  rw [sum_insert hkt, card_insert_of_notMem hkt, if_congr hiff rfl rfl]; split <;> simp [pow_succ]
private lemma linear_case (K : Type*) [Field K] (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j) (hr : 3 < r) (k : Fin r) (hk : d k = 1) : realizes K 3 d := by
  let s := (univ : Finset (Fin r)).erase k; obtain ⟨c, p, hpd, hpair, hs, hc⟩ := binary_data d hd s (by
    simp [s, card_erase_of_mem]; omega)
  let a : Fin r → Fin 3 →₀ ℕ := fun i => if i = k then Finsupp.single 2 1 else Finsupp.equivFunOnFinite.symm ![p i, d i - p i, 0]; have ha (i) : (a i).degree = d i := by
    by_cases h : i = k
    · simp [a, h, hk]
    · have hpi := hpd i (by simp [s, h])
      simp [a, h, Finsupp.degree_eq_sum, Fin.sum_univ_three, Nat.add_sub_of_le hpi]
  have hdiv (i) (hi : i ∈ s) (m : Fin 3 →₀ ℕ) : a i ≤ m ↔ p i ≤ m 0 ∧ d i - p i ≤ m 1 := by
    simp [a, (mem_erase.mp hi).1, Finsupp.le_def, Fin.forall_fin_succ]
  have hz (m : Fin 3 →₀ ℕ) (hm : ¬ a k ≤ m) : m 2 = 0 := by
    simpa [a, Finsupp.single_le_iff] using hm
  have hin (m : Fin 3 →₀ ℕ) (hm : ¬ a k ≤ m) (i : Fin r) (hi : a i ≤ m) : i ∈ s := mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ _⟩
  refine ⟨fun j => monomial (a j) 1, fun j => isHomogeneous_monomial _ (ha j), cutoff_case K a ha c ?_ ?_⟩
  · intro m hmc _; by_cases hmk : a k ≤ m
    · left; apply cancel_pure k 2 hmk
      · intro i hi; simp [a, hi]
      · intro x hx; simp [a, Ne.symm hx]
    right; constructor
    · intro i j hij hm; have hi := hin m hmk i (le_trans le_self_add hm); have hj := hin m hmk j (le_trans le_add_self hm); have hh := Finsupp.degree_mono hm
      rw [map_add, ha, ha] at hh; exact (hpair i hi j hj hij).not_ge (hh.trans hmc)
    · intro hlt i j hi hj; have hi' := hin m hmk i hi; have hj' := hin m hmk j hj; rw [hdiv i hi'] at hi; rw [hdiv j hj'] at hj; rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, hz m hmk, add_zero] at hlt
      exact hs _ _ hlt i hi' j hj' hi.1 hi.2 hj.1 hj.2
  · intro m hm; by_cases hmk : a k ≤ m
    · exact ⟨k, hmk⟩
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, hz m hmk, add_zero] at hm; obtain ⟨i, hi, h⟩ := hc _ _ hm; exact ⟨i, (hdiv i hi m).mpr h⟩
private lemma rank_restrict {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W] (L : V →ₗ[K] W) (P : Submodule K V) [Module.Finite K P] :
    Module.finrank K (P.map L) + Module.finrank K ↥(P ⊓ LinearMap.ker L) = Module.finrank K P := by
  have h := (L.comp P.subtype).finrank_range_add_finrank_ker; rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, (Submodule.equivMapOfInjective P.subtype P.subtype_injective _).finrank_eq,
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h
private lemma slice_rank (K : Type*) [Field K] (n t : ℕ) : Module.finrank K (piece (Fin n) K t) = (n + t - 1).choose t := by
  have h : {d : Fin n →₀ ℕ | d.degree = t} = ↑(slice n t) := by ext; exact in_slice.symm
  rw [homogeneousSubmodule_eq_finsupp_supported, h, supported_rank]; simp [slice, card_finsuppAntidiag_nat_eq_choose]
private lemma triangle (u : ℕ) : (3 + u - 1).choose u = 2 * u + 1 + if 2 ≤ u then (3 + (u - 2) - 1).choose (u - 2) else 0 := by
  match u with
  | 0 | 1 => decide
  | u + 2 =>
    rw [ite_eq_left (by omega), Nat.add_sub_cancel]
    rw [show 3 + (u + 2) - 1 = u + 3 + 1 by omega,
      show 3 + u - 1 = u + 2 by omega, Nat.choose_succ_succ', Nat.choose_succ_succ' (u + 2) u]
    rw [Nat.choose_succ_self_right, Nat.choose_succ_self_right]; omega
/-- Exponent map for the parametrization of the conic by `(u², v², uv)`. -/
private noncomputable def ν : (Fin 3 →₀ ℕ) →+ (Fin 2 →₀ ℕ) where
  toFun m := Finsupp.equivFunOnFinite.symm ![2 * m 0 + m 2, 2 * m 1 + m 2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp <;> omega
private lemma ν_deg (m : Fin 3 →₀ ℕ) : (ν m).degree = 2 * m.degree := by
  simp [ν, Finsupp.degree_eq_sum, Fin.sum_univ_two, Fin.sum_univ_three]; omega
private lemma ν_onto (m : Fin 2 →₀ ℕ) (t : ℕ) (hm : m.degree = 2 * t) : ∃ a : Fin 3 →₀ ℕ, a.degree = t ∧ ν a = m := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm; refine ⟨Finsupp.equivFunOnFinite.symm ![m 0 / 2, m 1 / 2, m 0 % 2], ?_, ?_⟩
  · simp [Finsupp.degree_eq_sum, Fin.sum_univ_three]; omega
  · ext i
    fin_cases i <;> simp [ν] <;> omega
private noncomputable def φ (K : Type*) [Field K] : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
  AddMonoidAlgebra.mapDomainAlgHom K K ν
private lemma φ_mono (m : Fin 3 →₀ ℕ) (c : K) : φ K (monomial m c) = monomial (ν m) c :=
  AddMonoidAlgebra.mapDomain_single
private lemma φ_slice (K : Type*) [Field K] (t : ℕ) : (piece (Fin 3) K t).map (φ K).toLinearMap = piece (Fin 2) K (2 * t) := by
  simp only [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single, single_eq_monomial, Submodule.map_span, Set.image_image, AlgHom.toLinearMap_apply, φ_mono]; congr 1
  ext p; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨ν a, by rw [ν_deg, ha], rfl⟩
  · rintro ⟨m, hm, rfl⟩; obtain ⟨a, ha, rfl⟩ := ν_onto m t hm; exact ⟨a, ha, rfl⟩
private noncomputable def conic (K : Type*) [Field K] : MvPolynomial (Fin 3) K := monomial (Finsupp.equivFunOnFinite.symm ![1, 1, 0]) 1 - monomial (Finsupp.equivFunOnFinite.symm ![0, 0, 2]) 1
private lemma conic_degree (K : Type*) [Field K] : (conic K).IsHomogeneous 2 := by
  apply IsHomogeneous.sub <;> apply isHomogeneous_monomial <;>
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_three]
private lemma conic_ne (K : Type*) [Field K] : conic K ≠ 0 := by
  intro h; have hn : (![0, 0, 2] : Fin 3 → ℕ) ≠ ![1, 1, 0] := by
    intro he; simpa using congrFun he 0
  have hc := congrArg (fun f : MvPolynomial (Fin 3) K => f.coeff (Finsupp.equivFunOnFinite.symm ![1, 1, 0])) h; simp [conic, coeff_monomial, hn] at hc
private lemma conic_zero (K : Type*) [Field K] : φ K (conic K) = 0 := by
  rw [conic, map_sub, φ_mono, φ_mono, sub_eq_zero]; congr 1
private lemma binary_choose (u : ℕ) : (2 + u - 1).choose u = u + 1 := by
  rw [show 2 + u - 1 = u + 1 by omega, Nat.choose_succ_self_right]
private lemma conic_kernel (I : Ideal (MvPolynomial (Fin 3) K)) (hI : conic K ∈ I) (t : ℕ) : piece (Fin 3) K t ⊓ LinearMap.ker (φ K).toLinearMap ≤ I.restrictScalars K := by
  let P := piece (Fin 3) K t; let D := P ⊓ LinearMap.ker (φ K).toLinearMap; have hP : Module.Finite K P := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  have hD : Module.Finite K D := Submodule.finiteDimensional_of_le (show D ≤ P from inf_le_left); have hr := rank_restrict (φ K).toLinearMap P
  change Module.finrank K ((piece (Fin 3) K t).map (φ K).toLinearMap) + Module.finrank K D = Module.finrank K (piece (Fin 3) K t) at hr
  rw [φ_slice, slice_rank, slice_rank, binary_choose, triangle] at hr; by_cases ht : 2 ≤ t
  · rw [ite_eq_left ht] at hr; let L := LinearMap.mulLeft K (conic K); let Q := piece (Fin 3) K (t - 2); have he : Q.map L = D := by
      apply Submodule.eq_of_le_of_finrank_le
      · rintro _ ⟨x, hx, rfl⟩; change conic K * x ∈ P ∧ φ K (conic K * x) = 0; refine ⟨?_, by rw [map_mul, conic_zero, zero_mul]⟩
        have h := (conic_degree K).mul (show x.IsHomogeneous (t - 2) from hx); rw [Nat.add_sub_of_le ht] at h; exact h
      · have hin : Function.Injective L := mul_right_injective₀ (conic_ne K); rw [← (Submodule.equivMapOfInjective L hin Q).finrank_eq]; unfold Q; rw [slice_rank]; omega
    change D ≤ _; rw [← he]; rintro _ ⟨x, _, rfl⟩; exact Ideal.mul_mem_right _ _ hI
  · rw [ite_eq_right ht] at hr; have he : (⊥ : Submodule K (MvPolynomial (Fin 3) K)) = D := Submodule.eq_of_le_of_finrank_le bot_le (by omega)
    exact he.ge.trans bot_le
private lemma conic_hilbert (I : Ideal (MvPolynomial (Fin 3) K)) (hI : conic K ∈ I) (a : Fin r → Fin 2 →₀ ℕ) (b : Fin r → Fin 3 →₀ ℕ) (hab : ∀ i, ν (b i) = a i) (hb : ∀ i, monomial (b i) (1 : K) ∈ I)
    (hIJ : I ≤ Ideal.comap (φ K) (Ideal.span (Set.range fun i => monomial (a i) (1 : K))))
    (t : ℕ) : qHF I t = qHF (Ideal.span (Set.range fun i => monomial (a i) (1 : K))) (2 * t) := by
  let J := Ideal.span (Set.range fun i => monomial (a i) (1 : K)); let P := piece (Fin 3) K t; let Q := piece (Fin 2) K (2 * t); let U := I.restrictScalars K ⊓ P
  let V := J.restrictScalars K ⊓ Q; let L := (φ K).toLinearMap; have hmap : U.map L = V := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩; refine ⟨hIJ hp.1, ?_⟩; change L p ∈ piece (Fin 2) K (2 * t); rw [← φ_slice]; exact ⟨p, hp.2, rfl⟩
    have hv : V = AddMonoidAlgebra.supported K K
        {m : Fin 2 →₀ ℕ | m.degree = 2 * t ∧ ∃ i, a i ≤ m} := by
      unfold V Q; rw [homogeneousSubmodule_eq_finsupp_supported]; ext p; change p ∈ J ∧ (∀ m ∈ p.support, m.degree = 2 * t) ↔ ∀ m ∈ p.support, m.degree = 2 * t ∧ ∃ i, a i ≤ m
      have hr : Set.range (fun j => monomial (a j) (1 : K)) = (fun u => monomial u (1 : K)) '' Set.range a := Set.range_comp (fun u => monomial u (1 : K)) a
      simp only [J, hr, mem_ideal_span_monomial_image, Set.mem_range]; grind
    rw [hv, AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]; rintro _ ⟨m, ⟨hm, i, hi⟩, rfl⟩; obtain ⟨w, rfl⟩ := le_iff_exists_add.mp hi; rw [map_add, ← hab i, ν_deg] at hm
    obtain ⟨c, hc, rfl⟩ := ν_onto w (t - (b i).degree) (by omega)
    refine ⟨monomial (b i + c) 1, ⟨?_, isHomogeneous_monomial _ ?_⟩, ?_⟩
    · have h := Ideal.mul_mem_right (monomial c (1 : K)) I (hb i); simpa [monomial_mul_monomial] using h
    · rw [map_add, hc]; omega
    · change φ K (monomial (b i + c) (1 : K)) = monomial _ _; rw [φ_mono, map_add, hab]
  have hP : Module.Finite K P := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _); have hU : Module.Finite K U := Submodule.finiteDimensional_of_le (show U ≤ P from inf_le_right)
  have he : U ⊓ LinearMap.ker L = P ⊓ LinearMap.ker L := by
    rw [show U = I.restrictScalars K ⊓ P from rfl, inf_assoc, inf_eq_right.mpr (conic_kernel I hI t)]
  have h1 := rank_restrict L U; have h2 := rank_restrict L P; rw [hmap, he] at h1; rw [show P.map L = Q from φ_slice K t] at h2
  change Module.finrank K P - Module.finrank K U = Module.finrank K Q - Module.finrank K V; omega
private lemma quadratic_term (u t : ℕ) (z : ℤ) : (if u ≤ t then z * ((3 + (t - u) - 1).choose (t - u) : ℤ) else 0) + (if 2 + u ≤ t then z * (-1) * ((3 + (t - (2 + u)) - 1).choose (t - (2 + u)) : ℤ) else 0) =
    if 2 * u ≤ 2 * t then z * ((2 + (2 * t - 2 * u) - 1).choose (2 * t - 2 * u) : ℤ) else 0 := by
  rw [binary_choose, triangle, show 2 * t - 2 * u = 2 * (t - u) by omega,
    show t - (2 + u) = t - u - 2 by omega]
  by_cases hu : u ≤ t
  · rw [ite_eq_left hu, ite_eq_left (by omega : 2 * u ≤ 2 * t)]
    by_cases h : 2 + u ≤ t
    · rw [ite_eq_left h, ite_eq_left (by omega : 2 ≤ t - u)]
      push_cast; ring
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬ 2 ≤ t - u)]
      simp
  · rw [ite_eq_right hu, ite_eq_right (by omega : ¬ 2 + u ≤ t), ite_eq_right (by omega : ¬ 2 * u ≤ 2 * t)]
    simp
private lemma quadratic_raw (d : Fin (r + 1) → ℕ) (k : Fin (r + 1)) (hk : d k = 2) (t : ℕ) : rawCoeff 3 d t = rawCoeff 2 (fun i => 2 * d (k.succAbove i)) (2 * t) := by
  let e := k.succAboveEmb; have he (s : Finset (Fin r)) : k ∉ s.map e := by
    simp [e, Fin.succAbove_ne]
  unfold frobergRawCoeff; rw [Fin.univ_succAbove r k, cons_eq_insert, sum_powerset_insert (he univ), ← sum_add_distrib]; symm
  refine sum_bij (fun s _ => s.map e) (fun s _ => mem_powerset.mpr (map_subset_map.mpr (subset_univ s))) (fun _ _ _ _ h => Finset.map_injective e h) ?_ ?_
  · intro s hs; obtain ⟨u, hu, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hs); exact ⟨u, mem_powerset.mpr hu, rfl⟩
  · intro s _; rw [sum_insert (he s), card_insert_of_notMem (he s), hk, card_map, sum_map, pow_succ, ← Finset.mul_sum]; exact (quadratic_term (∑ i ∈ s, d (e i)) t ((-1) ^ s.card)).symm
private lemma two_extra {d : Fin r → ℕ} (hd : ∀ i, 2 ≤ d i) (u : ℕ) (hp : ∀ i j, i ≠ j → u < d i + d j) (i j k : Fin r) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (he : d i + d j = u + 2) (hk : d k ≤ u) :
    rawCoeff 2 d u ≤ 0 := by
  let μ := Finsupp.equivFunOnFinite.symm ![d i - 1, d j - 1]; have hm : μ.degree = u := by
    have := hd i; have := hd j; simp [μ, Finsupp.degree_eq_sum, Fin.sum_univ_two]; omega
  obtain ⟨b, hb, hbd⟩ := Finsupp.exists_le_degree_eq μ (d k) (hk.trans_eq hm.symm); let a : Fin r → Fin 2 →₀ ℕ := fun l =>
    if l = k then b else Finsupp.single (if l = j then 1 else 0) (d l)
  have ha (l) : (a l).degree = d l := by
    by_cases h : l = k <;> simp [a, h, hbd]
  rw [raw_weight a ha]; refine sum_nonpos fun m h => covered_weight ?_ ?_
  · rw [in_slice, Finsupp.degree_eq_sum, Fin.sum_univ_two] at h; by_cases hi : d i ≤ m 0
    · exact ⟨i, by simp [a, hki.symm, hij, Finsupp.single_le_iff, hi]⟩
    by_cases hj : d j ≤ m 1
    · exact ⟨j, by simp [a, hkj.symm, Finsupp.single_le_iff, hj]⟩
    have heq : μ = m := by ext l; fin_cases l <;> simp [μ] <;> omega
    exact ⟨k, by simpa [a, heq] using hb⟩
  · intro l y hly hle; have hh := Finsupp.degree_mono hle; rw [map_add, ha, ha, in_slice.mp h] at hh; exact (hp l y hly).not_ge hh
private lemma pair_bound {d : Fin r → ℕ} (hd : ∀ i, 2 ≤ d i) {u : ℕ} (h : ∀ t ≤ u, 0 < rawCoeff 2 d t) (i j : Fin r) (hij : i ≠ j) : u + 1 < d i + d j := by
  classical
  have ex : ∃ v : ℕ, ∃ x y, x ≠ y ∧ d x + d y = v := ⟨_, i, j, hij, rfl⟩; let v := Nat.find ex; have hmin (x y) (hxy : x ≠ y) : v ≤ d x + d y := Nat.find_min' ex ⟨x, y, hxy, rfl⟩
  obtain ⟨x, y, hxy, he⟩ := Nat.find_spec ex; change d x + d y = v at he; have := hd x; by_contra! hle; have := hmin i j hij; have hpos := h (v - 1) (by omega)
  let a : Fin r → Fin 2 →₀ ℕ := fun l => Finsupp.single (if l = y then 1 else 0) (d l); rw [raw_weight a (by simp [a])] at hpos; apply hpos.not_ge
  refine sum_nonpos fun m hm => covered_weight ?_ ?_
  · rw [in_slice, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm; by_cases hx : d x ≤ m 0
    · exact ⟨x, by simp [a, hxy, Finsupp.single_le_iff, hx]⟩
    · exact ⟨y, by simp [a, Finsupp.single_le_iff]; omega⟩
  · intro l k hlk hle'; have hh := Finsupp.degree_mono hle'; rw [map_add, in_slice.mp hm] at hh; simp only [a, Finsupp.degree_single] at hh; have := hmin l k hlk; omega
/-- Positivity at even degrees suffices for doubled binary degrees. At most one positive correction from a pair can occur at the next even degree. -/
private lemma odd_pos (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i) (u : ℕ) (h : ∀ t ≤ 2 * u, 0 < rawCoeff 2 (fun i => 2 * d i) t) (hn : 0 < rawCoeff 2 (fun i => 2 * d i) (2 * (u + 1))) :
    0 < rawCoeff 2 (fun i => 2 * d i) (2 * u + 1) := by
  let D := fun i => 2 * d i; have hD (i) : 2 ≤ D i := by unfold D; have := hd i; omega
  have hp := pair_bound hD h; let T := (univ : Finset (Fin r)).powerset; let E := fun s : Finset (Fin r) => 1 < s.card ∧ ∑ i ∈ s, d i = u + 1; have uniq (s t : Finset (Fin r)) (hs : E s) (ht : E t) : t ⊆ s := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hs.1; have hsum (b : Finset (Fin r)) (hb : E b) (l k) (hl : l ∈ b) (hk : k ∈ b) (hlk : l ≠ k) : d l + d k ≤ u + 1 := by
      rw [← hb.2, ← sum_pair (f := d) hlk]; exact sum_le_sum_of_subset (by intro x hx; simp only [mem_insert, mem_singleton] at hx; grind)
    have h1 := hsum s hs i j hi hj hij; have h2 := hp i j hij; intro k hk; by_contra hki; have hex : ∃ l ∈ t, k ≠ l := by
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp ht.1; grind
    obtain ⟨l, hl, hkl⟩ := hex; have h3 := hsum t ht k l hk hl hkl; have := hd l; apply (h _ le_rfl).not_ge; apply two_extra hD _ (fun x y hxy => lt_trans (by omega) (hp x y hxy)) i j k hij
      (by grind) (by grind) <;> unfold D at * <;> omega
  have hcard : (∑ s ∈ T, if E s then (1 : ℤ) else 0) ≤ 1 := by
    rw [sum_boole]; norm_cast; exact card_le_one.mpr fun s hs t ht => Subset.antisymm (uniq t s (mem_filter.mp ht).2 (mem_filter.mp hs).2) (uniq s t (mem_filter.mp hs).2 (mem_filter.mp ht).2)
  have hle : rawCoeff 2 D (2 * u) + rawCoeff 2 D (2 * (u + 1)) ≤ 2 * rawCoeff 2 D (2 * u + 1) + ∑ s ∈ T, if E s then (1 : ℤ) else 0 := by
    unfold frobergRawCoeff D T; rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]; refine sum_le_sum fun s _ => ?_; simp only [← Finset.mul_sum, binary_choose]; let v := ∑ j ∈ s, d j; by_cases hv : v ≤ u
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by split <;> simp))
      rw [ite_eq_left (show 2 * v ≤ 2 * u by omega), ite_eq_left (show 2 * v ≤ 2 * (u + 1) by omega), ite_eq_left (show 2 * v ≤ 2 * u + 1 by omega), ← mul_add, ← mul_assoc, mul_comm (2 : ℤ), mul_assoc]; congr 1; norm_cast
      omega
    · rw [ite_eq_right (show ¬ 2 * v ≤ 2 * u by omega), ite_eq_right (show ¬ 2 * v ≤ 2 * u + 1 by omega)]
      by_cases he : v = u + 1
      · change ∑ j ∈ s, d j = u + 1 at he; have h0 : s.card ≠ 0 := by intro hz; simp [card_eq_zero.mp hz] at he
        by_cases hc : 1 < s.card
        · simp [he, E, hc]; simpa [abs_pow] using le_abs_self ((-1 : ℤ) ^ s.card)
        · have h1 : s.card = 1 := by omega
          simp [he, E, h1]
      · rw [ite_eq_right (show ¬ 2 * v ≤ 2 * (u + 1) by omega)]
        simp only [zero_add, mul_zero]; split <;> simp
  have := h _ le_rfl; unfold D at hle; omega
private lemma quadratic_trunc (d : Fin (r + 1) → ℕ) (hd : ∀ i, 1 ≤ d i) (k : Fin (r + 1)) (hk : d k = 2) (t : ℕ) :
    truncCoeff 3 d t = truncCoeff 2 (fun i => 2 * d (k.succAbove i)) (2 * t) := by
  let e := fun i => d (k.succAbove i); let F := rawCoeff 2 (fun i => 2 * e i); have hiff : (∀ u ≤ t, 0 < F (2 * u)) ↔ (∀ v ≤ 2 * t, 0 < F v) := by
    refine ⟨fun h v hv => ?_, fun h u hu => h (2 * u) (by omega)⟩
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases he : v = 2 * (v / 2)
      · exact he.symm ▸ h (v / 2) (by omega)
      have ho : v = 2 * (v / 2) + 1 := by omega
      have h' := odd_pos e (fun i => hd _) (v / 2) (fun w hw => ih w (by omega) (by omega)) (h (v / 2 + 1) (by omega))
      change 0 < F (2 * (v / 2) + 1) at h'
      rwa [← ho] at h'
  unfold frobergTruncatedCoeff; simp_rw [quadratic_raw d k hk]; exact if_congr hiff rfl rfl
private lemma quadratic_case (K : Type*) [Field K] (d : Fin (r + 1) → ℕ) (hd : ∀ i, 1 ≤ d i) (hr : 2 < r) (k : Fin (r + 1)) (hk : d k = 2) : realizes K 3 d := by
  let e := fun i => d (k.succAbove i); obtain ⟨a, ha, hcount⟩ := binary_case K (fun i => 2 * e i) (by intro i; have : 1 ≤ e i := hd _; omega) hr
  choose b hb hab using fun i => ν_onto (a i) (e i) (ha i); let f : Fin (r + 1) → MvPolynomial (Fin 3) K := k.insertNth (conic K) (fun i => monomial (b i) 1); have hf : f k = conic K := by simp [f]
  have hf' (i) : f (k.succAbove i) = monomial (b i) 1 := by simp [f]
  refine ⟨f, ?_, fun t => ?_⟩
  · rw [Fin.forall_iff_succAbove k, hf, hk]; refine ⟨conic_degree K, fun i => ?_⟩; rw [hf']; exact isHomogeneous_monomial _ (hb i)
  rw [quadratic_trunc d hd k hk, ← hcount]; apply conic_hilbert (Ideal.span (Set.range f)) (Ideal.subset_span ⟨k, hf⟩) a b hab
  · exact fun i => Ideal.subset_span ⟨_, hf' i⟩
  · apply Ideal.span_le.mpr; rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, Ideal.mem_comap]; rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
    · rw [hf, conic_zero]; exact Ideal.zero_mem _
    · rw [hf', φ_mono, hab]; exact Ideal.subset_span ⟨i, rfl⟩
section Macaulay
open Module LinearMap Filter
private abbrev Poly (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
private abbrev H (K : Type*) [Field K] (n t : ℕ) := piece (Fin n) K t
private noncomputable abbrev Cft (K : Type*) [Field K] (n t u : ℕ) : Submodule K (Poly K n) := if u ≤ t then H K n (t - u) else ⊥
private abbrev Forms (K : Type*) [Field K] (n : ℕ) (d : Fin r → ℕ) := ∀ i, H K n (d i)
private abbrev Cof (K : Type*) [Field K] (n : ℕ) (d : Fin r → ℕ) (t : ℕ) := ∀ i, Cft K n t (d i)
private instance finiteH (K : Type*) [Field K] (n t : ℕ) : Module.Finite K (H K n t) := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
private instance finiteCft (K : Type*) [Field K] (n t u : ℕ) : Module.Finite K (Cft K n t u) := by
  by_cases h : u ≤ t
  · rw [Cft, ite_eq_left h]; infer_instance
  · rw [Cft, ite_eq_right h]; infer_instance
private lemma mulCft {t u : ℕ} {p q : Poly K n} (hp : p ∈ Cft K n t u) (hq : q.IsHomogeneous u) : (p * q).IsHomogeneous t := by
  unfold Cft at hp; split at hp
  next h => simpa only [Nat.sub_add_cancel h] using (show p.IsHomogeneous (t - u) from hp).mul hq
  next => rw [show p = 0 from hp, zero_mul]; exact isHomogeneous_zero _ _ _
private noncomputable def mac (K : Type*) [Field K] (n : ℕ) (d : Fin r → ℕ) (t : ℕ) : Forms K n d →ₗ[K] Cof K n d t →ₗ[K] H K n t where
  toFun f := {
    toFun := fun v => ⟨∑ i, (v i).val * (f i).val, IsHomogeneous.sum _ _ _ fun i _ =>
      mulCft (v i).property (f i).property⟩
    map_add' := by intros; apply Subtype.ext; simp [add_mul, sum_add_distrib]
    map_smul' := by intros; apply Subtype.ext; simp [Finset.smul_sum] }
  map_add' := by intros; apply LinearMap.ext; intro v; apply Subtype.ext; simp [mul_add, sum_add_distrib]
  map_smul' := by intros; apply LinearMap.ext; intro v; apply Subtype.ext; simp [Finset.smul_sum]
private lemma projectCft {t u : ℕ} (p : Poly K n) {q : Poly K n} (hq : q.IsHomogeneous u) : ∃ a ∈ Cft K n t u, homogeneousComponent t (p * q) = a * q := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm := isHomogeneous_monomial (σ := Fin n) c (show m.degree = m.degree from rfl); rw [homogeneousComponent_of_mem (hm.mul hq)]; split
    next h =>
      refine ⟨_, ?_, rfl⟩; rw [Cft, ite_eq_left (by omega : u ≤ t), show t - u = m.degree by omega]; exact hm
    next => exact ⟨0, Submodule.zero_mem _, (zero_mul _).symm⟩
  | add p p' hp hp' =>
    obtain ⟨a, ha, ea⟩ := hp; obtain ⟨b, hb, eb⟩ := hp'; exact ⟨a+b, Submodule.add_mem _ ha hb, by rw [add_mul, map_add, ea, eb, add_mul]⟩
private lemma mac_rank {d : Fin r → ℕ} (f : Forms K n d) (t : ℕ) : hilbertFunction (Ideal.span (Set.range fun i => (f i).val)) t = finrank K ↥(LinearMap.range (mac K n d t f)) := by
  let P := LinearMap.range (mac K n d t f); rw [(Submodule.equivMapOfInjective (H K n t).subtype (H K n t).subtype_injective P).finrank_eq]
  have he : Submodule.restrictScalars K (Ideal.span (Set.range fun i => (f i).val)) ⊓ H K n t = P.map (H K n t).subtype := by
    ext p; change (p ∈ Ideal.span (Set.range fun i => (f i).val) ∧ p ∈ H K n t) ↔ p ∈ P.map (H K n t).subtype; rw [Ideal.mem_span_range_iff_exists_fun]; constructor
    · rintro ⟨⟨v, rfl⟩, hp⟩; choose a ha he using fun i => projectCft (t := t) (v i) (show (f i).val.IsHomogeneous (d i) from (f i).property); let w : Cof K n d t := fun i => ⟨a i, ha i⟩; refine ⟨_, ⟨w, rfl⟩, ?_⟩
      have hh := homogeneousComponent_of_mem (m := t) hp; rw [map_sum, ite_eq_left rfl] at hh; simp_rw [he] at hh; exact hh
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨⟨fun i => (v i).val, rfl⟩, (mac K n d t f v).property⟩
  unfold hilbertFunction; rw [he]
private lemma preserve {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W] [FiniteDimensional K W] (A B : V →ₗ[K] W) :
    ∀ᶠ s : K in cofinite, finrank K (LinearMap.range A) ≤ finrank K (LinearMap.range (s • A + B)) ∧ finrank K (LinearMap.range B) ≤ finrank K (LinearMap.range (s • A + B)) := by
  have h := (inv_injective (G := K)).tendsto_cofinite.eventually (pencil B A); filter_upwards [pencil A B, h, eventually_cofinite_ne 0] with s hs ht hn; refine ⟨(Submodule.finrank_mono le_sup_left).trans hs, ?_⟩
  have e : s • A + B = s • (s⁻¹ • B + A) := by rw [smul_add, smul_inv_smul₀ hn, add_comm]
  rw [e, LinearMap.range_smul _ _ hn]; exact (Submodule.finrank_mono le_sup_left).trans ht
private lemma simultaneous [Infinite K] {d : Fin r → ℕ} (s : Finset ℕ) : ∃ f : Forms K n d, ∀ t ∈ s, ∀ g : Forms K n d,
      finrank K (LinearMap.range (mac K n d t g)) ≤ finrank K (LinearMap.range (mac K n d t f)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f, hf⟩ := ih; let R (t) (x : Forms K n d) := finrank K (LinearMap.range (mac K n d t x)); let b := finrank K (H K n i); let S := (Finset.range (b+1)).filter fun m => ∃ x, R i x = m
    have mem (x) : R i x ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)), x, rfl⟩; have hS : S.Nonempty := ⟨_, mem f⟩; obtain ⟨g, hg⟩ := (mem_filter.mp (S.max'_mem hS)).2
    have hh : ∀ᶠ a : K in cofinite, ∀ t ∈ insert i s, R t f ≤ R t (a • f + g) ∧ R t g ≤ R t (a • f + g) := by
      apply (eventually_all_finite (insert i s).finite_toSet).mpr; intro t _; filter_upwards [preserve (mac K n d t f) (mac K n d t g)] with a ha; unfold R; rw [map_add, map_smul]; exact ha
    obtain ⟨a, ha⟩ := hh.exists; refine ⟨a • f + g, fun t ht u => ?_⟩; rcases mem_insert.mp ht with rfl | h
    · exact ((Finset.le_max' S _ (mem u)).trans_eq hg.symm).trans (ha t ht).2
    · exact (hf t h u).trans (ha t ht).1
end Macaulay
section Ranks
open Module LinearMap
private lemma zero_iff (I : Ideal (Poly K n)) (t : ℕ) : qHF I t = 0 ↔ H K n t ≤ I.restrictScalars K := by
  let P := H K n t; have h : Module.Finite K ↥(I.restrictScalars K ⊓ P) := Submodule.finiteDimensional_of_le (show I.restrictScalars K ⊓ P ≤ P from inf_le_right)
  change finrank K P - finrank K ↥(I.restrictScalars K ⊓ P) = 0 ↔ _; rw [tsub_eq_zero_iff_le]; exact ⟨fun hle => (Submodule.eq_of_le_of_finrank_le inf_le_right hle).ge.trans inf_le_left,
    fun hle => Submodule.finrank_mono (le_inf hle le_rfl)⟩
private lemma zero_up (I : Ideal (Poly K n)) {u t : ℕ} (h : qHF I u = 0) (hu : u ≤ t) : qHF I t = 0 := by
  rw [zero_iff] at *; rw [H, homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩
  obtain ⟨a, hal, ha⟩ := Finsupp.exists_le_degree_eq m u (hu.trans_eq (show m.degree = t from hm).symm); obtain ⟨b, rfl⟩ := le_iff_exists_add.mp hal; change monomial (a + b) (1 : K) ∈ I
  simpa [monomial_mul_monomial] using Ideal.mul_mem_right (monomial b (1 : K)) I (h (isHomogeneous_monomial 1 ha))
private lemma raw_no_pair (K : Type*) [Field K] (n : ℕ) {d : Fin r → ℕ} {t : ℕ} (hp : ∀ i j, i ≠ j → t < d i + d j) : rawCoeff n d t = (finrank K (H K n t) : ℤ) - finrank K (Cof K n d t) := by
  let B (u : ℕ) : ℤ := if u ≤ t then ((n + (t-u) - 1).choose (t-u) : ℤ) else 0; have hD : (finrank K (Cof K n d t) : ℤ) = ∑ i, B (d i) := by
    unfold Cof; rw [finrank_pi_fintype, Nat.cast_sum]; refine sum_congr rfl fun i _ => ?_; by_cases h : d i ≤ t
    · unfold B; rw [Cft, ite_eq_left h, H, slice_rank, ite_eq_left h]
    · unfold B; rw [Cft, ite_eq_right h, ite_eq_right h]; simp
  rw [hD, H, slice_rank]; let U := (univ : Finset (Fin r)).powerset; have hu : (∅ : Finset (Fin r)) ∈ U := mem_powerset.mpr (empty_subset _); unfold frobergRawCoeff; rw [← add_sum_erase _ _ hu]
  simp only [sum_empty, Nat.zero_le, ite_true, tsub_zero, card_empty, pow_zero, one_mul]; rw [sub_eq_add_neg, ← sum_neg_distrib]; congr 1; let sgl : Fin r → Finset (Fin r) := fun i => {i}
  have hs : univ.image sgl ⊆ U.erase ∅ := by
    intro s h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; simp [sgl, U]
  rw [← sum_subset hs]
  · rw [sum_image (by intro i _ j _; simp [sgl])]
    refine sum_congr rfl fun i _ => ?_; simp [sgl, B]; split <;> simp
  intro s hs hnot; have hc : 1 < s.card := by
    have h0 := (mem_erase.mp hs).1; by_contra! h; obtain ⟨i, rfl⟩ := card_eq_one.mp (show s.card = 1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0); omega); exact hnot (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hc; have h : d i + d j ≤ ∑ k ∈ s, d k := by
    rw [← sum_pair (f := d) hij]; exact sum_le_sum_of_subset (by intro l hl; simp only [mem_insert, mem_singleton] at hl; grind)
  exact ite_eq_right ((hp i j hij).trans_le h).not_ge
end Ranks
section Reduction
open Module LinearMap
private def hasRank (K : Type*) [Field K] (n : ℕ) (d : Fin r → ℕ) (t : ℕ) : Prop := ∃ f : Forms K n d, Function.Injective (mac K n d t f) ∨ Function.Surjective (mac K n d t f)
private lemma rank_until [Infinite K] {d : Fin r → ℕ} (T : ℕ) (hp : ∀ i j, i ≠ j → T < d i + d j) (hz : rawCoeff n d T ≤ 0) (h : ∀ t ≤ T, hasRank K n d t) : realizes K n d := by
  obtain ⟨f, hf⟩ := simultaneous (K := K) (n := n) (d := d) (Finset.range (T+1)); let I := Ideal.span (Set.range fun i => (f i).val)
  have e (t) (ht : t ≤ T) : qHF I t = (rawCoeff n d t).toNat := by
    rw [raw_no_pair K n fun i j h => ht.trans_lt (hp i j h)]; obtain ⟨g, hg⟩ := h t ht; have hfg := hf t (mem_range.mpr (by omega)) g
    have hg' := (mac K n d t g).finrank_range_le; have hf' := (mac K n d t f).finrank_range_le; have hF := Submodule.finrank_le (LinearMap.range (mac K n d t f)); unfold I quotientHilbertFunction; rw [mac_rank]
    rcases hg with hi | hs
    · rw [LinearMap.finrank_range_of_inj hi] at hfg; unfold H at *; omega
    · rw [range_eq_top.mpr hs, finrank_top] at hfg hg'; unfold H at *; omega
  refine ⟨fun i => (f i).val, fun i => (f i).property, fun t => ?_⟩; change qHF I t = _; unfold frobergTruncatedCoeff; split
  next ht => exact e t (by by_contra! hn; exact (ht T hn.le).not_ge hz)
  next ht =>
    push Not at ht; obtain ⟨u, hu, hv⟩ := ht; rcases le_total u T with h | h
    · exact zero_up I (by rw [e u h]; omega) hu
    · exact zero_up I (by rw [e T le_rfl]; omega) (h.trans hu)
end Reduction
section LinearRelations
open Module LinearMap
private noncomputable def linearPart (I : Ideal (Poly K 3)) (c : ℕ) : Submodule K (H K 3 1) where
  carrier := {l | ∀ p ∈ H K 3 c, l.val * p ∈ I}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy p hp; simpa [add_mul] using I.add_mem (hx p hp) (hy p hp)
  smul_mem' := by
    intro a x hx p hp; change (a • x.val) * p ∈ I; rw [smul_mul_assoc]; exact (I.restrictScalars K).smul_mem _ (hx p hp)
private lemma reduce_point (I : Ideal (Poly K 3)) (c : ℕ) (z : Poly K 3) (hz : z ∈ H K 3 1) (a : Fin 3 → K) (ha : ∀ i, ∀ p ∈ H K 3 c, (X i - a i • z) * p ∈ I) :
    ∀ p ∈ H K 3 (c+1), p - aeval a p • z ^ (c+1) ∈ I := by
  have hm (m : Fin 3 →₀ ℕ) (h : m.degree ≤ c+1) : monomial m 1 * z ^ (c+1-m.degree) - aeval a (monomial m (1 : K)) • z ^ (c+1) ∈ I := by
    induction e : m.degree generalizing m with
    | zero =>
      have he := (Finsupp.degree_eq_zero_iff m).mp e; simp [he, monomial_zero']
    | succ d ih =>
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (show m ≠ 0 by intro e'; simp [e'] at e)
      have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)); obtain ⟨b, rfl⟩ := le_iff_exists_add.mp hle
      rw [map_add, Finsupp.degree_single] at e h; have eb : b.degree = d := by omega
      have hb := ih b (by omega) eb
      have hq : monomial b (1 : K) * z ^ (c-d) ∈ H K 3 c := by
        have hz' := (show z.IsHomogeneous 1 from hz).pow (c-d); have hm := (isHomogeneous_monomial (1 : K) eb).mul hz'; rw [one_mul, Nat.add_sub_of_le (by omega : d ≤ c)] at hm; exact hm
      have hv := I.add_mem (ha i _ hq) ((I.restrictScalars K).smul_mem (a i) hb); have hx : monomial (Finsupp.single i 1 + b) (1 : K) = X i * monomial b 1 := by
        rw [show (X i : Poly K 3) = monomial (Finsupp.single i 1) 1 from rfl, monomial_mul_monomial, one_mul]
      rw [hx, map_mul, aeval_X, show c+1-(d+1) = c-d by omega]
      rw [show c+1-d = c-d+1 by omega, pow_succ z (c-d), smul_sub, smul_smul, sub_mul, smul_mul_assoc, mul_comm z (monomial b _ * _), ← mul_assoc, ← mul_assoc, sub_add_sub_cancel] at hv; exact hv
  let L : Poly K 3 →ₗ[K] Poly K 3 := LinearMap.id - (aeval a).toLinearMap.smulRight (z ^ (c+1)); change H K 3 (c+1) ≤ (I.restrictScalars K).comap L
  rw [H, homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]; rintro _ ⟨m, hm', rfl⟩; change m.degree = c+1 at hm'; have h := hm m hm'.le
  rw [hm', tsub_self, pow_zero, mul_one] at h; exact h
private lemma point_obstruction (I : Ideal (Poly K 3)) (c : ℕ) (hbase : ∀ a : Fin 3 → K, (∀ p ∈ H K 3 (c+1), p ∈ I → aeval a p = 0) → ∀ i, a i = 0) (hproper : ¬ H K 3 (c+1) ≤ I.restrictScalars K) :
    finrank K (linearPart I c) ≤ 1 := by
  by_contra! h; let W := linearPart I c; have hdim : finrank K ((H K 3 1) ⧸ W) ≤ 1 := by
    have hh := W.finrank_quotient_add_finrank; have hr : finrank K (H K 3 1) = 3 := slice_rank K 3 1; rw [hr] at hh; change _ + finrank K (linearPart I c) = 3 at hh; omega
  obtain ⟨q, hq⟩ := finrank_le_one_iff.mp hdim; obtain ⟨z, rfl⟩ := W.mkQ_surjective q; choose a ha using fun i => hq (W.mkQ ⟨X i, isHomogeneous_X K i⟩); have he := reduce_point I c z z.property a (by
    intro i; have hmem : (⟨X i, isHomogeneous_X K i⟩ : H K 3 1) - a i • z ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, ha, sub_self]
    exact hmem)
  have hn : z.val ^ (c+1) ∉ I := by
    intro hz; apply hproper; intro p hp; exact sub_add_cancel p (aeval a p • z.val ^ (c+1)) ▸ I.add_mem (he p hp) ((I.restrictScalars K).smul_mem _ hz)
  have hzero := hbase a fun p hp hi => by
    by_contra hh; apply hn; have hsub := I.sub_mem hi (he p hp); rw [sub_sub_cancel] at hsub; change z.val ^ (c+1) ∈ I.restrictScalars K
    simpa only [inv_smul_smul₀ hh] using (I.restrictScalars K).smul_mem (aeval a p)⁻¹ hsub
  apply hproper; rw [H, homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩; change m.degree = c+1 at hm
  have hh := he _ (isHomogeneous_monomial 1 hm); have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro e; simp [e] at hm)
  obtain ⟨i, hi⟩ := hne; have hz : aeval a (monomial m (1 : K)) = 0 := by
    rw [aeval_monomial, Finsupp.prod, prod_eq_zero hi (by rw [hzero, zero_pow (Finsupp.mem_support_iff.mp hi)]), mul_zero]
  rw [hz, zero_smul, sub_zero] at hh; exact hh
end LinearRelations
section Variation
open Module LinearMap
private noncomputable def generated {d : Fin r → ℕ} (f : Forms K n d) := Ideal.span (Set.range fun i => (f i).val)
private def best {d : Fin r → ℕ} (f : Forms K n d) (t : ℕ) : Prop := ∀ g : Forms K n d, finrank K (LinearMap.range (mac K n d t g)) ≤ finrank K (LinearMap.range (mac K n d t f))
private lemma variation [Infinite K] {d : Fin r → ℕ} {t : ℕ} {f : Forms K n d} (hf : best f t) (v : Cof K n d t) (hv : mac K n d t f v = 0) (i : Fin r)
    (p : Poly K n) (hp : p ∈ H K n (d i)) : (v i).val * p ∈ generated f := by
  let g : Forms K n d := Pi.single i ⟨p, hp⟩; have he : (mac K n d t g v).val = (v i).val * p := by
    change (∑ j, (v j).val * (g j).val) = _; rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [g]
    · intro j _ hj; simp [g, hj]
  have opt (s : K) : finrank K (LinearMap.range (s • mac K n d t f + mac K n d t g)) ≤ finrank K (LinearMap.range (mac K n d t f)) := by
    have h := hf (s • f + g); rw [map_add, map_smul] at h; exact h
  have hi := tangent _ _ opt (show mac K n d t g v ∈ (ker (mac K n d t f)).map (mac K n d t g) from ⟨v, hv, rfl⟩); obtain ⟨w, hw⟩ := hi
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun j => (w j).val, (congrArg Subtype.val hw).trans he⟩
private lemma proper {d : Fin r → ℕ} {t : ℕ} {f : Forms K n d} (h : ¬ Function.Surjective (mac K n d t f)) : ¬ H K n t ≤ (generated f).restrictScalars K := by
  intro hh; have he := (zero_iff _ _).mpr hh; unfold generated quotientHilbertFunction at he; rw [mac_rank, tsub_eq_zero_iff_le] at he
  exact h (range_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top (by simpa using he)))
private lemma getCft {t u : ℕ} {p : Poly K n} (hp : p ∈ Cft K n t u) : (u ≤ t → p ∈ H K n (t-u)) ∧ (¬ u ≤ t → p = 0) := by
  constructor
  · intro h; rw [Cft, ite_eq_left h] at hp; exact hp
  · intro h; rw [Cft, ite_eq_right h] at hp; exact hp
private lemma no_constant [Infinite K] {d : Fin r → ℕ} {t : ℕ} {f : Forms K n d} (hf : best f t) (hs : ¬ Function.Surjective (mac K n d t f)) (v : Cof K n d t)
    (hv : mac K n d t f v = 0) (i : Fin r) (hi : t ≤ d i) : (v i).val = 0 := by
  have h : (v i).val ∈ Cft K n t (d i) := (v i).property; by_cases he : d i ≤ t
  · have h := (getCft h).1 he; rw [tsub_eq_zero_of_le hi] at h; obtain ⟨b, hb⟩ := (finrank_le_one_iff.mp (show finrank K (H K n 0) ≤ 1 by unfold H; rw [slice_rank]; simp))
    obtain ⟨a, ha⟩ := hb ⟨1, isHomogeneous_one _ _⟩; obtain ⟨e, he'⟩ := hb ⟨(v i).val, h⟩; have heq : a • b.val = 1 := congrArg Subtype.val ha; have heq' : e • b.val = (v i).val := congrArg Subtype.val he'
    by_contra hn; apply proper hs; have hen : e ≠ 0 := by intro hh; rw [hh, zero_smul] at heq'; exact hn heq'.symm
    intro p hp; have hp' : p ∈ H K n (d i) := by rw [le_antisymm he hi]; exact hp
    have hm := variation hf v hv i p hp'; rw [← heq', smul_mul_assoc] at hm; have hx := (generated f).restrictScalars K |>.smul_mem (e⁻¹) hm; rw [inv_smul_smul₀ hen] at hx
    have hh := (generated f).restrictScalars K |>.smul_mem a hx; rw [← smul_mul_assoc, heq, one_mul] at hh; exact hh
  · exact (getCft h).2 he
private lemma first_degree [Infinite K] {d : Fin r → ℕ} {t : ℕ} {f : Forms K n d} (hf : best f t) (hd : ∀ i, t ≤ d i) (hs : ¬ Function.Surjective (mac K n d t f)) : Function.Injective (mac K n d t f) := by
  rw [← ker_eq_bot, ker_eq_bot']; intro v hv; funext i; exact Subtype.ext (no_constant hf hs v hv i (hd i))
end Variation
section FirstStep
open Module LinearMap
private lemma small_line {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V) (hw : finrank K W ≤ 1) : ∃ l : V, ∀ v ∈ W, ∃ e : K, e • l = v := by
  obtain ⟨l, hl⟩ := finrank_le_one_iff.mp hw; refine ⟨l.val, fun v hv => ?_⟩; obtain ⟨e, he⟩ := hl ⟨v, hv⟩; exact ⟨e, congrArg Subtype.val he⟩
set_option maxHeartbeats 800000 in
private lemma next_degree [Infinite K] {d : Fin r → ℕ} {c : ℕ} {f : Forms K 3 d} (hf : best f (c+1)) (hf' : best f c) (hd : ∀ i, c ≤ d i)
    (hbase : ∀ a : Fin 3 → K, (∀ p ∈ H K 3 (c+1), p ∈ generated f → aeval a p = 0) → ∀ i, a i = 0)
    (hs : ¬ Function.Surjective (mac K 3 d (c+1) f)) :
    Function.Injective (mac K 3 d (c+1) f) := by
  have hi := first_degree hf' hd (by
    intro h; apply proper hs; apply (zero_iff _ _).mp; apply zero_up _ (u := c) _ (by omega)
    unfold quotientHilbertFunction generated; rw [mac_rank, range_eq_top.mpr h, finrank_top]; exact Nat.sub_self _)
  let W := linearPart (generated f) c; obtain ⟨l, hl⟩ := small_line W (point_obstruction (generated f) c hbase (proper (f := f) hs)); rw [← ker_eq_bot, ker_eq_bot']; intro v hv
  have hrep (i) : ∃ e : K, (d i ≠ c → e = 0) ∧ e • l.val = (v i).val := by
    by_cases he : d i = c
    · have hm : (v i).val ∈ H K 3 1 := by
        have hh : (v i).val ∈ Cft K 3 (c+1) (d i) := (v i).property; have hh := (getCft hh).1 (by omega); rw [show c+1-d i = 1 by omega] at hh
        exact hh
      have hw : (⟨(v i).val, hm⟩ : H K 3 1) ∈ W := fun p hp => variation hf v hv i p (by rw [he]; exact hp)
      obtain ⟨e, he'⟩ := hl _ hw; exact ⟨e, fun h => (h he).elim, congrArg Subtype.val he'⟩
    · exact ⟨0, fun _ => rfl, by rw [zero_smul, no_constant hf hs v hv i (by have := hd i; omega)]⟩
  choose e he he' using hrep; by_cases hl0 : l.val = 0
  · funext i; apply Subtype.ext; rw [← he', hl0, smul_zero]; rfl
  have hu (i) : C (e i) ∈ Cft K 3 c (d i) := by
    by_cases h : d i = c
    · rw [Cft, h, ite_eq_left le_rfl, tsub_self]; exact isHomogeneous_C _ _
    · rw [he i h, map_zero]; exact Submodule.zero_mem _
  let u : Cof K 3 d c := fun i => ⟨C (e i), hu i⟩; have heq : mac K 3 d c f u = 0 := by
    apply Subtype.ext; change (∑ i, C (e i) * (f i).val) = 0; apply mul_left_cancel₀ hl0; rw [mul_zero, Finset.mul_sum]; have hh : (∑ i, (v i).val * (f i).val) = 0 := congrArg Subtype.val hv
    simpa only [← he', C_mul', mul_smul_comm, smul_mul_assoc] using hh
  have hu0 := hi (heq.trans (map_zero _).symm); funext i; apply Subtype.ext; rw [← he', ← C_mul']; have h : C (e i) = (0 : Poly K 3) := congrArg Subtype.val (congrFun hu0 i); rw [h, zero_mul]; rfl
end FirstStep
section BaseLocus
open Module LinearMap Filter
private noncomputable def active (K : Type*) [Field K] (n : ℕ) (d : Fin r → ℕ) (t : ℕ) : Forms K n d →ₗ[K] Forms K n d where
  toFun f i := if d i ≤ t then f i else 0
  map_add' := by intro f g; funext i; by_cases h : d i ≤ t <;> simp [h]
  map_smul' := by intro a f; funext i; by_cases h : d i ≤ t <;> simp [h]
private lemma base_witness (K : Type*) [Field K] {d : Fin r → ℕ} {t : ℕ} (h : 3 ≤ #{i | d i ≤ t}) : ∃ g : Forms K 3 d, qHF (generated (active K 3 d t g)) (3*t) = 0 := by
  classical
  let s := univ.filter (fun i => d i ≤ t); obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin 3) ≤ Fintype.card ↥s by rw [Fintype.card_fin, Fintype.card_coe]; exact h)
  let j : Fin r → Fin 3 := Function.invFun (fun i => (e i).val); have hj (i) : j (e i).val = i := Function.leftInverse_invFun
    (show Function.Injective (fun i => (e i).val) from fun _ _ h => e.injective (Subtype.ext h)) i
  let g : Forms K 3 d := fun l => ⟨monomial (Finsupp.single (j l) (d l)) 1, isHomogeneous_monomial _ (by simp)⟩
  refine ⟨g, (zero_iff _ _).mpr ?_⟩; rw [H, homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩; have hex : ∃ i, t ≤ m i := by
    by_contra! hl; change m.degree = 3*t at hm; rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hm; have := hl 0; have := hl 1; have := hl 2; omega
  obtain ⟨i, hi⟩ := hex; have he := (mem_filter.mp (e i).property).2; have hle : Finsupp.single i (d (e i).val) ≤ m := Finsupp.single_le_iff.mpr (he.trans hi); obtain ⟨b, rfl⟩ := le_iff_exists_add.mp hle
  let I := generated (active K 3 d t g); have hgen : monomial (Finsupp.single i (d (e i).val)) (1 : K) ∈ I := Ideal.subset_span ⟨(e i).val, by simp [active, he, g, hj]⟩
  change monomial _ (1 : K) ∈ I; simpa [monomial_mul_monomial] using Ideal.mul_mem_right (monomial b (1 : K)) I hgen
private lemma no_base {d : Fin r → ℕ} {t : ℕ} (f : Forms K 3 d) (h : qHF (generated (active K 3 d t f)) (3*t) = 0)
    (a : Fin 3 → K) (ha : ∀ p ∈ H K 3 t, p ∈ generated f → aeval a p = 0) (i : Fin 3) : a i = 0 := by
  by_contra hn; have hm : (X i : Poly K 3) ^ (3*t) ∈ generated (active K 3 d t f) := (zero_iff _ _).mp h (by have hx := (isHomogeneous_X K i).pow (3*t); rw [one_mul] at hx; exact hx)
  obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm; have he (j) : aeval a (active K 3 d t f j).val = 0 := by
    by_cases hj : d j ≤ t
    · have hh := ((isHomogeneous_X K i).pow (t - d j)).mul (show (f j).val.IsHomogeneous (d j) from (f j).property); rw [one_mul, Nat.sub_add_cancel hj] at hh
      have hz := ha _ hh (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)); rw [map_mul, map_pow, aeval_X] at hz; simpa [active, hj] using (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn)
    · simp [active, hj]
  have hh := congrArg (aeval a) hv; simp only [map_sum, map_mul, he, mul_zero, sum_const_zero, map_pow, aeval_X] at hh; exact pow_ne_zero (3*t) hn hh.symm
end BaseLocus
section ManyForms
open Module LinearMap Filter
private lemma one_step (K : Type*) [Field K] [Infinite K] {d : Fin r → ℕ} {c : ℕ} (hd : ∀ i, c ≤ d i) (h : 3 ≤ #{i | d i ≤ c+1}) : hasRank K 3 d (c+1) := by
  obtain ⟨f, hf⟩ := simultaneous (K := K) (n := 3) (d := d) {c, c+1}; obtain ⟨g, hg⟩ := base_witness K h; let D := active K 3 d (c+1); let b := 3*(c+1); let M := mac K 3 d
  obtain ⟨a, ha, ha', hb⟩ := ((preserve (M c f) (M c g)).and ((preserve (M (c+1) f) (M (c+1) g)).and (preserve (M b (D f)) (M b (D g))))).exists; let w := a • f + g
  have hw : qHF (generated (D w)) b = 0 := by
    unfold generated quotientHilbertFunction at hg ⊢; rw [mac_rank, tsub_eq_zero_iff_le] at hg ⊢; unfold w; rw [map_add, map_smul, map_add, map_smul]; exact hg.trans hb.2
  have hw1 : best w c := by
    intro y; unfold w; rw [map_add, map_smul]; exact (hf c (by simp) y).trans ha.1
  have hw2 : best w (c+1) := by
    intro y; unfold w; rw [map_add, map_smul]; exact (hf (c+1) (by simp) y).trans ha'.1
  exact ⟨w, or_iff_not_imp_right.mpr (next_degree hw2 hw1 hd (no_base w hw))⟩
private lemma cubic_cover (K : Type*) [Field K] {d : Fin r → ℕ} (h : 4 ≤ #{i | d i = 3}) : ∃ f : Forms K 3 d, qHF (generated f) 5 = 0 := by
  classical
  let U := univ.filter fun i => d i = 3; obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin 4) ≤ Fintype.card ↥U by rw [Fintype.card_fin, Fintype.card_coe]; exact h)
  let j : Fin r → Fin 4 := Function.invFun (fun i => (e i).val); have hj (i) : j (e i).val = i := Function.leftInverse_invFun
    (show Function.Injective (fun i => (e i).val) from fun _ _ h => e.injective (Subtype.ext h)) i
  let b : Fin 4 → Fin 3 →₀ ℕ := fun i => Finsupp.equivFunOnFinite.symm (![![3,0,0], ![0,3,0], ![0,0,3], ![1,1,1]] i); let a := fun i => if d i = 3 then b (j i) else Finsupp.single (0 : Fin 3) (d i)
  have ha (i) : (a i).degree = d i := by
    unfold a; split
    next h => rw [h]; generalize j i = k; fin_cases k <;> simp [b, Finsupp.degree_eq_sum, Fin.sum_univ_three]
    next => simp
  refine ⟨fun i => ⟨monomial (a i) 1, isHomogeneous_monomial _ (ha i)⟩, ?_⟩; unfold generated; dsimp only; rw [monomial_count, card_eq_zero, standard, filter_eq_empty_iff]
  intro m hm; rw [in_slice, Finsupp.degree_eq_sum, Fin.sum_univ_three] at hm; rw [no_div, not_not]; have hb : b 0 ≤ m ∨ b 1 ≤ m ∨ b 2 ≤ m ∨ b 3 ≤ m := by
    simp [b, Finsupp.le_def, Fin.forall_fin_succ]; omega
  have he (i) (hi : b i ≤ m) : ∃ k, a k ≤ m := ⟨(e i).val, by simpa [a, (mem_filter.mp (e i).property).2, hj] using hi⟩; rcases hb with h | h | h | h <;> exact he _ h
private theorem many_forms (K : Type*) [Field K] [Infinite K] {d : Fin r → ℕ} {c : ℕ} (hc : 2 ≤ c) (hd : ∀ i, c ≤ d i) (h : 3 ≤ #{i | d i ≤ c+1})
    (hz : rawCoeff 3 d (c+1) ≤ 0 ∨ c = 3 ∧ 4 ≤ #{i | d i = 3}) : realizes K 3 d := by
  have early : ∀ t ≤ c+1, hasRank K 3 d t := by
    intro t ht; by_cases he : t = c+1
    · rw [he]; exact one_step K hd h
    obtain ⟨f, hf⟩ := simultaneous (K := K) (n := 3) (d := d) {t}; exact ⟨f, or_iff_not_imp_right.mpr (first_degree (f := f) (hf t (by simp)) (fun i => by have := hd i; omega))⟩
  rcases hz with hz | ⟨rfl, hw⟩
  · exact rank_until (c+1) (fun i j _ => by have := hd i; have := hd j; omega) hz early
  obtain ⟨f, hf⟩ := cubic_cover K hw; unfold quotientHilbertFunction generated at hf; rw [mac_rank, tsub_eq_zero_iff_le] at hf
  have hp : ∀ i j, i ≠ j → 5 < d i + d j := by intro i j _; have := hd i; have := hd j; omega
  refine rank_until 5 hp ?_ ?_
  · rw [raw_no_pair K 3 hp]; exact sub_nonpos.mpr (Int.ofNat_le.mpr (hf.trans (mac K 3 d 5 f).finrank_range_le))
  intro t ht; by_cases he : t = 5
  · subst t; exact ⟨f, Or.inr (range_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top (by simpa using hf)))⟩
  exact early _ (by omega)
end ManyForms
section Deletion
open Module LinearMap
private lemma delete_bound {d : Fin (r+1) → ℕ} (f : Forms K n d) (t : ℕ) :
    let g : Forms K n (fun i : Fin r => d i.succ) := fun i => f i.succ
    qHF (generated g) t ≤ qHF (generated f) t + if d 0 ≤ t then qHF (generated g) (t - d 0) else 0 := by
  intro g; let I := generated f; let J := generated g; let U := I.restrictScalars K ⊓ H K n t; let V := J.restrictScalars K ⊓ H K n t; let π := (J.restrictScalars K).mkQ; let D := Cft K n t (d 0)
  let L := π.comp (LinearMap.mulRight K (f 0).val); have hu : Module.Finite K U := Submodule.finiteDimensional_of_le (show U ≤ H K n t from inf_le_right)
  have hji : J ≤ I := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i.succ, rfl⟩)
  have hv : U ⊓ ker π = V := by
    rw [show ker π = J.restrictScalars K from Submodule.ker_mkQ _]; ext p; change ((p ∈ I ∧ p ∈ H K n t) ∧ p ∈ J) ↔ p ∈ J ∧ p ∈ H K n t; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hji h.1, h.2⟩, h.1⟩⟩
  have hm : U.map π ≤ D.map L := by
    rintro _ ⟨p, ⟨hp, hpt⟩, rfl⟩; obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp (show p ∈ generated f from hp)
    choose a ha he using fun i => projectCft (t := t) (v i) (show (f i).val.IsHomogeneous (d i) from (f i).property); refine ⟨a 0, ha 0, ?_⟩; have hh := congrArg (homogeneousComponent t) hv
    rw [map_sum, homogeneousComponent_of_mem (m := t) (show p ∈ H K n t from hpt), ite_eq_left rfl] at hh; simp_rw [he] at hh; rw [Fin.sum_univ_succ] at hh; have hmem : (∑ i : Fin r, a i.succ * (f i.succ).val) ∈ J :=
      Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i => a i.succ, rfl⟩
    rw [← hh, map_add, show π (∑ i : Fin r, a i.succ * (f i.succ).val) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hmem, add_zero]; rfl
  have e := rank_restrict π U; rw [hv] at e; have e' := rank_restrict L D; have hle := Submodule.finrank_mono hm; change finrank K (H K n t) - finrank K V ≤ finrank K (H K n t) - finrank K U + _; split
  next h =>
    have hd : D = H K n (t-d 0) := ite_eq_left h; have hk : J.restrictScalars K ⊓ H K n (t-d 0) ≤ D ⊓ ker L := by
      rintro p ⟨hp, hp'⟩; exact ⟨hd.symm ▸ hp', (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_right _ J hp)⟩
    have hb := Submodule.finrank_mono hk; change _ ≤ _ + (finrank K (H K n (t-d 0)) - finrank K ↥(J.restrictScalars K ⊓ H K n (t-d 0))); rw [← hd] at hb ⊢; omega
  next h =>
    have hd : finrank K D = 0 := Submodule.finrank_eq_zero.mpr (ite_eq_right h); rw [hd] at e'; have heq : finrank K U = finrank K V := by omega
    rw [heq, add_zero]
end Deletion
section Formula
open Module LinearMap
private lemma raw_delete (n : ℕ) (d : Fin (r+1) → ℕ) (t : ℕ) :
    let e := fun i : Fin r => d i.succ
    rawCoeff n d t = rawCoeff n e t - if d 0 ≤ t then rawCoeff n e (t - d 0) else 0 := by
  intro e; let j := (0 : Fin (r+1)).succAboveEmb; have he (s : Finset (Fin r)) : (0 : Fin (r+1)) ∉ s.map j := by simp [j]
  have hi (F : Finset (Fin r) → ℤ) : (if d 0 ≤ t then ∑ s ∈ univ.powerset, F s else 0) = ∑ s ∈ univ.powerset, if d 0 ≤ t then F s else 0 := by rw [sum_ite_irrel]; simp
  unfold frobergRawCoeff; rw [Fin.univ_succAbove r 0, cons_eq_insert, sum_powerset_insert (he univ), ← sum_add_distrib, hi, ← sum_sub_distrib]; symm
  refine sum_bij (fun s _ => s.map j) (fun s _ => mem_powerset.mpr (map_subset_map.mpr (subset_univ s))) (fun _ _ _ _ h => Finset.map_injective j h) ?_ ?_
  · intro s hs; obtain ⟨u, hu, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hs); exact ⟨u, mem_powerset.mpr hu, rfl⟩
  · intro s _; rw [sum_insert (he s), card_insert_of_notMem (he s), card_map, sum_map, pow_succ]; have h : ∑ i ∈ s, d (j i) = ∑ i ∈ s, e i := by simp [j, e]
    rw [h, sub_eq_add_neg]; congr 1; rw [show t - (d 0 + ∑ i ∈ s, e i) = t - d 0 - ∑ i ∈ s, e i by omega]
    split_ifs <;> first | omega | ring
private lemma pos_tail {d : Fin (r+1) → ℕ} (hd : ∀ i, 1 ≤ d i) {t : ℕ} (h : ∀ s ≤ t, 0 < rawCoeff n d s) : ∀ s ≤ t, 0 < rawCoeff n (fun i : Fin r => d i.succ) s := by
  intro s hs; induction s using Nat.strong_induction_on with
  | h s ih =>
    have hh := h s hs; rw [raw_delete] at hh; split at hh
    next hle => have := ih (s-d 0) (by have := hd 0; omega) (by omega); omega
    next => omega
end Formula
section Lower
open Module LinearMap
private def upper (K : Type*) [Field K] (n : ℕ) : Prop := ∀ {r : ℕ} (d : Fin r → ℕ), (∀ i, 1 ≤ d i) → ∀ t, (∀ u < t, 0 < rawCoeff n d u) →
    ∃ f : Forms K n d, qHF (generated f) t ≤ (rawCoeff n d t).toNat
private lemma lower [Infinite K] (hu : upper K n) {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i) (t : ℕ) (ht : ∀ u ≤ t, 0 < rawCoeff n d u) (f : Forms K n d) :
    rawCoeff n d t ≤ qHF (generated f) t := by
  induction r with
  | zero =>
    rw [raw_no_pair K n (by intro i; exact i.elim0)]
    unfold generated quotientHilbertFunction; rw [mac_rank]; have := (mac K n d t f).finrank_range_le; unfold H at *; omega
  | succ r ih =>
    let e := fun i : Fin r => d i.succ; have he (i) : 1 ≤ e i := hd _; have hs := pos_tail hd ht; have eq : rawCoeff n d t = rawCoeff n e t -
        if d 0 ≤ t then rawCoeff n e (t-d 0) else 0 := raw_delete _ _ _
    rw [eq]; split
    next hc =>
      obtain ⟨g, hg⟩ := hu e he (t-d 0) (fun u h => hs u (by omega))
      let G : Forms K n d := Fin.cons (α := fun i => ↥(H K n (d i))) 0 g; let F : Forms K n e := fun i => f i.succ; let A := mac K n d t; let B := mac K n e (t-d 0)
      obtain ⟨s, h1, h2⟩ := ((preserve (A f) (A G)).and (preserve (B F) (B g))).exists; let w := s • f + G; let v := s • F + g
      have h1' : qHF (generated w) t ≤ qHF (generated f) t := by
        unfold quotientHilbertFunction generated w; rw [mac_rank, mac_rank, map_add, map_smul]; exact Nat.sub_le_sub_left h1.1 _
      have h2' : qHF (generated v) (t-d 0) ≤ (rawCoeff n e (t-d 0)).toNat := by
        refine le_trans ?_ hg; unfold quotientHilbertFunction generated v; rw [mac_rank, mac_rank, map_add, map_smul]; exact Nat.sub_le_sub_left h2.2 _
      have hh := delete_bound w t; dsimp only at hh; rw [ite_eq_left hc] at hh; have hv : (fun i : Fin r => w i.succ) = v := by funext i; simp [w, v, G, F]
      rw [hv] at hh; have h3 := ih he hs v; have h4 : 0 < rawCoeff n e (t-d 0) := hs _ (by omega)
      omega
    next hc =>
      have hh := delete_bound f t; dsimp only at hh; rw [ite_eq_right hc, add_zero] at hh; rw [sub_zero]; exact (ih he hs _).trans (Int.ofNat_le.mpr hh)
end Lower
section SingleDegree
open Module LinearMap
private theorem from_upper [Infinite K] (hu : upper K 3) {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i) (hr : 3 ≤ r) : realizes K 3 d := by
  let b := ∑ i, d i; have hc : 3 ≤ #{i | d i ≤ b} := by
    have h : ∀ i, d i ≤ b := fun i => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i); simpa [h] using hr
  obtain ⟨g, hg⟩ := base_witness K hc; let T := 3*b; have hz : ∃ u ≤ T, rawCoeff 3 d u ≤ 0 := by
    by_contra! hn; have he := lower hu hd T hn (active K 3 d b g); rw [hg] at he; have := hn T le_rfl; omega
  obtain ⟨f, hf⟩ := simultaneous (K := K) (n := 3) (d := d) (Finset.range (T+1)); have hq (t) (ht : t ≤ T) (hp : ∀ u < t, 0 < rawCoeff 3 d u) :
      qHF (generated f) t ≤ (rawCoeff 3 d t).toNat := by
    obtain ⟨v, hv⟩ := hu d hd t hp; apply le_trans _ hv; unfold quotientHilbertFunction generated; rw [mac_rank, mac_rank]; exact Nat.sub_le_sub_left (hf _ (mem_range.mpr (by omega)) v) _
  refine ⟨fun i => (f i).val, fun i => (f i).property, fun t => ?_⟩; change qHF (generated f) t = _; unfold frobergTruncatedCoeff; split
  next hp =>
    obtain ⟨u, hut, hu'⟩ := hz; have ht : t ≤ T := by by_contra! hh; exact (hp u (by omega)).not_ge hu'
    have h := lower hu hd t hp f; exact le_antisymm (hq _ ht (fun v hv => hp v hv.le)) (by omega)
  next hp =>
    classical
    push Not at hp; have he : ∃ u, rawCoeff 3 d u ≤ 0 := by obtain ⟨u, _, hu⟩ := hp; exact ⟨u, hu⟩
    obtain ⟨v, hv, hv'⟩ := hp; obtain ⟨w, hw, hw'⟩ := hz; have hb := hq (Nat.find he) ((Nat.find_min' he hw').trans hw) fun i hi => lt_of_not_ge (Nat.find_min he hi); have := Nat.find_spec he
    exact zero_up _ (u := Nat.find he) (by omega) ((Nat.find_min' he hv').trans hv)
end SingleDegree
private def atDegree (K : Type*) [Field K] (d : Fin r → ℕ) (t : ℕ) : Prop := ∃ f : Forms K 3 d, qHF (generated f) t ≤ (rawCoeff 3 d t).toNat
private lemma few_active (K : Type*) [Field K] {d : Fin r → ℕ} {t : ℕ} (h : #{i | d i ≤ t} ≤ 3) : atDegree K d t := by
  let U := univ.filter fun i => d i ≤ t; obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card ↥U ≤ Fintype.card (Fin 3) by
    rw [Fintype.card_fin, Fintype.card_coe]; exact h)
  let x : Fin r → Fin 3 := fun i => if hi : i ∈ U then e ⟨i, hi⟩ else 0; let a := fun i => Finsupp.single (x i) (d i); have ha (i) : (a i).degree = d i := by simp [a]
  refine ⟨fun i => ⟨monomial (a i) 1, isHomogeneous_monomial _ (ha i)⟩, ?_⟩; change qHF (Ideal.span (Set.range fun i => monomial (a i) (1 : K))) _ ≤ _
  have hin (i j) (hi : d i ≤ t) (hj : d j ≤ t) : x i = x j → i = j := by
    unfold x; rw [dite_eq_left (show i ∈ U by simp [U, hi]), dite_eq_left (show j ∈ U by simp [U, hj])]
    exact fun he => congrArg Subtype.val (e.injective he)
  rw [monomial_count, regular_count x t hin, Int.toNat_natCast]
private theorem verified_cases (K : Type*) [Field K] (n r : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j) (h : n ≤ 2 ∨ r ≤ n ∨ (∃ j, d j ≤ 2) ∨
      ∃ c, (∀ i, c ≤ d i) ∧ (n + c - 1).choose c ≤ #{i | d i = c}) :
    realizes K n d := by
  by_cases hr : r ≤ n
  · exact regular_case K d hr
  interval_cases n
  · have : NeZero r := ⟨by omega⟩
    obtain ⟨k, _, hk⟩ := exists_min_image univ d univ_nonempty; apply full_slice K d hd hn1 (d k) (fun i => hk i (mem_univ _)); rw [show 1 + d k - 1 = d k by omega, Nat.choose_self]
    exact card_pos.mpr ⟨k, by simp⟩
  · obtain ⟨a, ha, hc⟩ := binary_case K d hd (by omega)
    exact ⟨fun i => monomial (a i) 1, fun i => isHomogeneous_monomial _ (ha i), hc⟩
  · rcases (h.resolve_left (by decide)).resolve_left hr with ⟨k, hk⟩ | ⟨c, hc, hcard⟩
    case inr => exact full_slice K d hd hn1 c hc hcard
    by_cases h1 : d k = 1
    · exact linear_case K d hd (by omega) k h1
    cases r with
    | zero => omega
    | succ r => exact quadratic_case K d hd (by omega) k (by have := hd k; omega)
private theorem sufficient [Infinite K] (h : ∀ {r : ℕ} (d : Fin r → ℕ), (∀ i, 3 ≤ d i) → ∀ t, 4 ≤ #{i | d i ≤ t} → #{i | d i = 3} ≤ 3 → (∃ i, d i + 2 ≤ t) → (∀ u < t, 0 < rawCoeff 3 d u) → atDegree K d t)
    (hn : 1 ≤ n) (hn' : n ≤ 3) (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i) : realizes K n d := by
  by_cases hb : n ≤ 2 ∨ r ≤ n
  · exact verified_cases K n r hn hn' d hd (by tauto)
  have he : n = 3 := by omega
  subst n; refine from_upper ?_ hd (by omega)
  intro s D hD t ht; by_cases hl : ∃ i, D i ≤ 2
  · obtain ⟨f, hf, he⟩ := verified_cases K 3 s (by decide) le_rfl D hD (by tauto)
    refine ⟨fun i => ⟨f i, hf i⟩, ?_⟩; unfold generated; dsimp only; rw [he, frobergTruncatedCoeff]; split <;> omega
  push Not at hl; by_cases hs : #{i | D i ≤ t} ≤ 3
  · exact few_active K hs
  by_cases hi : ∃ i, D i + 2 ≤ t
  · by_cases hc : #{i | D i = 3} ≤ 3
    · exact h D hl t (by omega) hc hi ht
    obtain ⟨f, hf⟩ := cubic_cover K (show 4 ≤ #{i | D i = 3} by omega)
    obtain ⟨i, hi⟩ := hi; exact ⟨f, (zero_up _ hf (show 5 ≤ t by have := hl i; omega)).trans_le (Nat.zero_le _)⟩
  push Not at hi; have hr : hasRank K 3 D t := by
    cases t with
    | zero => simp [show ∀ i, ¬ D i ≤ 0 by intro i; have := hl i; omega] at hs
    | succ t => exact one_step K (fun i => by have := hi i; omega) (by omega)
  obtain ⟨f, hf⟩ := hr; refine ⟨f, ?_⟩; rw [raw_no_pair K 3 (by intro i j _; have := hi i; have := hl j; omega)]
  unfold quotientHilbertFunction generated; rw [mac_rank]; rcases hf with hf | hf
  · rw [LinearMap.finrank_range_of_inj hf]; unfold H; omega
  · rw [LinearMap.range_eq_top.mpr hf, finrank_top]; unfold H; omega
section Recursion
open Module LinearMap
private def two (a b : ℕ) (e : Fin r → ℕ) : Fin (r+2) → ℕ := Fin.cons a (Fin.cons b e)
private def raised (e : Fin r → ℕ) := fun i => e i + 1
private def off (d : Fin r → ℕ) (t k : ℕ) : ℤ := if k ≤ t then rawCoeff 3 d (t-k) else 0

private lemma raw_perm (d : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) (t : ℕ) :
    rawCoeff 3 (d ∘ σ) t = rawCoeff 3 d t := by
  unfold frobergRawCoeff
  refine sum_bij (fun s _ => s.map σ.toEmbedding) (by simp) (fun _ _ _ _ h => Finset.map_injective _ h) ?_ ?_
  · intro s _; exact ⟨s.map σ.symm.toEmbedding, by simp, by ext; simp⟩
  · intro s _; simp [sum_map]

private lemma raw_two (a b : ℕ) (e : Fin r → ℕ) (t : ℕ) :
    rawCoeff 3 (two a b e) t = off e t 0 - off e t b - (off e t a - off e t (a+b)) := by
  unfold two off
  rw [raw_delete]; simp only [Fin.cons_zero, Fin.cons_succ, Nat.zero_le, ite_true, tsub_zero]
  simp_rw [raw_delete (r := r) 3 (Fin.cons b e)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Nat.sub_sub]; split_ifs <;> first | rfl | omega

private lemma height_succ (t : ℕ) : finrank K (H K 3 (t+1)) = finrank K (H K 3 t) + (t+2) := by
  unfold H; rw [slice_rank, slice_rank, show 3+(t+1)-1 = t+2+1 by omega, show 3+t-1 = t+2 by omega,
    Nat.choose_succ_succ', Nat.choose_succ_self_right (t+1)]

private lemma off_step (K : Type*) [Field K] {e : Fin r → ℕ} {s : ℕ}
    (hp : ∀ i j, i ≠ j → s < e i + e j) (k : ℕ) :
    off (raised e) (s+1) k = off e s k + ↑(s+2-k) := by
  unfold off; by_cases hk : k ≤ s
  · rw [ite_eq_left (by omega), ite_eq_left hk, show s+1-k = s-k+1 by omega,
      raw_no_pair K 3 (by intro i j h; have := hp i j h; unfold raised; omega),
      raw_no_pair K 3 (by intro i j h; have := hp i j h; omega), height_succ]
    have eq : finrank K (Cof K 3 (raised e) (s-k+1)) = finrank K (Cof K 3 e (s-k)) := by
      unfold Cof; rw [finrank_pi_fintype, finrank_pi_fintype]; apply sum_congr rfl; intro i _
      have hc : Cft K 3 (s-k+1) (raised e i) = Cft K 3 (s-k) (e i) := by simp [Cft, raised]
      rw [hc]
    rw [eq]; omega
  by_cases hs : k ≤ s+1
  · rw [ite_eq_left hs, ite_eq_right hk, show s+1-k = 0 by omega, raw_no_pair K 3 (by intros; unfold raised; omega)]
    unfold H Cof; rw [slice_rank, finrank_pi_fintype]
    have hzero (i) : finrank K (Cft K 3 0 (raised e i)) = 0 := Submodule.finrank_eq_zero.mpr (ite_eq_right (by unfold raised; omega))
    simp [hzero, show s+2-k = 1 by omega]
  rw [ite_eq_right hs, ite_eq_right hk]; omega

private lemma late_step (K : Type*) [Field K] {e : Fin r → ℕ} {a b s : ℕ}
    (ht : a+b ≤ s+2) (hp : ∀ i j, i ≠ j → s < e i + e j) :
    rawCoeff 3 (two a b (raised e)) (s+1) = rawCoeff 3 (two a b e) s := by
  rw [raw_two, raw_two]; simp_rw [off_step K hp]; omega

/-- At the first collision among the lowered degrees, four forms suffice. -/
private lemma four_cut {a b c d : ℕ} (ha : a ≤ c+1) (hb : b ≤ d+1) :
    rawCoeff 3 ![d,a,b,c] (c+d) ≤ 0 := by
  rw [raw_delete]
  let w : Fin 3 → ℕ := ![a,b,c]
  change rawCoeff 3 w (c+d) - (if d ≤ c+d then rawCoeff 3 w (c+d-d) else 0) ≤ 0
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]
  let M := fun j : Fin 3 => Finsupp.single j (w j)
  have eq (u) : rawCoeff 3 w u = (standard M u).card := regular_count id u (by intros; assumption)
  have mem (m : Fin 3 →₀ ℕ) (u) : m ∈ standard M u ↔ m 0 + m 1 + m 2 = u ∧ m 0 < a ∧ m 1 < b ∧ m 2 < c := by
    simp [standard, M, w, in_slice, no_div, Finsupp.degree_eq_sum, Fin.sum_univ_three, Fin.exists_fin_succ, Finsupp.single_le_iff]
  rw [eq, eq, sub_nonpos, Int.ofNat_le]
  let f := fun m : Fin 3 →₀ ℕ => Finsupp.equivFunOnFinite.symm ![a-m 0,b-1-m 1,c-(a-m 0+(b-1-m 1))]
  apply card_le_card_of_injOn f
  · intro m hm; rw [Finset.mem_coe, mem] at hm ⊢; simp [f]; omega
  · intro m hm n hn h; rw [Finset.mem_coe, mem] at hm hn
    have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
    simp [f] at h0 h1; ext i; fin_cases i <;> simp <;> omega
end Recursion
section BinaryDivision
open Module LinearMap
local notation "Z" => (X (0 : Fin 3) : Poly K 3)
private lemma line_point [Infinite K] {h : Poly K 3} (hn : ¬ Z ∣ h) :
    ∃ x : Fin 3 → K, x 0 = 0 ∧ x 2 ≠ 0 ∧ aeval x h ≠ 0 := by
  let f : Fin 3 → Poly K 3 := ![0, X 1, X 2]
  let R : Poly K 3 →ₐ[K] Poly K 3 := aeval f
  have aux (p : Poly K 3) : Z ∣ p - R p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [R]
    | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
    | mul_X p i hp =>
      rw [map_mul, show R (X i) = f i from aeval_X _ _]
      fin_cases i
      · simp [f]
      · change Z ∣ p * X 1 - R p * X 1; rw [← sub_mul]; exact dvd_mul_of_dvd_left hp _
      · change Z ∣ p * X 2 - R p * X 2; rw [← sub_mul]; exact dvd_mul_of_dvd_left hp _
  have hR : R h ≠ 0 := by intro he; apply hn; simpa [he] using aux h
  by_contra! bad
  apply mul_ne_zero hR (X_ne_zero (R := K) (2 : Fin 3))
  apply MvPolynomial.funext; intro x
  have eq : (aeval x).comp R = aeval (![0,x 1,x 2] : Fin 3 → K) := by
    ext i; fin_cases i <;> simp [R,f]
  change aeval x (R h * X 2) = aeval x (0 : Poly K 3)
  rw [map_mul, map_zero, aeval_X, ← AlgHom.comp_apply, eq]
  by_cases hx : x 2 = 0
  · rw [hx, mul_zero]
  rw [bad (![0,x 1,x 2] : Fin 3 → K) rfl hx, zero_mul]

private lemma split_line (x : Fin 3 → K) (hx : x 0 = 0) (hy : x 2 ≠ 0) :
    ∃ l z : Poly K 3, l.IsHomogeneous 1 ∧ z.IsHomogeneous 1 ∧ ¬ Z ∣ l ∧ aeval x z = 1 ∧ aeval x l = 0 ∧
    ∀ (k : ℕ) (p : Poly K 3), p.IsHomogeneous k → aeval x p = 0 → p ∈ Ideal.span ({Z,l} : Set (Poly K 3)) := by
  let z := (x 2)⁻¹ • (X (2 : Fin 3) : Poly K 3); let l := X 1 - x 1 • z
  have hz : z.IsHomogeneous 1 := (H K 3 1).smul_mem _ (isHomogeneous_X K _)
  have hl : l.IsHomogeneous 1 := (H K 3 1).sub_mem (isHomogeneous_X K _) ((H K 3 1).smul_mem _ hz)
  refine ⟨l,z,hl,hz,?_,by simp [z,hy],by simp [l,z,hy],?_⟩
  · intro hd; have he := map_dvd (aeval (![0,1,0] : Fin 3 → K)) hd
    simp [l,z] at he
  let I := Ideal.span ({Z,l} : Set (Poly K 3))
  have hu (i) : X i - x i • z ∈ I := by
    fin_cases i
    · simpa [hx] using (show Z ∈ I from Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp [l])
    · simp [z, smul_inv_smul₀ hy]
  intro k p hp he
  cases k with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp)⟩
    simp at he; simp [he]
  | succ k =>
    have hh := reduce_point I k z hz x (fun i q _ => Ideal.mul_mem_right q I (hu i)) p hp
    simpa [he] using hh
end BinaryDivision
section Descent
open Module LinearMap
local notation "Z" => (X (0 : Fin 3) : Poly K 3)
private lemma cancel_line {x : Fin 3 → K} {l h : Poly K 3} (hx : x 0 = 0)
    (hh : aeval x h ≠ 0) {y : ℕ} (hy : h.IsHomogeneous y)
    (splitp : ∀ (k : ℕ) (p : Poly K 3), p.IsHomogeneous k → aeval x p = 0 → p ∈ Ideal.span ({Z,l} : Set (Poly K 3)))
    {u : ℕ} {p : Poly K 3} (hp : p.IsHomogeneous u) (hm : p ∈ Ideal.span ({Z,h} : Set (Poly K 3))) (he : aeval x p = 0) :
    ∃ a b : Poly K 3, p = a * Z + b * l * h := by
  obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp hm
  obtain ⟨c,_,hc⟩ := projectCft (t := u) a (isHomogeneous_X K (0 : Fin 3))
  obtain ⟨d,hd,hd'⟩ := projectCft (t := u) b hy
  have heq := congrArg (homogeneousComponent u) e
  rw [map_add,hc,hd',homogeneousComponent_of_mem hp,ite_eq_left rfl] at heq
  have ed : aeval x d = 0 := by
    rw [← heq,map_add,map_mul,map_mul,aeval_X,hx,mul_zero,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_right hh
  have hdh : d.IsHomogeneous (u-y) := by
    by_cases hyu : y ≤ u
    · exact (getCft hd).1 hyu
    rw [(getCft hd).2 hyu]; exact isHomogeneous_zero _ _ _
  obtain ⟨v,w,ew⟩ := Ideal.mem_span_pair.mp (splitp _ d hdh ed)
  exact ⟨c+v*h,w,by rw [← heq,← ew]; ring⟩

private lemma residue_line {x : Fin 3 → K} {l h z : Poly K 3} (hline : l.IsHomogeneous 1)
    (hh : aeval x h ≠ 0) (hz : aeval x z = 1) (hz' : z.IsHomogeneous 1) {y : ℕ} (hy : h.IsHomogeneous y)
    (splitp : ∀ (k : ℕ) (p : Poly K 3), p.IsHomogeneous k → aeval x p = 0 → p ∈ Ideal.span ({Z,l} : Set (Poly K 3)))
    {u : ℕ} {p : Poly K 3} (hp : p.IsHomogeneous u) (hu : y ≤ u) :
    ∃ b : Poly K 3, b.IsHomogeneous (u-1) ∧ p - b*l ∈ Ideal.span ({Z,h} : Set (Poly K 3)) := by
  let w := (aeval x p / aeval x h) • z^(u-y)
  have hw : w.IsHomogeneous (u-y) := (H K 3 (u-y)).smul_mem _ (by simpa using hz'.pow (u-y))
  have he : (w*h).IsHomogeneous u := by simpa [Nat.sub_add_cancel hu] using hw.mul hy
  have hs := splitp u (p-w*h) (hp.sub he) (by unfold w; rw [map_sub,map_mul,map_smul,map_pow,hz,one_pow,smul_eq_mul,mul_one,div_mul_cancel₀ _ hh,sub_self])
  obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp hs
  obtain ⟨c,_,hc⟩ := projectCft (t := u) a (isHomogeneous_X K (0 : Fin 3))
  have hl' : l.IsHomogeneous 1 → ∃ b : Poly K 3, b.IsHomogeneous (u-1) ∧ p - b*l ∈ Ideal.span ({Z,h} : Set (Poly K 3)) := by
    intro hl'
    obtain ⟨d,hd,hd'⟩ := projectCft (t := u) b hl'
    have heq := congrArg (homogeneousComponent u) e
    rw [map_add,hc,hd',homogeneousComponent_of_mem (hp.sub he),ite_eq_left rfl] at heq
    refine ⟨d,?_,Ideal.mem_span_pair.mpr ⟨c,w,?_⟩⟩
    · by_cases hu' : 1 ≤ u
      · exact (getCft hd).1 hu'
      rw [(getCft hd).2 hu']; exact isHomogeneous_zero _ _ _
    · linear_combination heq
  exact hl' hline
end Descent
section BinaryFill
open Module LinearMap
local notation "Z" => (X (0 : Fin 3) : Poly K 3)
set_option maxHeartbeats 800000 in
private lemma binary_fill [Infinite K] {a b t N y : ℕ} {f g h : Poly K 3}
    (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) (hy : h.IsHomogeneous y) (hn : ¬ Z ∣ h)
    (ha : a+y ≤ t) (hb : b+y ≤ t) (ht : t ≤ N)
    (hN : H K 3 N ≤ (Ideal.span ({Z,f,g} : Set (Poly K 3))).restrictScalars K) :
    H K 3 t ≤ (Ideal.span ({f,g,Z,h} : Set (Poly K 3))).restrictScalars K := by
  let J := Ideal.span ({Z,h} : Set (Poly K 3))
  obtain ⟨x,hx,hx',hh⟩ := line_point hn
  obtain ⟨l,z,hl,hz',hnd,hz,hlz,hs⟩ := split_line x hx hx'
  have aux (k : ℕ) (hk : k ≤ N) (hka : a+y ≤ k) (hkb : b+y ≤ k) (p : Poly K 3) (hp : p.IsHomogeneous k) :
      ∃ u v : Poly K 3, u.IsHomogeneous (k-a) ∧ v.IsHomogeneous (k-b) ∧ p - u*f - v*g ∈ J := by
    induction hk using Nat.decreasingInduction generalizing p with
    | self =>
      obtain ⟨w,q,hq,eq⟩ := Ideal.mem_span_insert.mp (show p ∈ Ideal.span ({Z,f,g} : Set (Poly K 3)) from hN hp)
      obtain ⟨u,v,eq'⟩ := Ideal.mem_span_pair.mp hq
      obtain ⟨w',_,hw⟩ := projectCft (t := N) w (isHomogeneous_X K (0 : Fin 3))
      obtain ⟨u',hu,hu'⟩ := projectCft (t := N) u hf
      obtain ⟨v',hv,hv'⟩ := projectCft (t := N) v hg
      rw [← eq'] at eq; have he := congrArg (homogeneousComponent N) eq
      rw [homogeneousComponent_of_mem hp,ite_eq_left rfl,map_add,map_add,hw,hu',hv'] at he
      refine ⟨u',v',(getCft hu).1 (by omega),(getCft hv).1 (by omega),Ideal.mem_span_pair.mpr ⟨w',0,?_⟩⟩
      rw [he]; ring
    | of_succ k hk ih =>
      obtain ⟨u,v,hu,hv,hm⟩ := ih (by omega) (by omega) (p*l) (hp.mul hl)
      obtain ⟨U,hU,eU⟩ := residue_line hl hh hz hz' hy hs hu (by omega)
      obtain ⟨V,hV,eV⟩ := residue_line hl hh hz hz' hy hs hv (by omega)
      rw [show k+1-a-1 = k-a by omega] at hU; rw [show k+1-b-1 = k-b by omega] at hV
      let q := p-U*f-V*g
      have hq : q.IsHomogeneous k := hp.sub (by simpa [Nat.sub_add_cancel (by omega : a ≤ k)] using hU.mul hf) |>.sub
        (by simpa [Nat.sub_add_cancel (by omega : b ≤ k)] using hV.mul hg)
      have hm' : q*l ∈ J := by
        rw [show q*l = p*l-u*f-v*g + (u-U*l)*f + (v-V*l)*g by unfold q; ring]
        exact J.add_mem (J.add_mem hm (Ideal.mul_mem_right f J eU)) (Ideal.mul_mem_right g J eV)
      obtain ⟨A,B,e⟩ := cancel_line hx hh hy hs (hq.mul hl) hm' (by rw [map_mul,hlz,mul_zero])
      have hd : Z ∣ (q-B*h)*l := ⟨A,by linear_combination e⟩
      obtain ⟨w,hw⟩ := (X_dvd_mul_iff.mp hd).resolve_right hnd
      exact ⟨U,V,hU,hV,Ideal.mem_span_pair.mpr ⟨w,B,by change w*Z+B*h = q; linear_combination -hw⟩⟩
  intro p hp; obtain ⟨u,v,_,_,hm⟩ := aux t ht ha hb p hp
  exact Ideal.mem_span_insert.mpr ⟨u,p-u*f,Ideal.mem_span_insert.mpr ⟨v,_,hm,by ring⟩,by ring⟩
end BinaryFill
section Collision
open Module LinearMap
private lemma pos_sub {m : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i) {s : ℕ}
    (hp : ∀ u ≤ s, 0 < rawCoeff 3 d u) (f : Fin m → Fin r) (hf : Function.Injective f) :
    ∀ u ≤ s, 0 < rawCoeff 3 (d ∘ f) u := by
  have hmr : m ≤ r := by simpa using Fintype.card_le_of_injective f hf
  induction r with
  | zero =>
    have : m = 0 := by omega
    subst m; have he : d ∘ f = d := by ext i; exact i.elim0
    rw [he]; exact hp
  | succ r ih =>
    by_cases he : m = r+1
    · subst m; obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _root_.id f Function.injective_id hf
      have heq : f = σ := _root_.funext fun i => (hσ i).symm
      intro u hu; rw [heq,raw_perm]; exact hp u hu
    let e := Fin.castLEEmb (show m ≤ r by omega)
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i => (e i).succ) f
      ((Fin.succ_injective _).comp e.injective) hf
    have hD (i) : 1 ≤ (d ∘ σ) i := hd _
    have hP := pos_tail hD (n := 3) (t := s) (by intro u hu; rw [raw_perm]; exact hp u hu)
    have hfg : d ∘ f = (fun i : Fin r => (d ∘ σ) i.succ) ∘ e := by ext i; simp [hσ]
    rw [hfg]; apply ih (fun _ => hd _) hP _ e.injective (by omega)

private lemma collision_free {a b s : ℕ} {e : Fin r → ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (he : ∀ i, 1 ≤ e i) (hb : ∀ i, b ≤ e i+1)
    (hp : ∀ u ≤ s, 0 < rawCoeff 3 (two a b e) u) :
    ∀ i j, i ≠ j → s < e i + e j := by
  intro i j hij; by_contra! hn
  let f : Fin 4 → Fin (r+2) := ![j.succ.succ,0,(0 : Fin (r+1)).succ,i.succ.succ]
  have hf : Function.Injective f := by
    intro v w h
    have h0 : ∀ k : Fin r, (0 : Fin (r+2)) ≠ k.succ.succ := fun k => (Fin.succ_ne_zero _).symm
    have h1 : ∀ k : Fin r, (1 : Fin (r+2)) ≠ k.succ.succ := fun k =>
      fun h => (Fin.succ_ne_zero k) ((Fin.succ_injective _ (show k.succ.succ = (0 : Fin (r+1)).succ from h.symm)))
    fin_cases v <;> fin_cases w <;> simp [f,hij,Ne.symm hij,h0,h1,fun k => (h1 k).symm] at h ⊢
  have hd : ∀ k, 1 ≤ two a b e k := by simp [two,Fin.forall_fin_succ,ha,ha.trans hab,he]
  have h := pos_sub hd hp f hf (e i + e j) hn
  have eq : two a b e ∘ f = ![e j,a,b,e i] := by ext k; fin_cases k <;> simp [two,f]
  rw [eq] at h; exact (four_cut (hab.trans (hb i)) (hb j)).not_gt h

private lemma unpermute {d : Fin r → ℕ} (σ : Equiv.Perm (Fin r)) {t : ℕ}
    (h : atDegree K (d ∘ σ) t) : atDegree K d t := by
  obtain ⟨f,hf⟩ := h; rw [raw_perm] at hf
  have hg (i) : (f (σ.symm i)).val.IsHomogeneous (d i) := by
    have hp : (f (σ.symm i)).val.IsHomogeneous ((d ∘ σ) (σ.symm i)) := (f _).property
    simpa using hp
  refine ⟨fun i => ⟨_,hg i⟩,?_⟩
  unfold generated; change qHF (Ideal.span (Set.range ((fun i => (f i).val) ∘ σ.symm))) _ ≤ _
  rw [σ.symm.surjective.range_comp]; exact hf
end Collision
section Lift
open Module LinearMap Filter
local notation "Z" => (X (0 : Fin 3) : Poly K 3)
private lemma multZ {u v : ℕ} {p : Poly K 3} (hp : p ∈ Cft K 3 u v) :
    Z*p ∈ Cft K 3 (u+1) v := by
  by_cases h : v ≤ u
  · rw [Cft,ite_eq_left (by omega : v ≤ u+1),show u+1-v = 1+(u-v) by omega]
    exact (isHomogeneous_X K _).mul ((getCft hp).1 h)
  rw [(getCft hp).2 h,mul_zero]; exact Submodule.zero_mem _

private lemma homogeneous_gen {d : Fin r → ℕ} (f : Forms K 3 d) (u : ℕ) (p) (hp : p ∈ generated f) :
    homogeneousComponent u p ∈ generated f := by
  obtain ⟨v,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]; apply (generated f).sum_mem; intro i _
  obtain ⟨w,_,hw⟩ := projectCft (t := u) (v i) (show (f i).val.IsHomogeneous (d i) from (f i).property)
  rw [hw]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
private lemma lift_bound (I J : Ideal (Poly K 3)) (s : ℕ) (h : ∀ p ∈ J, Z*p ∈ I)
    (hI : ∀ p ∈ I, homogeneousComponent (s+1) p ∈ I) :
    qHF I (s+1) ≤ qHF J s + qHF (Ideal.span ({Z} : Set (Poly K 3)) ⊔ I) (s+1) := by
  let L := LinearMap.mulLeft K Z
  let P := H K 3 s; let Q := H K 3 (s+1)
  let U := I.restrictScalars K ⊓ Q; let V := J.restrictScalars K ⊓ P
  let W := (Ideal.span ({Z} : Set (Poly K 3)) ⊔ I).restrictScalars K ⊓ Q
  have hU : Module.Finite K U := Submodule.finiteDimensional_of_le (show U ≤ Q from inf_le_right)
  have hV : Module.Finite K V := Submodule.finiteDimensional_of_le (show V ≤ P from inf_le_right)
  have hm (p) (hp : p ∈ P) : Z*p ∈ Q := by
    rw [mul_comm]; exact (show p.IsHomogeneous s from hp).mul (isHomogeneous_X K _)
  have hw : W ≤ U ⊔ P.map L := by
    rintro p ⟨hp,hq⟩
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp (show p ∈ Ideal.span ({Z} : Set (Poly K 3)) ⊔ I from hp)
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨b,hb,eb⟩ := projectCft (t := s+1) w (isHomogeneous_X K (0 : Fin 3))
    have hb' : b ∈ P := by simpa [Cft,P] using hb
    have eq := congrArg (homogeneousComponent (s+1)) e
    rw [map_add,eb,homogeneousComponent_of_mem (show p.IsHomogeneous (s+1) from hq),ite_eq_left rfl,mul_comm] at eq
    refine Submodule.mem_sup.mpr ⟨_,⟨hI _ hv,?_⟩,Z*b,⟨b,hb',rfl⟩,?_⟩
    · have ev : homogeneousComponent (s+1) v = p-Z*b := by rw [← eq]; ring
      rw [ev]; exact Q.sub_mem hq (hm _ hb')
    · rw [add_comm]; exact eq
  have hv : V.map L ≤ U ⊓ P.map L := by
    rintro _ ⟨p,⟨hp,hp'⟩,rfl⟩; exact ⟨⟨h p hp,hm _ hp'⟩,p,hp',rfl⟩
  have hin : Function.Injective L := mul_right_injective₀ (X_ne_zero _)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq U (P.map L)
  have hw' := Submodule.finrank_mono hw; have hv' := Submodule.finrank_mono hv
  rw [← (Submodule.equivMapOfInjective L hin P).finrank_eq] at hr
  rw [← (Submodule.equivMapOfInjective L hin V).finrank_eq] at hv'
  have hdim : finrank K W + finrank K V ≤ finrank K U + finrank K P := (Nat.add_le_add hw' hv').trans_eq hr
  change finrank K Q - finrank K U ≤ finrank K P - finrank K V + (finrank K Q - finrank K W)
  omega

private noncomputable def insertZ {a b : ℕ} {e : Fin r → ℕ} (f : Forms K 3 (two a b e)) :
    Forms K 3 (two a b (raised e)) :=
  Fin.cons (α := fun i => ↥(H K 3 (two a b (raised e) i))) (f 0)
    (Fin.cons (α := fun i : Fin (r+1) => ↥(H K 3 (two a b (raised e) i.succ))) (f (Fin.succ 0))
      (fun i => ⟨(f i.succ.succ).val*Z,(show (f i.succ.succ).val.IsHomogeneous (e i) from (f _).property).mul (isHomogeneous_X K 0)⟩))

private noncomputable def front {a b : ℕ} {e : Fin r → ℕ} (f : Forms K 3 (two a b e)) :
    Forms K 3 ![1,a,b] := by
  exact Fin.cons (α := fun i => ↥(H K 3 (![1,a,b] i))) ⟨Z,isHomogeneous_X K 0⟩
    (Fin.cons (α := fun i => ↥(H K 3 (![a,b] i))) (f 0)
      (Fin.cons (α := fun i => ↥(H K 3 (![b] i))) (f (Fin.succ 0)) (fun i => i.elim0)))

private lemma lift_forms {a b : ℕ} {e : Fin r → ℕ} (f : Forms K 3 (two a b e)) (s : ℕ) :
    qHF (generated (insertZ f)) (s+1) ≤ qHF (generated f) s + qHF (generated (front f)) (s+1) := by
  let I := generated (insertZ f)
  have hm (i) : Z*(f i).val ∈ I := by
    have hm' (k) : (insertZ f k).val ∈ I := Ideal.subset_span ⟨k,rfl⟩
    refine Fin.cases (Ideal.mul_mem_left _ _ (hm' 0)) (fun j => ?_) i
    refine Fin.cases (Ideal.mul_mem_left _ _ (hm' (Fin.succ 0))) (fun k => ?_) j
    rw [mul_comm]; exact hm' k.succ.succ
  have h (p) (hp : p ∈ generated f) : Z*p ∈ I := by
    obtain ⟨w,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    rw [mul_sum]; exact I.sum_mem (fun i _ => by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (hm i))
  refine (lift_bound I (generated f) s h (homogeneous_gen (insertZ f) _)).trans (Nat.add_le_add le_rfl ?_)
  let J := Ideal.span ({Z} : Set (Poly K 3)) ⊔ I
  have hJI : generated (front f) ≤ J := by
    apply Ideal.span_le.mpr; rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
    · exact Submodule.mem_sup_right (show (insertZ f 0).val ∈ I from Ideal.subset_span ⟨0,rfl⟩)
    · exact Submodule.mem_sup_right (show (insertZ f (Fin.succ 0)).val ∈ I from Ideal.subset_span ⟨_,rfl⟩)
  unfold quotientHilbertFunction hilbertFunction
  apply Nat.sub_le_sub_left
  have ht : Module.Finite K ↥(J.restrictScalars K ⊓ H K 3 (s+1)) :=
    Submodule.finiteDimensional_of_le (show J.restrictScalars K ⊓ H K 3 (s+1) ≤ H K 3 (s+1) from inf_le_right)
  exact Submodule.finrank_mono (show (generated (front f)).restrictScalars K ⊓ H K 3 (s+1) ≤ J.restrictScalars K ⊓ H K 3 (s+1) from
    fun _ hp => ⟨hJI hp.1,hp.2⟩)
end Lift
section GoodPair
open Module LinearMap Filter
local notation "Z" => (X (0 : Fin 3) : Poly K 3)
private lemma front_eq {a b : ℕ} {e : Fin r → ℕ} (f : Forms K 3 (two a b e)) :
    generated (front f) = Ideal.span ({Z,(f 0).val,(f (Fin.succ 0)).val} : Set (Poly K 3)) := by
  unfold generated; congr 1; ext p
  simp only [Set.mem_range,Fin.exists_fin_succ,Set.mem_insert_iff,Set.mem_singleton_iff]
  simp [front,eq_comm]; rfl

private lemma front_powers (K : Type*) [Field K] (a b : ℕ) (e : Fin r → ℕ) :
    ∃ g : Forms K 3 (two a b e), ∀ t, qHF (generated (front g)) t ≤ a+b-(t+1) := by
  let d := two a b e
  let j : Fin (r+2) → Fin 3 := Fin.cons 1 (Fin.cons 2 (fun _ => 0))
  let g : Forms K 3 d := fun i => ⟨monomial (Finsupp.single (j i) (d i)) 1, isHomogeneous_monomial _ (by simp)⟩
  let M := fun i : Fin 3 => Finsupp.single i (![1,a,b] i)
  have eq : generated (front g) = Ideal.span (Set.range fun i => monomial (M i) (1 : K)) := by
    unfold generated; congr 2; funext i; fin_cases i <;> rfl
  refine ⟨g,fun t => ?_⟩; rw [eq,monomial_count]
  have mem (m : Fin 3 →₀ ℕ) (h : m ∈ standard M t) :
      m 0 = 0 ∧ m 1 + m 2 = t ∧ m 1 < a ∧ m 2 < b := by
    simp [standard,M,in_slice,no_div,Finsupp.degree_eq_sum,Fin.sum_univ_three,Fin.exists_fin_succ,Finsupp.single_le_iff] at h
    omega
  rw [← card_range (a+b-(t+1))]
  apply card_le_card_of_injOn (fun m => a-1-m 1)
  · intro m hm; have := mem m hm; apply mem_range.mpr; dsimp only; omega
  · intro m hm n hn h; have := mem m hm; have := mem n hn; dsimp only at h
    ext i; fin_cases i <;> simp <;> omega

private def optimal {a b : ℕ} {e : Fin r → ℕ} (f : Forms K 3 (two a b e)) (s : ℕ) :=
  best f s ∧ best f (s-1) ∧ ∀ t ∈ ({s,s+1,a+b-1} : Finset ℕ), qHF (generated (front f)) t ≤ a+b-(t+1)

private lemma get_optimal (K : Type*) [Field K] [Infinite K] (a b : ℕ) (e : Fin r → ℕ) (s : ℕ) :
    ∃ f : Forms K 3 (two a b e), optimal f s := by
  obtain ⟨f,hf⟩ := simultaneous (K := K) (n := 3) (d := two a b e) {s,s-1}
  obtain ⟨g,hg⟩ := front_powers K a b e
  let p := front f - front (0 : Forms K 3 (two a b e))
  have eq (c : K) : front (c • f + g) = c • p + front g := by
    funext i; apply Subtype.ext; fin_cases i
    · change (X 0 : Poly K 3) = c • (X 0-X 0) + X 0; simp
    · change c • (f 0).val + (g 0).val = c • ((f 0).val - 0) + (g 0).val; simp
    · change c • (f (Fin.succ 0)).val + (g (Fin.succ 0)).val = c • ((f (Fin.succ 0)).val - 0) + (g (Fin.succ 0)).val; simp
  let M := mac K 3 (two a b e); let N := mac K 3 ![1,a,b]
  have aux : ∀ᶠ c : K in cofinite, ∀ t ∈ ({s,s+1,a+b-1} : Finset ℕ),
      qHF (generated (front (c • f + g))) t ≤ a+b-(t+1) := by
    apply (eventually_all_finite ({s,s+1,a+b-1} : Finset ℕ).finite_toSet).mpr; intro t _
    filter_upwards [preserve (N t p) (N t (front g))] with c hc
    refine le_trans ?_ (hg t)
    unfold quotientHilbertFunction generated; rw [mac_rank,mac_rank,eq,map_add,map_smul]
    exact Nat.sub_le_sub_left hc.2 _
  obtain ⟨c,hc,h₁,h₂⟩ := (aux.and ((preserve (M s f) (M s g)).and (preserve (M (s-1) f) (M (s-1) g)))).exists
  refine ⟨c • f + g,?_,?_,hc⟩
  · intro w; rw [map_add,map_smul]; exact (hf s (by simp) w).trans h₁.1
  · intro w; rw [map_add,map_smul]; exact (hf (s-1) (by simp) w).trans h₂.1

private lemma best_upper {d : Fin r → ℕ} {s : ℕ} {f : Forms K 3 d} (hf : best f s)
    (ih : ∀ u ≤ s, (∀ v < u, 0 < rawCoeff 3 d v) → atDegree K d u) :
    qHF (generated f) s ≤ (rawCoeff 3 d s).toNat ∧
      ((∀ v ≤ s, 0 < rawCoeff 3 d v) ∨ qHF (generated f) s = 0) := by
  classical
  have aux (u) (hu : u ≤ s) (h : ∀ v < u, 0 < rawCoeff 3 d v) :
      ∃ g : Forms K 3 d, qHF (generated g) u ≤ (rawCoeff 3 d u).toNat := ih u hu h
  have le (g : Forms K 3 d) : qHF (generated f) s ≤ qHF (generated g) s := by
    unfold quotientHilbertFunction generated; rw [mac_rank,mac_rank]; exact Nat.sub_le_sub_left (hf g) _
  by_cases hp : ∀ v ≤ s, 0 < rawCoeff 3 d v
  · obtain ⟨g,hg⟩ := aux s le_rfl (fun v hv => hp v hv.le)
    exact ⟨(le g).trans hg,Or.inl hp⟩
  push Not at hp; obtain ⟨u,hu,he⟩ := hp
  have h : ∃ v, rawCoeff 3 d v ≤ 0 := ⟨u,he⟩
  have hm := (Nat.find_min' h he).trans hu
  obtain ⟨g,hg⟩ := aux (Nat.find h) hm (fun v hv => lt_of_not_ge (Nat.find_min h hv))
  have hx := Nat.find_spec h
  have hz := zero_up (generated g) (u := Nat.find h) (by omega) hm
  have := le g; exact ⟨by omega,Or.inr (by omega)⟩
end GoodPair
section Induction
open Module LinearMap
private def prev (K : Type*) [Field K] (d : Fin r → ℕ) (s : ℕ) :=
  ∀ u ≤ s, (∀ v < u, 0 < rawCoeff 3 d v) → atDegree K d u
private lemma late_upper [Infinite K] {a b s : ℕ} {e : Fin r → ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (he : ∀ i, 1 ≤ e i) (hb : ∀ i, b ≤ e i+1) (ht : a+b ≤ s+2)
    (ih : prev K (two a b e) s) : atDegree K (two a b (raised e)) (s+1) := by
  obtain ⟨f,hf⟩ := get_optimal K a b e s
  obtain ⟨h,hp⟩ := best_upper hf.1 ih
  have hz := hf.2.2 (s+1) (by simp)
  have hu := lift_forms f s
  refine ⟨insertZ f,?_⟩
  rcases hp with hp | hp
  · rw [late_step K ht (collision_free ha hab he hb hp)]; omega
  · omega

private def shortStep (K : Type*) [Field K] :=
  ∀ {m a b s : ℕ} (e : Fin m → ℕ), 3 ≤ a → a ≤ b → (∀ i, b ≤ e i+1) → b ≤ s+1 → s+2 < a+b →
    prev K (two a b e) s → atDegree K (two a b (raised e)) (s+1)

private lemma sorted_step [Infinite K] (hh : shortStep K) {d : Fin (r+2) → ℕ}
    (hd : ∀ i, 3 ≤ d i) (hm : Monotone d) {s : ℕ}
    (ih : ∀ (D : Fin (r+2) → ℕ), (∀ i, 1 ≤ D i) → prev K D s) : atDegree K d (s+1) := by
  let a := d 0; let b := d (Fin.succ 0)
  let e := fun i : Fin r => d i.succ.succ - 1
  have ha : 3 ≤ a := hd _
  have hab : a ≤ b := hm (Fin.zero_le _)
  have he (i) : 1 ≤ e i := by unfold e; have := hd i.succ.succ; omega
  have hb (i) : b ≤ e i+1 := by
    have hh : b ≤ d i.succ.succ := hm (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
    unfold e; omega
  have hi := ih (two a b e) (by simp [two,Fin.forall_fin_succ,he,show 1 ≤ a by omega,show 1 ≤ b by omega])
  by_cases hs : b ≤ s+1
  · have eq : d = two a b (raised e) := by
      funext i; refine Fin.cases rfl (fun j => ?_) i; refine Fin.cases rfl (fun k => ?_) j
      change d k.succ.succ = d k.succ.succ - 1 + 1; have := hd k.succ.succ; omega
    rw [eq]
    by_cases ht : a+b ≤ s+2
    · exact late_upper (by omega) hab he hb ht hi
    exact hh e ha hab hb hs (by omega) hi
  apply few_active
  have hsub : (univ.filter fun i => d i ≤ s+1) ⊆ ({0} : Finset (Fin (r+2))) := by
    intro i hi; rw [mem_singleton]; by_contra hne
    have hbi : b ≤ d i := hm (by obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne; exact Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
    have := (mem_filter.mp hi).2; omega
  exact (card_le_card hsub).trans (by simp)

private theorem by_short [Infinite K] (hh : shortStep K) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i) : realizes K n d := by
  by_cases hb : n ≤ 2 ∨ r ≤ n
  · exact verified_cases K n r hn hn' d hd (by tauto)
  have : n = 3 := by omega
  subst n; refine from_upper ?_ hd (by omega)
  intro m D hD t
  induction t using Nat.strong_induction_on generalizing D with
  | h t ih =>
    intro hp
    by_cases hl : ∃ i, D i ≤ 2
    · obtain ⟨f,hf,he⟩ := verified_cases K 3 m (by decide) le_rfl D hD (by tauto)
      refine ⟨fun i => ⟨f i,hf i⟩,?_⟩
      unfold generated; dsimp only; rw [he,frobergTruncatedCoeff]; split <;> omega
    push Not at hl
    by_cases hs : #{i | D i ≤ t} ≤ 3
    · exact few_active K hs
    have hm : 4 ≤ m := by have h := card_filter_le univ (fun i => D i ≤ t); simp at h; omega
    have ht : 0 < t := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #{i | D i ≤ t} by omega)
      have := (mem_filter.mp hi).2; have := hD i; omega
    rcases m with _ | _ | m
    · omega
    · omega
    rcases t with _ | s
    · omega
    apply unpermute (Tuple.sort D)
    exact sorted_step hh (fun _ => hl _) (Tuple.monotone_sort D)
      (fun E hE u hu => ih u (by omega) E hE)
end Induction
section Counts
open Module LinearMap
private lemma cft_step (K : Type*) [Field K] (k u : ℕ) :
    finrank K (Cft K 3 (k+1) u) = finrank K (Cft K 3 k u) + (k+2-u) := by
  by_cases hu : u ≤ k
  · rw [Cft,ite_eq_left (by omega : u ≤ k+1),Cft,ite_eq_left hu,show k+1-u = k-u+1 by omega,height_succ,show k+2-u = k-u+2 by omega]
  have hz : finrank K (Cft K 3 k u) = 0 := Submodule.finrank_eq_zero.mpr (ite_eq_right hu)
  by_cases hv : u ≤ k+1
  · rw [hz,Cft,ite_eq_left hv,show k+1-u = 0 by omega,H,slice_rank,show k+2-u = 1 by omega]; rfl
  rw [hz,show finrank K (Cft K 3 (k+1) u) = 0 from Submodule.finrank_eq_zero.mpr (ite_eq_right hv)]; omega
private lemma twice_height (K : Type*) [Field K] (k : ℕ) :
    2 * finrank K (H K 3 k) = (k+1)*(k+2) := by
  induction k with
  | zero => rw [H,slice_rank]; rfl
  | succ k ih => rw [height_succ]; nlinarith
private lemma twice_cft (K : Type*) [Field K] (k u : ℕ) :
    2 * finrank K (Cft K 3 k u) = (k+1-u)*((k+1-u)+1) := by
  by_cases h : u ≤ k
  · rw [Cft,ite_eq_left h,twice_height,show k+1-u = k-u+1 by omega]
  rw [show finrank K (Cft K 3 k u) = 0 from Submodule.finrank_eq_zero.mpr (ite_eq_right h),show k+1-u = 0 by omega]
private lemma cof_two (K : Type*) [Field K] (k a b : ℕ) (e : Fin r → ℕ) :
    finrank K (Cof K 3 (two a b e) k) = finrank K (Cft K 3 k a) + (finrank K (Cft K 3 k b) + ∑ i, finrank K (Cft K 3 k (e i))) := by
  unfold Cof; rw [finrank_pi_fintype,Fin.sum_univ_succ,Fin.sum_univ_succ]; rfl
private lemma no_pairs {a b k : ℕ} {e : Fin r → ℕ} (hab : a ≤ b) (hb : ∀ i, b ≤ e i+1) (ht : k+3 < a+b) :
    ∀ i j, i ≠ j → k+1 < two a b e i + two a b e j := by
  intro i j h
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
  · contradiction
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
    · change _ < a+b; omega
    · change _ < a+e j; have := hb j; omega
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
    · change _ < b+a; omega
    · change _ < e i+a; have := hb i; omega
  · have h1 (i : Fin (r+1)) : b ≤ two a b e i.succ + 1 := by
      refine Fin.cases (show b ≤ b+1 by omega) (fun j => hb j) i
    have := h1 i; have := h1 j; omega
private lemma deficit_step (K : Type*) [Field K] {a b k : ℕ} {e : Fin r → ℕ}
    (hab : a ≤ b) (hb : ∀ i, b ≤ e i+1) (ht : k+3 < a+b) (hs : b ≤ k+2) :
    rawCoeff 3 (two a b (raised e)) (k+2) = rawCoeff 3 (two a b e) (k+1) + ↑(a+b-(k+3)) := by
  have hp : ∀ i j, i ≠ j → k+1 < e i + e j := by intro i j _; have := hb i; have := hb j; omega
  rw [raw_two,raw_two]; simp_rw [off_step K hp]; omega
set_option maxHeartbeats 800000 in
private lemma deficit_bound (K : Type*) [Field K] {a b k : ℕ} {e : Fin r → ℕ}
    (hab : a ≤ b) (hb : ∀ i, b ≤ e i+1) (ht : k+3 < a+b) (hs : b ≤ k+2)
    (hn : rawCoeff 3 (two a b e) (k+1) < 0) :
    rawCoeff 3 (two a b (raised e)) (k+2) ≤ rawCoeff 3 (two a b e) k := by
  let p := k+3-a; let q := k+3-b; let z := a+b-(k+3); let S := ∑ i, (k+2-e i)
  have hq : 1 ≤ q := by unfold q; omega
  have hp : 1 ≤ p := by unfold p; omega
  have hz : 1 ≤ z := by unfold z; omega
  have heq : k+3 = p+q+z := by unfold p q z; omega
  have he : k+2-a+1 = p := by unfold p; omega
  have he' : k+2-b+1 = q := by unfold q; omega
  have hsum : 2 * (∑ i, finrank K (Cft K 3 (k+1) (e i))) ≤ S * (q+1) := by
    unfold S; rw [mul_sum,sum_mul]; apply sum_le_sum; intro i _
    rw [twice_cft]; exact Nat.mul_le_mul_left _ (by unfold q; have := hb i; omega)
  have hpairs := no_pairs hab hb ht
  rw [deficit_step K hab hb ht hs,raw_no_pair K 3 hpairs,raw_no_pair K 3 (fun i j h => Nat.lt_of_succ_lt (hpairs i j h))]
  rw [raw_no_pair K 3 hpairs,cof_two] at hn
  have hlt : finrank K (H K 3 (k+1)) < finrank K (Cft K 3 (k+1) a) + (finrank K (Cft K 3 (k+1) b) + ∑ i, finrank K (Cft K 3 (k+1) (e i))) := by omega
  have hsub := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 2 by decide)
  rw [mul_add,mul_add,twice_height,twice_cft,twice_cft,he,he'] at hsub
  have hS : 2*z < S := by
    by_contra! hc
    have hsmall := hsum.trans (Nat.mul_le_mul_right (q+1) hc)
    have hA : (k+2)*(k+1+2) + (p+q+z) = (p+q+z)^2 := by rw [← heq]; ring
    nlinarith [congrArg (fun w : ℕ => w*p) he, congrArg (fun w : ℕ => w*q) he',
      Nat.mul_le_mul_right z hp, Nat.mul_le_mul_right z hz]
  have heS : ∑ i, finrank K (Cft K 3 (k+1) (e i)) = (∑ i, finrank K (Cft K 3 k (e i))) + S := by
    simp_rw [cft_step]; rw [sum_add_distrib]
  rw [cof_two,cof_two,heS,cft_step,cft_step,height_succ]; unfold z at hS; omega
end Counts
section Transfer
open Module LinearMap Filter
variable {E V W D : Type*} [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D] [FiniteDimensional K D] [FiniteDimensional K W]
private lemma transfer [Infinite K] (M : E →ₗ[K] V →ₗ[K] W) (f : E) (J : D →ₗ[K] V)
    (hJ : ∀ v, M f (J v) = 0) (p : ℕ)
    (hsmall : ∀ S : Submodule K D, (∀ v ∈ S, ¬ ∀ w : W, ∃ g, w - M g (J v) ∈ LinearMap.range (M f)) → finrank K S ≤ p) :
    ∃ g, finrank K W - finrank K (LinearMap.range (M g)) ≤
      (finrank K W - finrank K (LinearMap.range (M f))) + p - finrank K D := by
  classical
  let A := M f; let U := LinearMap.range A; let π := U.mkQ
  let L (g : E) := π.comp ((M g).comp J)
  let R (g : E) := finrank K (LinearMap.range (L g))
  let S := (Finset.range (finrank K D + 1)).filter (fun i => ∃ g, R g = i)
  have mem (g) : R g ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (L g).finrank_range_le),g,rfl⟩
  have hs : S.Nonempty := ⟨_,mem f⟩
  obtain ⟨g,hg⟩ := (mem_filter.mp (S.max'_mem hs)).2
  have opt (b : E) (c : K) : finrank K (LinearMap.range (c • L g + L b)) ≤ R g := by
    have e : c • L g + L b = L (c • g + b) := by ext v; simp [L]
    rw [e]; exact (le_max' S _ (mem _)).trans_eq hg.symm
  let T := U ⊔ (ker A).map (M g)
  have he : T ⊓ ker π = U := by
    rw [show ker π = U from Submodule.ker_mkQ U,inf_eq_right.mpr (show U ≤ T from le_sup_left)]
  have hle : LinearMap.range (L g) ≤ T.map π := by
    rintro _ ⟨v,rfl⟩; exact ⟨_,Submodule.mem_sup_right ⟨J v,hJ v,rfl⟩,rfl⟩
  have hdim := rank_restrict π T; rw [he] at hdim
  have hR : R g + finrank K U ≤ finrank K T := (Nat.add_le_add (Submodule.finrank_mono hle) le_rfl).trans_eq hdim
  obtain ⟨c,hc⟩ := (pencil A (M g)).exists
  refine ⟨c • f + g,?_⟩; rw [map_add,map_smul]
  have htotal : R g + finrank K U ≤ finrank K (LinearMap.range (c • M f + M g)) := hR.trans hc
  change finrank K W - _ ≤ (finrank K W - finrank K U) + p - finrank K D
  by_cases h : Function.Surjective (L g)
  · have hq : R g + finrank K U = finrank K W := by
      unfold R; rw [range_eq_top.mpr h,finrank_top]; exact U.finrank_quotient_add_finrank
    omega
  have hker : finrank K (ker (L g)) ≤ p := by
    apply hsmall; intro v hv he'; apply h; intro w
    obtain ⟨u,rfl⟩ := U.mkQ_surjective w
    obtain ⟨b,hb⟩ := he' u
    have heq : U.mkQ u = L b v := sub_eq_zero.mp (by
      change U.mkQ u - U.mkQ (M b (J v)) = 0; rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr hb)
    rw [heq]; exact tangent (L g) (L b) (opt b) ⟨v,hv,rfl⟩
  have hn : R g + finrank K (ker (L g)) = finrank K D := (L g).finrank_range_add_finrank_ker
  omega
end Transfer
section Relation
open Module LinearMap
local notation "Z" => (X (0 : Fin 3) : Poly K 3)
private noncomputable def triple {a b k : ℕ} (p : Poly K 3) (hp : p ∈ H K 3 k)
    (u : Cft K 3 (k+1) a) (v : Cft K 3 (k+1) b) : Cof K 3 ![1,a,b] (k+1) :=
  Fin.cons (α := fun i => ↥(Cft K 3 (k+1) (![1,a,b] i))) ⟨p,by simpa [Cft] using hp⟩
    (Fin.cons (α := fun i => ↥(Cft K 3 (k+1) (![a,b] i))) u
      (Fin.cons (α := fun i => ↥(Cft K 3 (k+1) (![b] i))) v (fun i => i.elim0)))
private lemma triple_eq {a b k : ℕ} {e : Fin r → ℕ} (f : Forms K 3 (two a b e))
    (p : Poly K 3) (hp : p ∈ H K 3 k) (u : Cft K 3 (k+1) a) (v : Cft K 3 (k+1) b) :
    (mac K 3 ![1,a,b] (k+1) (front f) (triple p hp u v)).val =
      p*Z + u.val*(f 0).val + v.val*(f (Fin.succ 0)).val := by
  change (∑ i, (triple p hp u v i).val * (front f i).val) = _
  rw [Fin.sum_univ_three]; rfl

set_option maxHeartbeats 700000 in
private lemma front_div {a b k : ℕ} {e : Fin r → ℕ} {f : Forms K 3 (two a b e)}
    (hf : optimal f (k+1)) (hab : a ≤ b) (hs : b ≤ k+2) (ht : k+3 < a+b)
    (u : Cft K 3 (k+1) a) (v : Cft K 3 (k+1) b)
    (hd : Z ∣ u.val*(f 0).val + v.val*(f (Fin.succ 0)).val) : Z ∣ u.val ∧ Z ∣ v.val := by
  let A := mac K 3 ![1,a,b] (k+1) (front f)
  let D := ↥(Cft K 3 k a) × ↥(Cft K 3 k b)
  let P (w : D) := -(w.1.val*(f 0).val + w.2.val*(f (Fin.succ 0)).val)
  have hP (w) : P w ∈ H K 3 k := (H K 3 k).neg_mem ((H K 3 k).add_mem
    (mulCft w.1.property (f 0).property) (mulCft w.2.property (f (Fin.succ 0)).property))
  let L : D →ₗ[K] Cof K 3 ![1,a,b] (k+1) := {
    toFun := fun w => triple (P w) (hP w) ⟨Z*w.1.val,multZ w.1.property⟩ ⟨Z*w.2.val,multZ w.2.property⟩
    map_add' := by
      intro w y; funext i; apply Subtype.ext; fin_cases i
      · change -((w.1.val+y.1.val)*(f 0).val + (w.2.val+y.2.val)*(f (Fin.succ 0)).val) = P w + P y; unfold P; ring
      · change Z*(w.1.val+y.1.val) = Z*w.1.val + Z*y.1.val; ring
      · change Z*(w.2.val+y.2.val) = Z*w.2.val + Z*y.2.val; ring
    map_smul' := by
      intro c w; funext i; apply Subtype.ext; fin_cases i
      · change -((c • w.1.val)*(f 0).val + (c • w.2.val)*(f (Fin.succ 0)).val) = c • P w; unfold P; rw [smul_mul_assoc,smul_mul_assoc,← smul_add,smul_neg]
      · change Z*(c • w.1.val) = c • (Z*w.1.val); rw [mul_smul_comm]
      · change Z*(c • w.2.val) = c • (Z*w.2.val); rw [mul_smul_comm] }
  have hi : Function.Injective L := by
    intro w y he; apply Prod.ext
    · exact Subtype.ext (mul_left_cancel₀ (X_ne_zero (0 : Fin 3)) (show Z*w.1.val = Z*y.1.val from congrArg Subtype.val (congrFun he 1)))
    · exact Subtype.ext (mul_left_cancel₀ (X_ne_zero (0 : Fin 3)) (show Z*w.2.val = Z*y.2.val from congrArg Subtype.val (congrFun he 2)))
  have eq : LinearMap.range L = ker A := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w,rfl⟩; rw [mem_ker]; apply Subtype.ext
      change (mac K 3 ![1,a,b] (k+1) (front f) (triple (P w) (hP w) ⟨Z*w.1.val,multZ w.1.property⟩ ⟨Z*w.2.val,multZ w.2.property⟩)).val = _; rw [triple_eq]; change P w*Z + Z*w.1.val*(f 0).val + Z*w.2.val*(f (Fin.succ 0)).val = 0
      unfold P; ring
    rw [finrank_range_of_inj hi]; unfold D; rw [finrank_prod]
    have h := hf.2.2 (k+1) (by simp)
    unfold quotientHilbertFunction generated at h; rw [mac_rank] at h
    change finrank K (H K 3 (k+1)) - finrank K (LinearMap.range A) ≤ a+b-(k+2) at h
    have hdA := A.finrank_range_add_finrank_ker
    have hc : finrank K (Cof K 3 ![1,a,b] (k+1)) = finrank K (H K 3 k) + finrank K (Cft K 3 (k+1) a) + finrank K (Cft K 3 (k+1) b) := by
      unfold Cof; rw [finrank_pi_fintype,Fin.sum_univ_three]; change finrank K (Cft K 3 (k+1) 1) + finrank K (Cft K 3 (k+1) a) + finrank K (Cft K 3 (k+1) b) = _
      rw [show Cft K 3 (k+1) 1 = H K 3 k by simp [Cft]]
    rw [hc,cft_step,cft_step] at hdA; rw [height_succ] at h; omega
  obtain ⟨w,hw⟩ := hd
  have hp : (u.val*(f 0).val + v.val*(f (Fin.succ 0)).val).IsHomogeneous (k+1) :=
    (mulCft u.property (f 0).property).add (mulCft v.property (f (Fin.succ 0)).property)
  obtain ⟨c,hc,ec⟩ := projectCft (t := k+1) w (isHomogeneous_X K (0 : Fin 3))
  have he := congrArg (homogeneousComponent (k+1)) hw
  rw [homogeneousComponent_of_mem hp,ite_eq_left rfl,mul_comm Z,ec] at he
  have hc' : -c ∈ H K 3 k := (H K 3 k).neg_mem (by simpa [Cft] using hc)
  have hm : triple (-c) hc' u v ∈ ker A := by
    rw [mem_ker]; apply Subtype.ext; unfold A; rw [triple_eq]; change _ = (0 : Poly K 3); linear_combination he
  rw [← eq] at hm; obtain ⟨y,ey⟩ := hm
  exact ⟨⟨y.1.val,(congrArg Subtype.val (congrFun ey 1)).symm⟩,⟨y.2.val,(congrArg Subtype.val (congrFun ey 2)).symm⟩⟩
end Relation
section Restriction
open Module LinearMap
local notation "Z" => (X (0 : Fin 3) : Poly K 3)
private lemma divide_cof {k u : ℕ} (p : Cft K 3 (k+1) u) (hd : Z ∣ p.val) :
    ∃ q : Cft K 3 k u, Z*q.val = p.val := by
  by_cases h : u ≤ k+1
  · have hp := (getCft p.property).1 h
    obtain ⟨w,hw⟩ := hd
    obtain ⟨v,hv,ev⟩ := projectCft (t := k+1-u) w (isHomogeneous_X K (0 : Fin 3))
    have he := congrArg (homogeneousComponent (k+1-u)) hw
    rw [homogeneousComponent_of_mem (show p.val.IsHomogeneous (k+1-u) from hp),ite_eq_left rfl,mul_comm Z,ev] at he
    have eq : Cft K 3 (k+1-u) 1 = Cft K 3 k u := by
      unfold Cft; split_ifs <;> first | rfl | omega | congr 1; omega
    rw [eq] at hv; exact ⟨⟨v,hv⟩,by rw [he,mul_comm]⟩
  exact ⟨0,by rw [(getCft p.property).2 h]; simp⟩

private lemma rel_small {k : ℕ} {d : Fin r → ℕ} (f : Forms K 3 d) (S : Submodule K (ker (mac K 3 d (k+1) f)))
    (hd : ∀ v ∈ S, ∀ i, Z ∣ (v.val i).val) :
    finrank K S ≤ finrank K (ker (mac K 3 d k f)) := by
  let A := mac K 3 d k f; let B := mac K 3 d (k+1) f
  let L : Cof K 3 d k →ₗ[K] Cof K 3 d (k+1) := {
    toFun := fun v i => ⟨Z*(v i).val,multZ (v i).property⟩
    map_add' := by intros; funext i; apply Subtype.ext; simp [mul_add]
    map_smul' := by intros; funext i; apply Subtype.ext; simp }
  have hle : S.map (ker B).subtype ≤ (ker A).map L := by
    rintro _ ⟨v,hv,rfl⟩
    choose q hq using fun i => divide_cof (v.val i) (hd v hv i)
    refine ⟨q,?_,by funext i; exact Subtype.ext (hq i)⟩
    change A q = 0; apply Subtype.ext
    change (∑ i, (q i).val*(f i).val) = 0
    apply mul_left_cancel₀ (X_ne_zero (0 : Fin 3))
    rw [mul_zero,mul_sum]; simp_rw [← mul_assoc,hq]
    exact congrArg Subtype.val (show B v.val = 0 from v.property)
  have hb := Submodule.finrank_mono hle
  rw [← (Submodule.equivMapOfInjective (ker B).subtype (ker B).subtype_injective S).finrank_eq] at hb
  exact hb.trans (Submodule.finrank_map_le _ _)

private lemma rel_div {a b k : ℕ} {e : Fin r → ℕ} {f : Forms K 3 (two a b e)}
    (hf : optimal f (k+1)) (hab : a ≤ b) (hs : b ≤ k+2) (ht : k+3 < a+b)
    (v : ker (mac K 3 (two a b e) (k+1) f)) (hd : ∀ i : Fin r, Z ∣ (v.val i.succ.succ).val) :
    ∀ i, Z ∣ (v.val i).val := by
  have he : (∑ i, (v.val i).val * (f i).val) = 0 := congrArg Subtype.val v.property
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,← add_assoc] at he
  have hh := front_div hf hab hs ht (v.val 0) (v.val (Fin.succ 0)) (by
    rw [eq_neg_of_add_eq_zero_left he]; exact dvd_neg.mpr (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hd i) _))
  intro i; exact Fin.cases hh.1 (Fin.cases hh.2 hd) i

private noncomputable def liftRel {a b s : ℕ} {e : Fin r → ℕ} (f : Forms K 3 (two a b e)) :
    ker (mac K 3 (two a b e) s f) →ₗ[K] Cof K 3 (two a b (raised e)) (s+1) where
  toFun v i := ⟨if i.val < 2 then Z*(v.val i).val else (v.val i).val, by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
    · exact multZ (v.val 0).property
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
    · exact multZ (v.val (Fin.succ 0)).property
    rw [ite_eq_right (by simp : ¬ i.succ.succ.val < 2)]
    change _ ∈ Cft K 3 (s+1) (e i+1)
    rw [show Cft K 3 (s+1) (e i+1) = Cft K 3 s (e i) by simp [Cft]]
    exact (v.val i.succ.succ).property⟩
  map_add' := by intros; funext i; apply Subtype.ext; simp only [Submodule.coe_add,Pi.add_apply]; split <;> simp [mul_add]
  map_smul' := by intros; funext i; apply Subtype.ext; simp only [Submodule.coe_smul_of_tower,Pi.smul_apply]; split <;> simp

private lemma lifted_zero {a b s : ℕ} {e : Fin r → ℕ} (f : Forms K 3 (two a b e))
    (v : ker (mac K 3 (two a b e) s f)) :
    mac K 3 (two a b (raised e)) (s+1) (insertZ f) (liftRel f v) = 0 := by
  have he : (∑ i, (v.val i).val*(f i).val) = 0 := congrArg Subtype.val v.property
  apply Subtype.ext; change (∑ i, (liftRel f v i).val*(insertZ f i).val) = 0
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at he ⊢
  have ht (i : Fin r) : (liftRel f v i.succ.succ).val * (insertZ f i.succ.succ).val =
      Z * ((v.val i.succ.succ).val*(f i.succ.succ).val) := by
    change (v.val i.succ.succ).val * ((f i.succ.succ).val*Z) = _
    ring
  simp_rw [ht]; rw [← mul_sum]
  change Z*(v.val 0).val*(f 0).val + (Z*(v.val (Fin.succ 0)).val*(f (Fin.succ 0)).val + _) = 0
  rw [mul_assoc,mul_assoc,← mul_add,← mul_add,he,mul_zero]
end Restriction
section VariationFill
open Module LinearMap
local notation "Z" => (X (0 : Fin 3) : Poly K 3)
private lemma in_mac {d : Fin r → ℕ} (f : Forms K 3 d) (t : ℕ) (p : H K 3 t) (h : p.val ∈ generated f) :
    p ∈ LinearMap.range (mac K 3 d t f) := by
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  choose w hw he using fun i => projectCft (t := t) (v i) (show (f i).val.IsHomogeneous (d i) from (f i).property)
  refine ⟨fun i => ⟨w i,hw i⟩,Subtype.ext ?_⟩
  have hh := congrArg (homogeneousComponent t) hv
  rw [map_sum,homogeneousComponent_of_mem (m := t) p.property,ite_eq_left rfl] at hh
  simp_rw [he] at hh; exact hh

private lemma z_mem {a b s : ℕ} {e : Fin r → ℕ} {f : Forms K 3 (two a b e)}
    (h : qHF (generated f) s = 0) (q : Poly K 3) : homogeneousComponent (s+1) (q*Z) ∈ generated (insertZ f) := by
  let I := generated (insertZ f)
  have hm (i) : Z*(f i).val ∈ I := by
    have hm' (k) : (insertZ f k).val ∈ I := Ideal.subset_span ⟨k,rfl⟩
    refine Fin.cases (Ideal.mul_mem_left _ _ (hm' 0)) (fun j => ?_) i
    refine Fin.cases (Ideal.mul_mem_left _ _ (hm' (Fin.succ 0))) (fun k => ?_) j
    rw [mul_comm]; exact hm' k.succ.succ
  obtain ⟨w,hw,he⟩ := projectCft (t := s+1) q (isHomogeneous_X K (0 : Fin 3))
  have hi : w ∈ generated f := (zero_iff _ _).mp h (by simpa [Cft] using hw)
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hi
  rw [he,mul_comm,← hv,mul_sum]
  exact I.sum_mem (fun i _ => by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (hm i))

set_option maxHeartbeats 800000 in
private lemma vary_full [Infinite K] {a b k : ℕ} {e : Fin r → ℕ} {f : Forms K 3 (two a b e)}
    (hf : optimal f (k+1)) (hab : a ≤ b) (hb : ∀ i, b ≤ e i+1) (ht : k+3 < a+b)
    (hz : qHF (generated f) (k+1) = 0) (v : ker (mac K 3 (two a b e) (k+1) f)) (i : Fin r)
    (hn : ¬ Z ∣ (v.val i.succ.succ).val) :
    ∀ w : H K 3 (k+2), ∃ g, w - mac K 3 (two a b (raised e)) (k+2) g (liftRel f v) ∈
      LinearMap.range (mac K 3 (two a b (raised e)) (k+2) (insertZ f)) := by
  let h := (v.val i.succ.succ).val
  have hp : h ∈ Cft K 3 (k+1) (e i) := (v.val i.succ.succ).property
  have hu : e i ≤ k+1 := by
    by_contra h'; apply hn; change Z ∣ h; rw [(getCft hp).2 h']; exact dvd_zero _
  have hy : h.IsHomogeneous (k+1-e i) := (getCft hp).1 hu
  have hN := hf.2.2 (a+b-1) (by simp)
  rw [front_eq] at hN
  have hN' := (zero_iff _ _).mp (Nat.eq_zero_of_le_zero (hN.trans (by omega)))
  have hh := binary_fill (t := k+2) (a := a) (b := b) (f := (f 0).val) (g := (f (Fin.succ 0)).val)
    (f 0).property (f (Fin.succ 0)).property hy hn (by have := hb i; omega) (by have := hb i; omega) (by omega) hN'
  intro w
  obtain ⟨p,u,hu',ew⟩ := Ideal.mem_span_insert.mp (show w.val ∈ Ideal.span ({(f 0).val,(f (Fin.succ 0)).val,Z,h} : Set (Poly K 3)) from hh w.property)
  obtain ⟨q,y,hy',eu⟩ := Ideal.mem_span_insert.mp hu'
  obtain ⟨c,d,ey⟩ := Ideal.mem_span_pair.mp hy'
  rw [eu,← ey] at ew
  obtain ⟨D,hD,eD⟩ := projectCft (t := k+2) d hy
  have hD' : D ∈ H K 3 (e i+1) := by
    rw [Cft,ite_eq_left (by omega : k+1-e i ≤ k+2),show k+2-(k+1-e i) = e i+1 by omega] at hD; exact hD
  let F := two a b (raised e)
  let g : Forms K 3 F := Pi.single i.succ.succ ⟨D,hD'⟩
  have hvar : (mac K 3 F (k+2) g (liftRel f v)).val = D*h := by
    change (∑ j, (liftRel f v j).val*(g j).val) = _
    rw [sum_eq_single_of_mem i.succ.succ (mem_univ _)]
    · have hg : (g i.succ.succ).val = D := by simp [g]
      rw [hg,mul_comm]; congr 1
    · intro j _ hj; simp [g,hj]
  refine ⟨g,in_mac _ _ _ ?_⟩
  have he := congrArg (homogeneousComponent (k+2)) ew
  rw [homogeneousComponent_of_mem (m := k+2) w.property,ite_eq_left rfl,map_add,map_add,map_add,eD] at he
  let I := generated (insertZ f)
  have h1 : (f 0).val ∈ I := Ideal.subset_span ⟨0,rfl⟩
  have h2 : (f (Fin.succ 0)).val ∈ I := Ideal.subset_span ⟨Fin.succ 0,rfl⟩
  change w.val - (mac K 3 F (k+2) g (liftRel f v)).val ∈ I
  rw [hvar,he,add_sub_assoc,add_sub_assoc,add_sub_cancel_right]
  exact I.add_mem (homogeneous_gen _ _ _ (Ideal.mul_mem_left I p h1))
    (I.add_mem (homogeneous_gen _ _ _ (Ideal.mul_mem_left I q h2)) (z_mem hz _))
end VariationFill
section Finish
open Module LinearMap
private lemma ker_size {d : Fin r → ℕ} {s : ℕ} (f : Forms K 3 d) (hp : ∀ i j, i ≠ j → s < d i + d j)
    (hf : qHF (generated f) s ≤ (rawCoeff 3 d s).toNat) :
    finrank K (ker (mac K 3 d s f)) = (-rawCoeff 3 d s).toNat := by
  rw [raw_no_pair K 3 hp] at hf ⊢
  unfold quotientHilbertFunction generated at hf; rw [mac_rank] at hf
  have := (mac K 3 d s f).finrank_range_add_finrank_ker
  have := Submodule.finrank_le (LinearMap.range (mac K 3 d s f))
  unfold H at *; omega
private lemma arithmetic_end {v r₁ r₂ : ℤ} {u z : ℕ}
    (hn : ¬ 0 ≤ r₁) (eq : v = r₁ + (z : ℤ)) (hd : v ≤ r₂) (hu : u ≤ z) :
    u + (-r₂).toNat - (-r₁).toNat ≤ v.toNat := by omega
set_option maxHeartbeats 4000000 in
private lemma prove_short (K : Type*) [Field K] [Infinite K] : shortStep K := by
  intro m a b s e ha hab hb hs ht ih
  rcases s with _ | k
  · omega
  change b ≤ k+2 at hs
  change k+3 < a+b at ht
  change atDegree K (two a b (raised e)) (k+2)
  obtain ⟨f,hf⟩ := get_optimal K a b e (k+1)
  have h1 := (best_upper hf.1 ih).1
  have h2 : qHF (generated f) k ≤ (rawCoeff 3 (two a b e) k).toNat :=
    (best_upper (s := k) hf.2.1 (fun u hu => ih u (by omega))).1
  have eq := deficit_step K hab hb ht hs
  have hu : qHF (generated (insertZ f)) (k+2) ≤ qHF (generated f) (k+1) + qHF (generated (front f)) (k+2) := lift_forms f (k+1)
  have hfr : qHF (generated (front f)) (k+2) ≤ a+b-(k+3) := hf.2.2 (k+2) (by simp)
  by_cases hn : 0 ≤ rawCoeff 3 (two a b e) (k+1)
  · refine ⟨insertZ f,?_⟩; rw [eq]; exact hu.trans ((Nat.add_le_add h1 hfr).trans (by omega))
  have hz : qHF (generated f) (k+1) = 0 := by omega
  have hp := no_pairs hab hb ht
  have hk1 := ker_size f hp h1
  have hk2 := ker_size f (fun i j h => Nat.lt_of_succ_lt (hp i j h)) h2
  have hd := deficit_bound K hab hb ht hs (lt_of_not_ge hn)
  let M := mac K 3 (two a b (raised e)) (k+2)
  let p := finrank K (ker (mac K 3 (two a b e) k f))
  have hsmall : ∀ S : Submodule K (ker (mac K 3 (two a b e) (k+1) f)),
      (∀ v ∈ S, ¬ ∀ w : H K 3 (k+2), ∃ g, w - M g (liftRel f v) ∈ LinearMap.range (M (insertZ f))) → finrank K S ≤ p := by
    intro S hS; apply rel_small f S
    intro v hv; apply rel_div hf hab hs ht v
    intro i; by_contra hi; exact hS v hv (vary_full hf hab hb ht hz v i hi)
  obtain ⟨g,hg⟩ := transfer (K := K) (E := Forms K 3 (two a b (raised e))) (V := Cof K 3 (two a b (raised e)) (k+2))
    (W := ↥(H K 3 (k+2))) (D := ↥(ker (mac K 3 (two a b e) (k+1) f)))
    M (insertZ f) (liftRel (s := k+1) f) (lifted_zero (s := k+1) f) p hsmall
  have hg' : qHF (generated g) (k+2) ≤ qHF (generated (insertZ f)) (k+2) + p -
      finrank K (ker (mac K 3 (two a b e) (k+1) f)) := by
    unfold quotientHilbertFunction generated; rw [mac_rank,mac_rank]; exact hg
  unfold p at hg'; rw [hk1,hk2] at hg'
  rw [hz,zero_add] at hu
  exact ⟨g,hg'.trans (arithmetic_end hn eq hd (hu.trans hfr))⟩
end Finish

theorem anick_three_variables_proof
    (K : Type*) [Field K] [Infinite K]
    (n r : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j) :
    ∃ f : Fin r → MvPolynomial (Fin n) K,
      (∀ j, (f j).IsHomogeneous (d j)) ∧
      ∀ t : ℕ,
        quotientHilbertFunction (Ideal.span (Set.range f)) t =
          frobergTruncatedCoeff n d t := by
  exact by_short (prove_short K) hn1 hn3 d hd
end FrobergConjecture
