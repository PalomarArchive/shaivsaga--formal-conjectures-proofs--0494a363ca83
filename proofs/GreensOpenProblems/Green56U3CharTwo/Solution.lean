/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/-- The multiplicative derivative $\Delta_h f(x) = f(x) \overline{f(x+h)}$. -/
noncomputable def multiplicativeDerivative {G : Type*} [AddGroup G] (h : G) (f : G → ℂ) : G → ℂ :=
  fun x ↦ f x * star (f (x + h))

namespace Green56

noncomputable def iterDeriv {G : Type*} [AddCommGroup G] :
    (k : ℕ) → (Fin k → G) → (G → ℂ) → (G → ℂ)
  | 0, _, f => f
  | k + 1, h, f => multiplicativeDerivative (h 0) (iterDeriv k (Fin.tail h) f)

noncomputable def gowersNormPow {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (f : G → ℂ) :
    ℝ :=
  (((Fintype.card G : ℂ) ^ (k + 1))⁻¹ * ∑ x : G, ∑ h : Fin k → G, iterDeriv k h f x).re

noncomputable def phaseCorrelation (p n : ℕ) [Fact p.Prime] (f : 𝔽 p n → ℂ)
    (ψ : MvPolynomial (Fin n) (ZMod p)) : ℝ :=
  ‖(1 / (p ^ n : ℂ)) * ∑ x : 𝔽 p n, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

end Green56
end

namespace Green56

open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
-- Finite laws, entropy, and conditioning
open Real (negMulLog log)
private def simplex (I : Type) [Fintype I] : Set (I → ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1}
local notation "𝒟" => simplex
local instance {I : Type} [Fintype I] : DFunLike (𝒟 I) I (fun _ => ℝ) where
  coe p := p.1
  coe_injective _ _ h := Subtype.ext h
private lemma simplex_nonneg {I : Type} [Fintype I] (p : 𝒟 I) (i : I) : 0 ≤ p i := p.2.1 i
@[simp] private lemma simplex_sum_eq_one {I : Type} [Fintype I] (p : 𝒟 I) : ∑ i, p i = 1 := p.2.2
local instance {I : Type} [Fintype I] [Nonempty I] : Nonempty (𝒟 I) := by
  let i₀ : I := Classical.arbitrary I
  exact ⟨⟨fun i => if i = i₀ then 1 else 0, fun i => by dsimp; split <;> norm_num, by simp⟩⟩
local instance {I : Type} [Fintype I] : CompactSpace (𝒟 I) := by
  rw [← isCompact_iff_compactSpace]
  have hsub : simplex I ⊆ Set.Icc (0 : I → ℝ) (fun _ => 1) := by
    intro f ⟨h0, hs⟩
    refine ⟨h0, fun i => ?_⟩
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have hcl : IsClosed (simplex I) := by
    have h1 : IsClosed {f : I → ℝ | ∀ x, 0 ≤ f x} := by
      have heq : {f : I → ℝ | ∀ x, 0 ≤ f x} = ⋂ x : I, {f : I → ℝ | 0 ≤ f x} := by ext f; simp
      rw [heq]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {f : I → ℝ | ∑ x, f x = 1} :=
      isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
    exact h1.inter h2
  exact isCompact_Icc.of_isClosed_subset hcl hsub
variable {I J K L M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M]
private def E (p : 𝒟 I) (f : I → ℝ) := ∑ i, p i * f i
private def H (p : 𝒟 I) := ∑ i, negMulLog (p i)
private def law (p : 𝒟 I) (X : I → J) : 𝒟 J :=
  ⟨fun j ↦ E p fun i ↦ if X i = j then 1 else 0, fun j ↦ sum_nonneg fun i _ ↦
    mul_nonneg (p.2.1 i) (by dsimp; split <;> simp), by unfold E; rw [sum_comm]; simp⟩
private def ent (p : 𝒟 I) (X : I → J) := H (law p X)
private def joint (p : 𝒟 I) (q : I → 𝒟 J) : 𝒟 (I × J) :=
  ⟨fun z ↦ p z.1 * q z.1 z.2, fun _ ↦ mul_nonneg (p.2.1 _) ((q _).2.1 _), by
    simp [Fintype.sum_prod_type, ← mul_sum]⟩
private def prod (p : 𝒟 I) (q : 𝒟 J) := joint p fun _ ↦ q
local infixr:70 " ⊗ₚ " => prod
private lemma Econst (p : 𝒟 I) (c : ℝ) : E p (fun _ ↦ c) = c := by simp [E, ← sum_mul]
private lemma Em (p : 𝒟 I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : E p f ≤ E p g :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (p.2.1 i)
private lemma Ecomm (p : 𝒟 I) (q : 𝒟 J) (f : I → J → ℝ) :
    E p (fun i ↦ E q (f i)) = E q (fun j ↦ E p fun i ↦ f i j) := by
  simp only [E, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..
private lemma Eadd (p : 𝒟 I) (f g : I → ℝ) :
    E p (fun i ↦ f i + g i) = E p f + E p g := by simp [E, mul_add, sum_add_distrib]
private lemma Ej (p : 𝒟 I) (q : I → 𝒟 J) (f : I × J → ℝ) :
    E (joint p q) f = E p fun i ↦ E (q i) fun j ↦ f (i,j) := by
  change ∑ z : I × J, p z.1 * q z.1 z.2 * f z = _; simp only [Fintype.sum_prod_type, E, mul_sum, mul_assoc]
private lemma Ep (p : 𝒟 I) (q : 𝒟 J) (f : I × J → ℝ) : E (p ⊗ₚ q) f = E p fun i ↦ E q fun j ↦ f (i,j) := Ej ..
private lemma Elaw (p : 𝒟 I) (X : I → J) (f : J → ℝ) : E (law p X) f = E p (fun i ↦ f (X i)) := by
  change ∑ j, (∑ i, p i * if X i = j then 1 else 0) * f j = _
  simp only [sum_mul]; rw [sum_comm]; simp [E, mul_ite, ite_mul]
private lemma lext {p q : 𝒟 I} (h : ∀ f, E p f = E q f) : p = q := by
  apply DFunLike.ext; intro i; simpa [E, mul_ite] using h (fun j ↦ if j = i then 1 else 0)
private lemma Hexp (p : 𝒟 I) : H p = E p (fun i ↦ -log (p i)) := by simp [H, E, Real.negMulLog]
private lemma heq (p : 𝒟 I) {X : I → J} {Y : I → K} (h : ∀ i j, X i = X j ↔ Y i = Y j) : ent p X = ent p Y := by
  unfold ent; rw [Hexp, Hexp, Elaw, Elaw]
  have e (i : I) : law p X (X i) = law p Y (Y i) := by
    change E p (fun j ↦ if X j = X i then 1 else 0) = E p (fun j ↦ if Y j = Y i then 1 else 0); simp_rw [h]
  simp_rw [e]
private lemma hid (p : 𝒟 I) : ent p id = H p := by rw [ent, show law p id = p from lext fun _ ↦ Elaw ..]
private lemma Hj (p : 𝒟 I) (q : I → 𝒟 J) : H (joint p q) = H p + E p (fun i ↦ H (q i)) := by
  change ∑ z : I × J, negMulLog (p z.1 * q z.1 z.2) = _
  simp [Fintype.sum_prod_type, Real.negMulLog_mul, sum_add_distrib, ← mul_sum, ← sum_mul, H, E]
private lemma Hp (p : 𝒟 I) (q : 𝒟 J) : H (p ⊗ₚ q) = H p + H q := by rw [prod, Hj, Econst]
private lemma chain (p : 𝒟 I) (q : I → 𝒟 J) (X : I → J → K) :
    ent (joint p q) (fun z ↦ (z.1, X z.1 z.2)) = H p + E p (fun i ↦ ent (q i) (X i)) := by
  have e : law (joint p q) (fun z ↦ (z.1, X z.1 z.2)) = joint p (fun i ↦ law (q i) (X i)) :=
    lext fun _ ↦ by simp only [Elaw, Ej]
  rw [ent, e, Hj]; rfl
private lemma disint (p : 𝒟 I) (X : I → J) (Y : I → K) [Nonempty K] :
    ∃ q : J → 𝒟 K, law p (fun i ↦ (X i, Y i)) = joint (law p X) q := by
  let r := law p (fun i ↦ (X i, Y i))
  let a := law p X
  have hs (j : J) : ∑ k, r (j,k) = a j := by
    have h : E r (fun z ↦ if z.1 = j then 1 else 0) = E a (fun x ↦ if x = j then 1 else 0) := by
      simp only [a, r, Elaw]
    simp only [E, Fintype.sum_prod_type] at h; rw [sum_comm] at h; simpa [mul_ite] using h
  have hk (j : J) : ∃ b : 𝒟 K, ∀ k, r (j,k) = a j * b k := by
    by_cases hj : a j = 0
    · refine ⟨Classical.arbitrary _, fun k ↦ ?_⟩
      rw [hj, zero_mul]
      exact le_antisymm ((single_le_sum (f := fun x ↦ r (j,x)) (fun x _ ↦ r.2.1 _) (mem_univ k)).trans
        ((hs j).le.trans hj.le)) (r.2.1 _)
    · exact ⟨⟨fun k ↦ r (j,k) / a j, fun k ↦ div_nonneg (r.2.1 _) (a.2.1 _),
        by rw [← sum_div, hs, div_self hj]⟩, fun k ↦ (mul_div_cancel₀ _ hj).symm⟩
  choose q hq using hk
  exact ⟨q, DFunLike.ext _ _ fun z ↦ hq z.1 z.2⟩
private lemma mix (p : 𝒟 I) (q : I → 𝒟 J) (r : 𝒟 J) (h : ∀ f, E p (fun i ↦ E (q i) f) = E r f) :
    E p (fun i ↦ H (q i)) ≤ H r ∧
    (E p (fun i ↦ H (q i)) = H r → ∀ i, p i ≠ 0 → q i = r) := by
  have he (j : J) : ∑ i, p i • q i j = r j := by simpa [E, mul_ite] using h (fun x ↦ if x = j then 1 else 0)
  have hj (j : J) (_ : j ∈ univ) : ∑ i, p i • negMulLog (q i j) ≤ negMulLog (r j) := by
    rw [← he]
    exact Real.concaveOn_negMulLog.le_map_sum (fun i _ ↦ p.2.1 i) p.2.2 (fun i _ ↦ (q i).2.1 j)
  have ht : E p (fun i ↦ H (q i)) = ∑ j, ∑ i, p i • negMulLog (q i j) := by
    simp only [E, H, mul_sum, smul_eq_mul]; rw [sum_comm]
  rw [ht]; refine ⟨sum_le_sum hj, fun ht' i hi ↦ DFunLike.ext _ _ fun j ↦ ?_⟩
  have heq := (sum_eq_sum_iff_of_le hj).mp ht' j (mem_univ _)
  rw [← he] at heq ⊢
  exact (Real.strictConcaveOn_negMulLog.map_sum_eq_iff' (fun i _ ↦ p.2.1 i)
    p.2.2 (fun i _ ↦ (q i).2.1 j)).mp heq.symm i (mem_univ _) hi
private lemma subadd (p : 𝒟 I) (X : I → J) (Y : I → K) [Nonempty K] :
    ent p (fun i ↦ (X i, Y i)) ≤ ent p X + ent p Y := by
  obtain ⟨q,hq⟩ := disint p X Y
  unfold ent; rw [hq, Hj]; refine add_le_add le_rfl (mix _ _ _ ?_).1; intro f
  have e := congrArg (fun r ↦ E r (fun z ↦ f z.2)) hq
  simp only [Elaw, Ej] at e
  simpa only [Elaw] using e.symm
private lemma submod (p : 𝒟 I) (X : I → J) (Y : I → K) (Z : I → L) [Nonempty J] [Nonempty K] :
    ent p (fun i ↦ (Z i, X i, Y i)) + ent p Z ≤
    ent p (fun i ↦ (Z i, X i)) + ent p (fun i ↦ (Z i, Y i)) := by
  obtain ⟨q,hq⟩ := disint p Z (fun i ↦ (X i,Y i))
  have e {A : Type} [Fintype A] (f : J × K → A) :
      ent p (fun i ↦ (Z i, f (X i, Y i))) = H (law p Z) + E (law p Z) (fun z ↦ ent (q z) f) := by
    rw [← chain (law p Z) q (fun _ ↦ f), ← hq]; unfold ent; exact congrArg H (lext fun _ ↦ by simp only [Elaw])
  have h := Em (law p Z) (fun z ↦ subadd (q z) Prod.fst Prod.snd)
  change E _ (fun z ↦ ent (q z) id) ≤ _ at h; rw [Eadd] at h; simp only [hid] at h
  rw [e Prod.fst, e Prod.snd]; unfold ent; rw [hq, Hj]; unfold ent at h; linarith
private lemma sm (p : 𝒟 I) (X : I → J) (Y : I → K) (Z : I → L) (W : I → M)
    [Nonempty J] [Nonempty K] (hx : ∀ i j, X i = X j → Z i = Z j)
    (hy : ∀ i j, Y i = Y j → Z i = Z j)
    (hw : ∀ i j, W i = W j ↔ X i = X j ∧ Y i = Y j) :
    ent p W + ent p Z ≤ ent p X + ent p Y := by
  have e := submod p X Y Z
  rw [heq p (X := fun i ↦ (Z i, X i, Y i)) (Y := W) (by simp only [Prod.mk.injEq, hw]; grind),
    heq p (X := fun i ↦ (Z i,X i)) (Y := X) (by simp only [Prod.mk.injEq]; grind),
    heq p (X := fun i ↦ (Z i,Y i)) (Y := Y) (by simp only [Prod.mk.injEq]; grind)] at e
  exact e
variable {G : Type} [AddCommGroup G] [Fintype G]
private def cv (p q : 𝒟 G) := law (p ⊗ₚ q) fun z ↦ z.1 + z.2
local infixl:67 " ⊕ₚ " => cv
private lemma Ec (p q : 𝒟 G) (f : G → ℝ) : E (p ⊕ₚ q) f = E p fun x ↦ E q fun y ↦ f (x+y) := by rw [cv, Elaw, Ep]
private lemma cc (p q : 𝒟 G) : p ⊕ₚ q = q ⊕ₚ p := lext fun f ↦ by
  rw [Ec, Ec, Ecomm]; simp only [add_comm]
private lemma hc (p q : 𝒟 G) :
    H q ≤ H (p ⊕ₚ q) ∧ (H q = H (p ⊕ₚ q) → ∀ x, p x ≠ 0 → ∀ y, (p ⊕ₚ q) (x+y) = q y) := by
  have e := mix p (fun x ↦ law q (x + ·)) (p ⊕ₚ q) (fun f ↦ by simp only [Ec, Elaw])
  have a (x : G) : H (law q (x + ·)) = H q := (heq q (X := (x + ·)) (Y := id) (by simp)).trans (hid q)
  simp only [a, Econst] at e; refine ⟨e.1, fun h x hx y ↦ ?_⟩
  rw [← e.2 h x hx]; change E q (fun z ↦ if x + z = x + y then 1 else 0) = _; simp [E, mul_ite]
private lemma mixcv (p : 𝒟 I) (q : I → 𝒟 G) (r t : 𝒟 G) (h : ∀ f, E p (fun i ↦ E (q i) f) = E r f) :
    E p (fun i ↦ H (q i ⊕ₚ t)) ≤ H (r ⊕ₚ t) := (mix p _ _ fun f ↦ by simp only [Ec, h]).1
private lemma mad (p q r : 𝒟 G) : H (p ⊕ₚ q ⊕ₚ r) + H p ≤ H (p ⊕ₚ q) + H (p ⊕ₚ r) := by
  let u := p ⊗ₚ q ⊗ₚ r
  let t (z : G × G × G) := z.1 + z.2.1 + z.2.2
  have e := submod u (fun z ↦ z.2.1) (fun z ↦ z.2.2) t
  have e₁ : ent u (fun z ↦ (t z, z.2.1, z.2.2)) = H u := by
    rw [← hid]; apply heq; rintro ⟨x,y,z⟩ ⟨a,b,c⟩; simp [t]; grind
  have e₂ : ent u (fun z ↦ (t z,z.2.2)) = H (p ⊕ₚ q) + H r := by
    rw [← Hp, heq u (Y := fun z ↦ (z.1 + z.2.1,z.2.2)) (X := fun z ↦ (t z,z.2.2))
      (by simp only [t, Prod.mk.injEq]; grind)]
    exact congrArg H (lext fun f ↦ by simp only [u, Elaw, Ec, Ep])
  have e₃ : ent u (fun z ↦ (t z,z.2.1)) = H (p ⊕ₚ r) + H q := by
    rw [← Hp, heq u (Y := fun z ↦ (z.1 + z.2.2,z.2.1)) (X := fun z ↦ (t z,z.2.1))
      (by simp only [t, Prod.mk.injEq]; grind)]
    exact congrArg H (lext fun f ↦ by
      simp only [u, Elaw, Ec, Ep]; exact congrArg (E p) (funext fun x ↦ Ecomm q r (fun y z ↦ f (x+z,y))))
  have e₀ : ent u t = H (p ⊕ₚ q ⊕ₚ r) := congrArg H (lext fun f ↦ by simp only [u, t, Elaw, Ec, Ep])
  rw [e₁, e₂, e₃, e₀, show H u = _ from Hp p (q ⊗ₚ r), Hp] at e; linarith
-- Two independent trials over each fibre. The sum x+y+Z is determined by
-- either crossed pair. S is side information held fixed in the argument.
private lemma bsg (p : 𝒟 I) (k : I → 𝒟 G) (S Z : I → G) [Nonempty I]
    (hin : Function.Injective fun i ↦ (S i, Z i)) :
    E p (fun i ↦ H (k i ⊕ₚ k i)) + 2 * E p (fun i ↦ H (k i)) + H p + 3 * ent p S ≤
    2 * ent (joint p k) (fun z ↦ (S z.1,z.2)) + 2 * ent (joint p k) (fun z ↦ (S z.1,Z z.1 + z.2)) := by
  let r := joint p (fun i ↦ k i ⊗ₚ k i)
  let s (a : I × G × G) := S a.1
  let x (a : I × G × G) := a.2.1
  let y (a : I × G × G) := a.2.2
  let z (a : I × G × G) := Z a.1
  let t a := z a + (x a + y a)
  have h := sm r (fun a ↦ (s a,x a,z a + y a)) (fun a ↦ (s a,y a,z a + x a))
    (fun a ↦ (s a,t a)) id (by simp only [t, Prod.mk.injEq]; grind) (by simp only [t, Prod.mk.injEq]; grind) (by
        rintro ⟨i,a,b⟩ ⟨j,c,d⟩; simp only [s, x, y, z, Prod.mk.injEq, id]
        have hi : S i = S j → Z i = Z j → i = j := fun e f ↦ hin (Prod.ext e f)
        grind)
  have h' := sm r Prod.fst (fun a ↦ (s a,t a)) s (fun a ↦ (a.1,t a))
    (by simp [s]) (by simp; grind) (by simp [s]; grind)
  have h₁ := submod r x (fun a ↦ z a + y a) s
  have h₂ := submod r y (fun a ↦ z a + x a) s
  have hs : ent r s = ent p S := congrArg H (lext fun f ↦ by simp only [r, s, Elaw, Ej, Econst])
  have hi : ent r Prod.fst = H p := congrArg H (lext fun f ↦ by simp only [r, Elaw, Ej, Econst])
  have hj (f : I → G → G) : ent r (fun a ↦ (s a,f a.1 (x a))) = ent (joint p k) (fun a ↦ (S a.1,f a.1 a.2)) ∧
      ent r (fun a ↦ (s a,f a.1 (y a))) = ent (joint p k) (fun a ↦ (S a.1,f a.1 a.2)) := by
    constructor <;> exact congrArg H (lext fun _ ↦ by simp only [r, s, x, y, Elaw, Ej, Ep, Econst])
  have ht : ent r (fun a ↦ (a.1,t a)) = H p + E p (fun i ↦ H (k i ⊕ₚ k i)) := by
    rw [show ent r (fun a ↦ (a.1,t a)) = _ from chain p (fun i ↦ k i ⊗ₚ k i) (fun i a ↦ Z i + (a.1+a.2))]
    exact congrArg (H p + ·) (congrArg (E p) (funext fun i ↦ heq _ (by simp)))
  have hr : ent r id = H p + (E p (fun i ↦ H (k i)) + E p (fun i ↦ H (k i))) := by simp only [hid, r, Hj, Hp, Eadd]
  obtain ⟨hx,hy⟩ := hj fun _ a ↦ a
  obtain ⟨hu,hv⟩ := hj fun i a ↦ Z i + a
  linarith only [h, h', h₁, h₂, hs, hi, hx, hy, hu, hv, ht, hr]
private lemma Es (p : 𝒟 I) (f g : I → ℝ) : E p (fun i ↦ f i - g i) = E p f - E p g := by
  simp [E, mul_sub, sum_sub_distrib]
private lemma Ek (p : 𝒟 I) (c : ℝ) (f : I → ℝ) : E p (fun i ↦ c * f i) = c * E p f := by
  simp only [E, mul_sum, mul_left_comm c]
-- For entropic Ruzsa distance d, Φ = 25 d(p,q) + 3 d(p,r) + 3 d(q,r) + 3 H(r).
private def Φ (r p q : 𝒟 G) := 25 * H (p ⊕ₚ q) - 14 * (H p + H q) + 3 * H (p ⊕ₚ r) + 3 * H (q ⊕ₚ r)
private lemma fibre (p q : 𝒟 G) : ∃ k : G → 𝒟 G, (∀ f : G → G → ℝ, E (p ⊕ₚ q) (fun a ↦ E (k a) (f a)) =
      E p (fun x ↦ E q fun y ↦ f (x+y) x)) ∧
      H (p ⊕ₚ q) + E (p ⊕ₚ q) (fun a ↦ H (k a)) = H p + H q := by
  obtain ⟨k,h⟩ := disint (p ⊗ₚ q) (fun z ↦ z.1 + z.2) Prod.fst
  refine ⟨k, fun f ↦ ?_, ?_⟩
  · simpa only [Ej, Elaw, Ep, cv] using congrArg (fun t ↦ E t (fun z ↦ f z.1 z.2)) h.symm
  · rw [cv, ← Hj, ← h, ← Hp, ← hid (p ⊗ₚ q)]; exact heq _ (by rintro ⟨x,y⟩ ⟨z,w⟩; simp; grind)
-- Fibring over two independent sums.
private def block (u : (G × G) × G × G) := ((u.1.1 + u.1.2,u.2.1 + u.2.2),u.1.1 + u.2.1)
private lemma fib (r p q a b : 𝒟 G) {B : ℝ} (mn : ∀ x y, B ≤ Φ r x y) :
    B ≤ 25 * (ent ((p ⊗ₚ a) ⊗ₚ q ⊗ₚ b) block - (H (p ⊕ₚ a) + H (q ⊕ₚ b))) -
      14 * ((H p + H a - H (p ⊕ₚ a)) + (H q + H b - H (q ⊕ₚ b))) + 3 * H (p ⊕ₚ r) + 3 * H (q ⊕ₚ r) := by
  obtain ⟨k,hk,ek⟩ := fibre p a
  obtain ⟨l,hl,el⟩ := fibre q b
  let u := (p ⊕ₚ a) ⊗ₚ (q ⊕ₚ b)
  let t (z : G × G) := k z.1 ⊕ₚ l z.2
  have d : law ((p ⊗ₚ a) ⊗ₚ q ⊗ₚ b) block = joint u t := by
    apply lext; intro f
    have e (i : G) : E (q ⊕ₚ b) (fun j ↦ E (k i ⊕ₚ l j) (fun y ↦ f ((i,j),y))) =
        E (k i) (fun x ↦ E q fun y ↦ E b fun z ↦ f ((i,y+z),x+y)) := by
      simp only [Ec (k i)]; rw [Ecomm]; exact congrArg (E (k i)) (funext fun x ↦ hl fun j y ↦ f ((i,j),x+y))
    simp only [Elaw, block, u, t, Ej, Ep, e]; exact (hk fun i x ↦ E q fun y ↦ E b fun z ↦ f ((i,y+z),x+y)).symm
  have m := Em u (fun i ↦ mn (k i.1) (l i.2))
  simp only [Φ, Eadd, Es, Ek, Econst] at m
  have h₁ := mixcv (p ⊕ₚ a) k p r (fun f ↦ by simpa only [Econst] using hk (fun _ ↦ f))
  have h₂ := mixcv (q ⊕ₚ b) l q r (fun f ↦ by simpa only [Econst] using hl (fun _ ↦ f))
  rw [ent, d, Hj]; simp only [u, Hp, t, Ep, Econst] at m ⊢; linarith
private lemma finish (r : 𝒟 G) (p : 𝒟 I) (S Z T : I → G) {B : ℝ} (mn : ∀ x y, B ≤ Φ r x y) :
    B ≤ 25 * (2 * ent p (fun i ↦ (S i,T i)) + 2 * ent p (fun i ↦ (S i,Z i + T i)) -
      3 * ent p S - ent p (fun i ↦ (S i,Z i))) -
      78 * (ent p (fun i ↦ ((S i,Z i),T i)) - ent p (fun i ↦ (S i,Z i))) + 6 * H (law p T ⊕ₚ r) := by
  let A i := (S i,Z i)
  obtain ⟨k,hk⟩ := disint p A T
  have c : ent p (fun i ↦ (A i,T i)) = ent p A + E (law p A) (fun i ↦ H (k i)) := by rw [ent, hk, Hj]; rfl
  have b := bsg (law p A) k Prod.fst Prod.snd (fun _ _ h ↦ h)
  rw [← hk] at b
  have e {X : Type} [Fintype X] (Y : I → X) (f : X → G × G) :
      ent (law p Y) f = ent p (fun i ↦ f (Y i)) := congrArg H (lext fun _ ↦ by simp only [Elaw])
  have es : ent (law p A) Prod.fst = ent p S := congrArg H (lext fun _ ↦ by simp only [A,Elaw])
  rw [e,e,es] at b
  have h := mixcv (law p A) k (law p T) r (fun f ↦ by
    have h' := congrArg (fun u ↦ E u (fun i ↦ f i.2)) hk
    simpa only [Elaw, Ej] using h'.symm)
  have m := Em (law p A) (fun i ↦ mn (k i) (k i))
  simp only [Φ, Eadd, Es, Ek, Econst] at m; unfold ent A at *; linarith
-- Gowers–Green–Manners–Tao's four-copy argument. Compare both pairings of the
-- four copies and their fibres. In characteristic two the third sum is Z + T.
set_option maxHeartbeats 1200000 in
private lemma fourCopies (r p q : 𝒟 G) (two : ∀ x : G, x+x=0)
    (mn : ∀ x y, Φ r p q ≤ Φ r x y) : H (p ⊕ₚ p) = H p ∧ H (p ⊕ₚ q) = H p ∧ H q = H p := by
  let u := (p ⊗ₚ p) ⊗ₚ q ⊗ₚ q
  let v := (p ⊗ₚ q) ⊗ₚ q ⊗ₚ p
  let A (z : (G × G) × G × G) := (z.1.1+z.1.2,z.2.1+z.2.2)
  let S (z : (G × G) × G × G) := (A z).1 + (A z).2
  let T (z : (G × G) × G × G) := z.1.1+z.2.1
  let Z (z : (G × G) × G × G) := z.2.1+z.2.2
  let π (z : (G × G) × G × G) := ((z.1.1,z.2.2),(z.2.1,z.1.2))
  let σ (z : (G × G) × G × G) := ((z.1.1,z.2.1),(z.2.2,z.1.2))
  have pσ (f : (G × G) × G × G → ℝ) : E u (fun z ↦ f (σ z)) = E v f := by
    simp only [u,v,σ,Ep]; apply congrArg (E p); funext a; rw [Ecomm p q]; apply congrArg (E q); funext b; rw [Ecomm]
  have pπ (f : (G × G) × G × G → ℝ) : E u (fun z ↦ f (π z)) = E v f := by
    rw [← pσ]; simp only [u,σ,π,Ep]
    exact congrArg (E p) (funext fun a ↦ congrArg (E p) (funext fun c ↦
      Ecomm q q (fun b d ↦ f ((a,d),b,c))))
  have hA : law u A = (p ⊕ₚ p) ⊗ₚ (q ⊕ₚ q) := lext fun _ ↦ by simp only [Elaw,u,A,Ec,Ep]
  have hB : law v A = (p ⊕ₚ q) ⊗ₚ (p ⊕ₚ q) := by
    exact (show law v A = (p ⊕ₚ q) ⊗ₚ (q ⊕ₚ p) from lext fun _ ↦ by
      simp only [Elaw,v,A,Ec,Ep]).trans (by rw [cc q p])
  have hC : law u (fun z ↦ A (σ z)) = (p ⊕ₚ q) ⊗ₚ (p ⊕ₚ q) :=
    (lext (q := law v A) fun f ↦ by rw [Elaw, Elaw]; exact pσ fun z ↦ f (A z)).trans hB
  have hD : law u (fun z ↦ A (π z)) = (p ⊕ₚ q) ⊗ₚ (p ⊕ₚ q) :=
    (lext (q := law v A) fun f ↦ by rw [Elaw, Elaw]; exact pπ fun z ↦ f (A z)).trans hB
  have hS : ent u S = H ((p ⊕ₚ p) ⊕ₚ (q ⊕ₚ q)) := by
    rw [cv, ← hA]; exact congrArg H (lext fun _ ↦ by simp only [Elaw,S])
  have hS' : ent u S = H ((p ⊕ₚ q) ⊕ₚ (p ⊕ₚ q)) := by
    rw [cv, ← hC]; apply congrArg H; apply lext; intro f
    simp only [Elaw]; exact congrArg (E u) (funext fun z ↦ congrArg f (by simp only [S,A,σ]; abel))
  have hT : law u T = p ⊕ₚ q := lext fun _ ↦ by simp only [Elaw,u,T,Ep,Ec,Econst]
  have ht : ent u (fun z ↦ (S z,T z)) = H (p ⊕ₚ q) + H (p ⊕ₚ q) := by
    rw [← Hp, ← hC]; apply heq; simp only [S,A,σ,T,Prod.mk.injEq]; grind
  have hz : ent u (fun z ↦ (S z,Z z)) = H (p ⊕ₚ p) + H (q ⊕ₚ q) := by
    rw [← Hp, ← hA]; apply heq; simp only [S,A,Z,Prod.mk.injEq]; grind
  have hd (z) : Z z + T z = (A (π z)).1 := by
    simp only [Z,T,A,π]; rw [add_comm z.1.1 z.2.1, add_add_add_comm, two, zero_add, add_comm]
  have hv : ent u (fun z ↦ (S z,Z z + T z)) = H (p ⊕ₚ q) + H (p ⊕ₚ q) := by
    rw [← Hp, ← hD]; apply heq; simp only [hd,S,A,π,Prod.mk.injEq]; grind
  have hm : ent u (fun z ↦ ((S z,Z z),T z)) = ent u block := by
    apply heq; simp only [block,S,A,Z,T,Prod.mk.injEq]; grind
  have hm' : ent v block = ent u block := by
    have h : ent v block = ent u (fun z ↦ block (π z)) :=
      congrArg H (lext fun f ↦ by rw [Elaw, Elaw]; exact (pπ fun z ↦ f (block z)).symm)
    rw [h, ← hm]; apply heq
    have hh (z) : block (π z) = ((Z z + T z,S z - (Z z + T z)), T z) := by rw [hd]; simp [block,A,π,S,T]; abel
    simp only [hh, Prod.mk.injEq]; grind
  have f₁ := fib r p q q p mn
  have f₂ := fib r p q p q mn
  have s₁ := mn (p ⊕ₚ q) (p ⊕ₚ q)
  have s₂ := mn (p ⊕ₚ p) (q ⊕ₚ q)
  have e := finish r u S Z T mn
  rw [ht,hv,hz,hm,hT] at e; change Φ r p q ≤ 25 * (ent v block - _) - _ + _ + _ at f₁; rw [hm', cc q p] at f₁
  have h := mad q p r
  rw [cc q p] at h
  have hq := (hc q p).1
  rw [cc q p] at hq; unfold Φ at f₁ f₂ s₁ s₂ e
  have ht' := (hc p q).1
  have hp' := (hc p p).1
  have hq' := (hc q q).1
  have a := mad p q r
  have b := mad p p r
  have c := mad q q r
  change 25 * _ - _ + _ + _ ≤ 25 * (ent u block - _) - _ + _ + _ at f₂; constructor
  · linarith only [s₁,s₂,f₁,f₂,e,hS,hS',h,hq,ht',hp',hq',a,b,c]
  · constructor <;> linarith only [s₁,s₂,f₁,f₂,e,hS,hS',h,hq,ht',hp',hq',a,b,c]
private lemma ce (x : I) : Continuous (fun p : 𝒟 I ↦ p x) := (continuous_apply x).comp continuous_subtype_val
private lemma ch : Continuous (H (I := I)) := by
  unfold H; exact continuous_finsetSum _ (fun x _ ↦ Real.continuous_negMulLog.comp (ce x))
private lemma cvh : Continuous (fun z : 𝒟 G × 𝒟 G ↦ z.1 ⊕ₚ z.2) := by
  refine continuous_induced_rng.mpr ?_; apply continuous_pi; intro x
  change Continuous (fun z : 𝒟 G × 𝒟 G ↦ ∑ i : G × G, z.1 i.1 * z.2 i.2 * if i.1 + i.2 = x then 1 else 0)
  exact continuous_finsetSum _ (fun i _ ↦ ((ce i.1 |>.comp continuous_fst).mul
    ((ce i.2).comp continuous_snd)).mul continuous_const)
private lemma cΦ (r : 𝒟 G) : Continuous (fun z : 𝒟 G × 𝒟 G ↦ Φ r z.1 z.2) := by
  unfold Φ; refine (((continuous_const.mul (ch.comp cvh)).sub (continuous_const.mul
    ((ch.comp continuous_fst).add (ch.comp continuous_snd)))).add ?_).add ?_
  · refine continuous_const.mul ?_; exact ch.comp (cvh.comp (continuous_fst.prodMk (continuous_const (y := r))))
  · refine continuous_const.mul ?_; exact ch.comp (cvh.comp (continuous_snd.prodMk (continuous_const (y := r))))
private lemma opt {α : Type} [TopologicalSpace α] [CompactSpace α] [Nonempty α] (f : α → α → ℝ)
    (hf : Continuous (fun z : α × α ↦ f z.1 z.2)) : ∃ a b, ∀ x y, f a b ≤ f x y := by
  obtain ⟨⟨p,q⟩,_,m⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  exact ⟨p,q,fun x y ↦ m (Set.mem_univ (x,y))⟩
private lemma pfr (r : 𝒟 G) (two : ∀ x : G, x+x=0) : ∃ p : 𝒟 G, H (p ⊕ₚ p) = H p ∧
      3 * (2 * H (p ⊕ₚ r) - H p - H r) ≤ 31 * (H (r ⊕ₚ r) - H r) := by
  have aux (p q : 𝒟 G) (mn : ∀ x y, Φ r p q ≤ Φ r x y) (he : H (p ⊕ₚ r) ≤ H (q ⊕ₚ r)) :
      H (p ⊕ₚ p) = H p ∧ 3 * (2 * H (p ⊕ₚ r) - H p - H r) ≤ 31 * (H (r ⊕ₚ r) - H r) := by
    obtain ⟨hp,h,hq⟩ := fourCopies r p q two mn
    have hm := mn r r
    refine ⟨hp,?_⟩; unfold Φ at hm; linarith only [h,he,hm,hq]
  obtain ⟨p,q,mn⟩ := opt (Φ r) (cΦ r)
  rcases le_total (H (p ⊕ₚ r)) (H (q ⊕ₚ r)) with h|h
  · exact ⟨p,aux p q mn h⟩
  have eq : Φ r q p = Φ r p q := by unfold Φ; rw [cc q p]; ring
  exact ⟨q,aux q p (fun x y ↦ eq.trans_le (mn x y)) h⟩
-- The variational bound for entropy, with possibly unnormalised weights.
private lemma Eonly (p : 𝒟 I) {f g : I → ℝ} (h : ∀ i, p i ≠ 0 → f i = g i) : E p f = E p g :=
  sum_congr rfl fun i _ ↦ by by_cases hi : p i = 0 <;> [simp [hi]; rw [h i hi]]
private lemma Gibbs (p : 𝒟 I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, p i ≠ 0 → w i ≠ 0)
    {N : ℝ} (hn : 0 < N) (hw' : ∑ i, w i ≤ N) :
    H p + E p (fun i ↦ log (w i)) ≤ log N := by
  have h (i : I) : p i * -log (p i) + p i * log (w i) ≤ p i * log N + w i / N - p i := by
    by_cases hi : p i = 0
    · simpa [hi] using div_nonneg (hw i) hn.le
    have a : 0 < p i := (p.2.1 i).lt_of_ne (Ne.symm hi)
    have b := (hw i).lt_of_ne (hs i hi).symm
    have e := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos (div_pos b hn) a)) a.le
    rw [Real.log_div (by positivity) hi, Real.log_div b.ne' hn.ne', sub_mul _ 1, div_mul_cancel₀ _ hi] at e
    linarith
  have e := sum_le_sum (s := univ) (fun i _ ↦ h i)
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div, simplex_sum_eq_one] at e
  rw [Hexp]; unfold E; linarith [div_le_one_of_le₀ hw' hn.le]
private lemma Epos (p : 𝒟 I) : ∃ i, p i ≠ 0 := by by_contra! h; have a := simplex_sum_eq_one p; simp [h] at a
private lemma chooseE (p : 𝒟 I) (f : I → ℝ) : ∃ i, p i ≠ 0 ∧ f i ≤ E p f := by
  obtain ⟨i,hi⟩ := Epos p
  by_contra! h
  have hb : E p (fun _ ↦ E p f) < E p f := by
    apply sum_lt_sum
    · intro j _; by_cases hj : p j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left (h j hj).le (p.2.1 _)
    exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (h i hi) ((p.2.1 i).lt_of_ne hi.symm)⟩
  rw [Econst] at hb; exact lt_irrefl _ hb
private lemma support (p : 𝒟 I) (X : I → J) (w : J → ℝ)
    (h : ∀ i, p i ≠ 0 → w (X i) ≠ 0) : ∀ j, law p X j ≠ 0 → w j ≠ 0 := by
  intro j hj hw; apply hj; change E p (fun i ↦ if X i = j then 1 else 0) = 0
  refine (Eonly p (g := fun _ ↦ 0) ?_).trans (Econst ..); intro i hi; apply ite_eq_right; intro he; apply h i hi; rwa [he]
private lemma flat (p : 𝒟 I) (X : I → J) (Y : I → K) (a : J) (h : ∀ i, X i = a) :
    ent p (fun i ↦ (X i,Y i)) = ent p Y := heq _ (by simp [h])
private lemma fixed (p : 𝒟 G) : ent p (fun _ ↦ (0 : G)) = 0 := by
  rw [ent,Hexp,Elaw]
  have e : law p (fun _ ↦ (0 : G)) 0 = 1 := by
    change E p (fun _ ↦ if (0 : G) = 0 then 1 else 0) = 1; simp [Econst]
  simp only [e, Real.log_one, neg_zero, Econst]
-- Weight a triple by the product of its three entries. One fibre simultaneously
-- has small doubling entropy and large entropy relative to the original weights.
private lemma slice (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ 1)
    {N d : ℝ} (hn : 0 < N) (hd : 0 < d) (hs : ∑ x, w x ≤ N)
    (ht : d * N ^ 2 ≤ ∑ z, ∑ x, w z * w x * w (z+x)) :
    ∃ r : 𝒟 G, (∀ x, r x ≠ 0 → w x ≠ 0) ∧
      3 * log N + 31 * (H (r ⊕ₚ r) - H r) - 3 * H r - 6 * E r (fun x ↦ log (w x)) ≤ -96 * log d := by
  let v (z : G × G) := w z.1 * w z.2 * w (z.1+z.2)
  let m := ∑ z, v z
  have hm : d * N ^ 2 ≤ m := by simpa only [m,v,Fintype.sum_prod_type] using ht
  have mp := lt_of_lt_of_le (by positivity : 0 < d * N ^ 2) hm
  let t : 𝒟 (G × G) := ⟨fun z ↦ v z / m, fun _ ↦ div_nonneg
    (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)) mp.le, by rw [← sum_div, show ∑ z, v z = m from rfl, div_self mp.ne']⟩
  let X (z : G × G) := z.2
  let Y (z : G × G) := z.1+z.2
  let Z (z : G × G) := z.1
  let L (x : G) := log (w x)
  have nz (z : G × G) (h : t z ≠ 0) : w (Z z) ≠ 0 ∧ w (X z) ≠ 0 ∧ w (Y z) ≠ 0 := by
    have e : v z ≠ 0 := fun hv ↦ h (show v z / m = 0 by rw [hv, zero_div])
    simpa only [v,ne_eq,mul_eq_zero,not_or,and_assoc] using e
  have hz : H t + E t (fun i ↦ L (Z i)) + E t (fun i ↦ L (X i)) + E t (fun i ↦ L (Y i)) = log m := by
    rw [Hexp, ← Eadd, ← Eadd, ← Eadd]; refine (Eonly t (g := fun _ ↦ log m) ?_).trans (Econst ..); intro i h
    obtain ⟨a,b,c⟩ := nz i h
    change -log (w (Z i) * w (X i) * w (Y i) / m) + L (Z i) + L (X i) + L (Y i) = _
    unfold L; rw [Real.log_div (mul_ne_zero (mul_ne_zero a b) c) mp.ne',
      Real.log_mul (mul_ne_zero a b) c, Real.log_mul a b]; ring
  have ub (U : G × G → G) (h : ∀ i, t i ≠ 0 → w (U i) ≠ 0) : ent t U + E t (fun i ↦ L (U i)) ≤ log N := by
    simpa only [Elaw,ent,L] using Gibbs (law t U) w hw (support t U w h) hn hs
  have lb (U : G × G → G) : E t (fun i ↦ L (U i)) ≤ 0 :=
    (Em t fun i ↦ Real.log_nonpos (hw (U i)) (hb _)).trans_eq (Econst ..)
  let p := law t Z
  obtain ⟨k,hk⟩ := disint t Z X
  have e : t = joint p k := (lext (q := t) (p := law t (fun i ↦ (Z i,X i))) fun f ↦ Elaw ..).symm.trans hk
  have c : H t = ent t Z + E p (fun i ↦ H (k i)) := (congrArg H e).trans (Hj ..)
  have b := bsg p k (fun _ ↦ 0) id (by intro i j h; exact congrArg Prod.snd h)
  rw [fixed, ← e, flat _ _ _ 0 (fun _ ↦ rfl), flat _ _ _ 0 (fun _ ↦ rfl)] at b
  change E p (fun i ↦ H (k i ⊕ₚ k i)) + 2 * E p (fun i ↦ H (k i)) + ent t Z + _ ≤ 2 * ent t X + 2 * ent t Y at b
  obtain ⟨i,hi,hi'⟩ := chooseE p (fun i ↦ 3 * log N + 31 * (H (k i ⊕ₚ k i) - H (k i)) - 3 * H (k i) - 6 * E (k i) L)
  have ev : E p (fun i ↦ E (k i) L) = E t (fun i ↦ L (X i)) := by rw [e,Ej]
  refine ⟨k i, fun x hx ↦ (nz (i,x) (by rw [e]; exact mul_ne_zero hi hx)).2.1, hi'.trans ?_⟩
  simp only [Eadd,Es,Ek,Econst,ev]
  have hlog := Real.log_le_log (by positivity) hm
  rw [Real.log_mul hd.ne' (by positivity), Real.log_pow] at hlog; norm_num at hlog
  linarith only [b,c,hz,hlog,ub Z (fun i h ↦ (nz i h).1),ub X (fun i h ↦ (nz i h).2.1),
    ub Y (fun i h ↦ (nz i h).2.2),lb X,lb Y,lb Z]
variable [Module (ZMod 2) G]
private lemma coset (p : 𝒟 G) (hp : H (p ⊕ₚ p) = H p) :
    ∃ (K : Submodule (ZMod 2) G) (a : G), H p = log (Fintype.card K) ∧
      ∀ f : G → ℝ, (∑ x, if p x ≠ 0 then f x else 0) = ∑ z : K, f (a+z.val) := by
  obtain ⟨a,ha⟩ := Epos p
  have e := (hc p p).2 hp.symm
  let K : Submodule (ZMod 2) G :=
    { carrier := {u | ∀ x, p (x + u) = p x}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv x ↦ by rw [← add_assoc, hv, hu]
      smul_mem' := fun c x h ↦ by
        rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) c with rfl|rfl
        · simp
        · rwa [one_smul] }
  have iff (x : G) : p (a+x) ≠ 0 ↔ x ∈ K := by
    refine ⟨fun h y ↦ ?_, fun h ↦ by rwa [show p (a+x) = p a from h a]⟩
    rw [← e a ha (y+x), add_comm y x, ← add_assoc, e _ h]
  have eq (f : G → ℝ) : (∑ x, if p x ≠ 0 then f x else 0) = ∑ z : K, f (a+z.val) := by
    rw [← Equiv.sum_comp (Equiv.addLeft a) (fun x ↦ if p x ≠ 0 then f x else 0)]
    simp only [Equiv.coe_addLeft, iff, ← sum_filter]; exact sum_subtype _ (fun x ↦ by simp) (fun x ↦ f (a+x))
  have c : (Fintype.card K : ℝ) * p a = 1 := by
    have h (z : K) : p (a+z.val) = p a := z.property a
    have q (x) : (if p x ≠ 0 then p x else 0) = p x := by by_cases h : p x = 0 <;> simp [h]
    simpa only [q, h, simplex_sum_eq_one, sum_const, card_univ, nsmul_eq_mul] using (eq p).symm
  refine ⟨K,a,?_,eq⟩
  have he : H p = -log (p a) := by
    rw [Hexp]; refine (Eonly p (g := fun _ ↦ -log (p a)) ?_).trans (Econst ..)
    intro x hx; rw [← e a ha x, add_comm, e x hx]
  have hl := congrArg log c
  rw [Real.log_mul (by positivity) ha, Real.log_one] at hl; linarith
-- Gibbs applied to the sum distribution converts distance to mass on one coset.
private lemma overlap (p r : 𝒟 G) (hp : H (p ⊕ₚ p) = H p) (two : ∀ x : G, x+x=0)
    (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) (hr : ∀ x, r x ≠ 0 → w x ≠ 0) :
    ∃ (K : Submodule (ZMod 2) G) (a : G), 0 < ∑ x : K, w (a+x.val) ∧ H p = log (Fintype.card K) ∧
    H p + H r + E r (fun x ↦ log (w x)) - H (p ⊕ₚ r) ≤ log (∑ x : K, w (a+x.val)) := by
  obtain ⟨K,a,hK,eq⟩ := coset p hp
  let u := p ⊕ₚ r
  let f (z : G × G) := if p z.1 ≠ 0 then w z.2 * u (z.1+z.2) else 0
  let m (v : G) := ∑ z : K, w (v + z.val)
  obtain ⟨b,_,hb⟩ := exists_max_image univ m univ_nonempty
  have hs : ∑ z, f z ≤ m b := by
    have e (x : G) : ∑ y, f (x,y) = if p x ≠ 0 then ∑ y, u y * w (y-x) else 0 := by
      by_cases hx : p x ≠ 0
      · rw [ite_eq_left hx, ← Equiv.sum_comp (Equiv.addLeft x) (fun y ↦ u y * w (y-x))]; simp [f,hx,mul_comm]
      · simp [f,hx]
    rw [Fintype.sum_prod_type]; simp_rw [e]; rw [eq, sum_comm]
    have hx (y z : G) : y - (a+z) = y - a + z := by
      rw [← sub_sub, sub_eq_add_neg _ z, neg_eq_iff_add_eq_zero.mpr (two z)]
    simp_rw [hx, ← mul_sum]; exact (Em u (fun y ↦ hb (y-a) (mem_univ _))).trans_eq (Econst ..)
  have hn (z : G × G) : 0 ≤ f z := by unfold f; split; exact mul_nonneg (hw _) (u.2.1 _); exact le_rfl
  have nz (z) (hz : (p ⊗ₚ r) z ≠ 0) : p z.1 ≠ 0 ∧ w z.2 ≠ 0 ∧ u (z.1+z.2) ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (show p z.1 * r z.2 ≠ 0 from hz)
    refine ⟨h₁,hr _ h₂,ne_of_gt ?_⟩
    let F (x : G × G) := (p ⊗ₚ r) x * if x.1+x.2 = z.1+z.2 then 1 else 0
    have h (x : G × G) (_ : x ∈ univ) : 0 ≤ F x := mul_nonneg ((p ⊗ₚ r).2.1 x) (by split <;> simp)
    refine lt_of_lt_of_le ?_ (single_le_sum h (mem_univ z))
    simpa [F] using (simplex_nonneg (p ⊗ₚ r) z).lt_of_ne hz.symm
  have hnz (z) (hz : (p ⊗ₚ r) z ≠ 0) : f z ≠ 0 := by
    obtain ⟨a,b,c⟩ := nz z hz; unfold f; rw [ite_eq_left a]; exact mul_ne_zero b c
  obtain ⟨z,hz⟩ := Epos (p ⊗ₚ r)
  have hm := ((hn z).lt_of_ne (hnz z hz).symm).trans_le ((single_le_sum (fun i _ ↦ hn i) (mem_univ z)).trans hs)
  have g := Gibbs (p ⊗ₚ r) f hn hnz hm hs
  have he : E (p ⊗ₚ r) (fun z ↦ log (f z)) = E r (fun x ↦ log (w x)) - H u := by
    rw [Hexp, show E u (fun x ↦ -log (u x)) = -E u (fun x ↦ log (u x)) by simp [E],
      sub_neg_eq_add, show E u (fun x ↦ log (u x)) = _ from Elaw (p ⊗ₚ r) (fun z ↦ z.1+z.2) (fun x ↦ log (u x))]
    have ey : E r (fun x ↦ log (w x)) = E (p ⊗ₚ r) (fun z ↦ log (w z.2)) := by simp only [Ep,Econst]
    rw [ey, ← Eadd]; apply Eonly; intro z hz
    obtain ⟨a,b,c⟩ := nz z hz; unfold f; rw [ite_eq_left a, Real.log_mul b c]
  rw [Hp,he] at g; exact ⟨K,b,hm,hK,by change _ ≤ log (m b); unfold u at g; linarith⟩
private lemma weightedPFR (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ 1) (two : ∀ x : G, x+x=0)
    {N d : ℝ} (hn : 0 < N) (hd : 0 < d) (hs : ∑ x, w x ≤ N)
    (ht : d * N ^ 2 ≤ ∑ z, ∑ x, w z * w x * w (z+x)) :
    ∃ (K : Submodule (ZMod 2) G) (a : G), d ^ 32 * N * Fintype.card K ≤ (∑ z : K, w (a+z.val)) ^ 2 := by
  obtain ⟨r,hr,h⟩ := slice w hw hb hn hd hs ht
  obtain ⟨p,hp,hd'⟩ := pfr r two
  obtain ⟨K,a,ha,hK,h'⟩ := overlap p r hp two w hw hr
  refine ⟨K,a,(Real.log_le_log_iff (by positivity) (by positivity)).mp ?_⟩
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn.ne',
    Real.log_pow, Real.log_pow, ← hK]
  push_cast; linarith

variable {n : ℕ}
local notation "V" => 𝔽 2 n
local notation "D" => multiplicativeDerivative
private def χ (a x : V) : ℂ := ZMod.stdAddChar (a ⬝ᵥ x)
private def four (f : V → ℂ) (a : V) := 𝔼 x, f x * χ a x
private lemma χ_add (a x y : V) : χ a (x + y) = χ a x * χ a y := by
  simp [χ, dotProduct_add, AddChar.map_add_eq_mul]
private lemma χ_symm (a x : V) : χ a x = χ x a := by rw [χ, χ, dotProduct_comm]
private lemma χ_conj (a x : V) : conj (χ a x) = χ a x := by
  rw [χ, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ZMod.neg_eq_self_mod_two]
private lemma χ_zero (a : V) : χ a 0 = 1 := by simp [χ]
private lemma vneg (x : V) : -x = x := funext fun i ↦ ZMod.neg_eq_self_mod_two (x i)
private lemma vadd (x : V) : x + x = 0 := by rw [← neg_eq_iff_add_eq_zero, vneg]
private lemma χ_self (a x : V) : χ a x * χ a x = 1 := by rw [← χ_add, vadd, χ_zero]
private lemma χ_sum (x : V) : ∑ a, χ a x = if x = 0 then (Fintype.card V : ℂ) else 0 := by
  split_ifs with hx
  · simp [hx, χ_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let b : V := Pi.single i 1
  have hb : χ b x ≠ 1 := by
    rw [χ, ← (ZMod.stdAddChar (N := 2)).map_zero_eq_one, Ne, ZMod.injective_stdAddChar.eq_iff]
    simpa [b, single_dotProduct] using hi
  refine (mul_left_cancel₀ (sub_ne_zero.mpr hb) ?_); rw [mul_zero, sub_mul, one_mul, sub_eq_zero, mul_sum]
  exact (sum_congr rfl fun a _ ↦ by
    rw [χ_symm b x, χ_symm a x, ← χ_add, χ_symm x (b + a)]
    rfl).trans
    (Equiv.sum_comp (Equiv.addLeft b) (fun a ↦ χ a x))
private lemma inversion (f : V → ℂ) (x : V) : ∑ a, four f a * χ a x = f x := by
  simp only [four, expect_mul, mul_assoc, ← χ_add]; rw [← expect_sum_comm]
  simp_rw [← mul_sum, χ_sum, Fintype.expect_eq_sum_div_card, mul_ite, mul_zero,
    add_eq_zero_iff_eq_neg, vneg, Fintype.sum_ite_eq']
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
private lemma average_D (f : V → ℂ) : (𝔼 h, 𝔼 x, D h f x) = (↑(‖𝔼 x, f x‖ ^ 2) : ℂ) := by
  rw [expect_comm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_expect, Fintype.expect_mul_expect]
  refine expect_congr rfl fun x _ ↦ Fintype.expect_equiv (Equiv.addLeft x) _ _ ?_; intro h
  simp [multiplicativeDerivative]
private def ac (f : V → ℂ) (h : V) : ℂ := 𝔼 x, D h f x
private lemma four_ac (f : V → ℂ) (a : V) : four (ac f) a = (↑(‖four f a‖ ^ 2) : ℂ) := by
  unfold four; rw [← average_D]; refine expect_congr rfl fun h _ ↦ ?_; rw [ac, expect_mul]
  refine expect_congr rfl fun x _ ↦ ?_
  simp only [multiplicativeDerivative, Complex.star_def, map_mul, χ_conj, χ_add]
  linear_combination -(f x * conj (f (x + h)) * χ a h) * χ_self a x
private lemma parseval (f : V → ℂ) : ∑ a, ‖four f a‖ ^ 2 = 𝔼 x, ‖f x‖ ^ 2 := by
  have e := inversion (ac f) 0
  simp only [four_ac, χ_zero, mul_one] at e; apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, e, Complex.ofReal_expect]
  simp only [ac, multiplicativeDerivative, add_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma sum_cons {k : ℕ} (F : (Fin (k + 1) → V) → ℂ) :
    ∑ h, F h = ∑ a : V, ∑ h : Fin k → V, F (Fin.cons a h) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ V)).sum_comp F, Fintype.sum_prod_type]; rfl
private lemma cube (f : V → ℂ) : gowersNormPow 3 f = 𝔼 h, 𝔼 t, ‖ac (D h f) t‖ ^ 2 := by
  have e : (∑ x : V, ∑ v : Fin 3 → V, iterDeriv 3 v f x) =
      ∑ h : V, ∑ t : V, ∑ u : V, ∑ x : V, D u (D t (D h f)) x := by
    rw [sum_comm]; simp only [sum_cons, iterDeriv, Fin.cons_zero, Fin.tail_cons, Fintype.sum_unique]; rw [sum_comm]
    conv_lhs => arg 2; ext a; rw [sum_comm]
    rw [sum_comm]
  unfold gowersNormPow; rw [e, ← Complex.ofReal_re (𝔼 h, 𝔼 t, ‖ac (D h f) t‖ ^ 2)]; congr 1
  simp only [Complex.ofReal_expect, ac, ← average_D]; simp only [Fintype.expect_eq_sum_div_card, ← sum_div]; ring
private def spectrum (f : V → ℂ) (z : V × V) : ℝ := ‖four (D z.1 f) z.2‖ ^ 2
private lemma cube_spectrum (f : V → ℂ) : gowersNormPow 3 f = 𝔼 h, ∑ a, spectrum f (h, a) ^ 2 := by
  rw [cube]; refine expect_congr rfl fun h _ ↦ ?_; rw [← parseval]; simp [spectrum, four_ac, Complex.norm_real]
private lemma deriv_bound {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h x : V) : ‖D h f x‖ ≤ 1 := by
  simp only [multiplicativeDerivative, norm_mul, norm_star]
  nlinarith [hf x, hf (x + h), norm_nonneg (f x), norm_nonneg (f (x + h))]
private lemma parseval_bound {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : ∑ a, ‖four f a‖ ^ 2 ≤ 1 := by
  rw [parseval]; exact expect_le univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf _)
private lemma spec_nn (f : V → ℂ) (z : V × V) : 0 ≤ spectrum f z := sq_nonneg _
private lemma spec_le {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (z : V × V) : spectrum f z ≤ 1 := by
  exact (single_le_sum (f := fun a ↦ ‖four (D z.1 f) a‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ z.2)).trans (parseval_bound (deriv_bound hf _))
private def wt (f : V → ℂ) (z : V × V) : ℝ := spectrum f z / Fintype.card V
private lemma wt_nn (f : V → ℂ) (z : V × V) : 0 ≤ wt f z := div_nonneg (spec_nn f z) (Nat.cast_nonneg _)
private lemma wt_sum {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : ∑ z, wt f z ≤ 1 := by
  have h : (𝔼 t, ∑ a, ‖four (D t f) a‖ ^ 2) ≤ 1 :=
    expect_le univ_nonempty fun t _ ↦ parseval_bound (deriv_bound hf t)
  rw [Fintype.expect_eq_sum_div_card] at h; rw [Fintype.sum_prod_type]; unfold wt spectrum; simp only [← sum_div]
  exact h
private lemma cube_wt (f : V → ℂ) : gowersNormPow 3 f = ∑ z, wt f z * spectrum f z := by
  rw [cube_spectrum, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  simp only [wt, div_mul_eq_mul_div, ← sum_div, sq]
private def symp (z w : V × V) : ℂ := χ w.2 z.1 * χ w.1 z.2
private lemma ac_comm (f : V → ℂ) (h t : V) : ac (D h f) t = ac (D t f) h := by
  refine expect_congr rfl fun x _ ↦ ?_
  simp only [multiplicativeDerivative, Complex.star_def, map_mul, starRingEnd_self_apply, add_right_comm x h t]
  ring
-- Fourier inversion in one coordinate and commutation of the two derivatives give
-- the characteristic function of the measure with masses spectrum / |V|.
private lemma self_dual (f : V → ℂ) (z : V × V) : ∑ w, (wt f w : ℂ) * symp z w = ↑(spectrum f z) := by
  rcases z with ⟨h, a⟩
  simp only [Fintype.sum_prod_type, wt, Complex.ofReal_div, Complex.ofReal_natCast,
    spectrum, symp, div_mul_eq_mul_div, ← sum_div, ← four_ac, ← mul_assoc, ← sum_mul,
    inversion]
  simp_rw [ac_comm f _ h, ← χ_symm a]; exact Fintype.expect_eq_sum_div_card _ |>.symm
private lemma symp_add (z x y : V × V) : symp (x + y) z = symp x z * symp y z := by
  simp only [symp, Prod.fst_add, Prod.snd_add, χ_add]; ring
private lemma symp_comm (z w : V × V) : symp z w = symp w z := by rw [symp, symp, χ_symm w.2, χ_symm w.1, mul_comm]
private lemma triple (f : V → ℂ) : ∑ x, wt f x * ∑ y, wt f y * spectrum f (x + y) =
      ∑ z, wt f z * spectrum f z ^ 2 := by
  apply Complex.ofReal_injective; simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  simp_rw [← self_dual f (_ + _), symp_add]; simp only [mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun z _ ↦ ?_; rw [← self_dual f z, sq, sum_mul_sum]; simp only [mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_; rw [symp_comm x z, symp_comm y z]; ring
private lemma triple_bound {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    gowersNormPow 3 f ^ 2 ≤ ∑ x, wt f x * ∑ y, wt f y * spectrum f (x + y) := by
  rw [cube_wt, triple]
  have h (z : V × V) (_ : z ∈ univ) : 0 ≤ wt f z * spectrum f z ^ 2 := mul_nonneg (wt_nn f z) (sq_nonneg _)
  exact (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun z _ ↦ wt_nn f z) h (fun _ _ ↦ le_of_eq (by ring))).trans
    (mul_le_of_le_one_left (sum_nonneg h) (wt_sum hf))
open MvPolynomial
local notation "Pol" => MvPolynomial (Fin n) (ZMod 2)
private def linP (a : V) : Pol := ∑ i, C (a i) * X i
private lemma linP_deg (a : V) : (linP a).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans ?_; simp
private lemma linP_eval (a x : V) : eval x (linP a) = a ⬝ᵥ x := by simp [linP, dotProduct]
private def twist (f : V → ℂ) (P : Pol) (x : V) := f x * ZMod.stdAddChar (eval x P)
private lemma twist_le {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (P : Pol) (x : V) :
    ‖twist f P x‖ ≤ 1 := by simpa [twist, norm_mul, AddChar.norm_apply] using hf x
private lemma phase_four (f : V → ℂ) (P : Pol) (a : V) :
    phaseCorrelation 2 n f (P + linP a) = ‖four (twist f P) a‖ := by
  simp only [phaseCorrelation, four, twist, χ, ZMod.neg_eq_self_mod_two, map_add, linP_eval,
    AddChar.map_add_eq_mul, Fintype.expect_eq_sum_div_card, mul_assoc]
  simp [𝔽, ZMod.card, div_eq_inv_mul]
private lemma inverse_two {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : ∃ a, (𝔼 h, ‖ac f h‖ ^ 2) ≤ ‖four f a‖ ^ 2 := by
  obtain ⟨a, _, hmax⟩ := exists_max_image univ (fun a ↦ ‖four f a‖ ^ 2) univ_nonempty
  refine ⟨a, ?_⟩; rw [← parseval]
  calc
    _ = ∑ b, ‖four f b‖ ^ 2 * ‖four f b‖ ^ 2 := by simp [four_ac, Complex.norm_real, ← sq]
    _ ≤ ∑ b, ‖four f b‖ ^ 2 * ‖four f a‖ ^ 2 :=
      sum_le_sum fun b h ↦ mul_le_mul_of_nonneg_left (hmax b h) (sq_nonneg _)
    _ ≤ ‖four f a‖ ^ 2 := by
      rw [← sum_mul]; exact mul_le_of_le_one_left (sq_nonneg _) (parseval_bound hf)
private lemma twist_deriv (f : V → ℂ) (P : Pol) (h a : V)
    (hp : ∀ x, eval (x + h) P = eval x P + eval h P + a ⬝ᵥ x) :
    spectrum f (h, a) = ‖ac (twist f P) h‖ ^ 2 := by
  have e : ac (twist f P) h = four (D h f) a * ZMod.stdAddChar (eval h P) := by
    rw [four, expect_mul]; refine expect_congr rfl fun x _ ↦ ?_
    simp only [multiplicativeDerivative, twist, Complex.star_def, map_mul, hp,
      ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ZMod.neg_eq_self_mod_two,
      AddChar.map_add_eq_mul, χ]
    have hc (t : ZMod 2) : ZMod.stdAddChar t * ZMod.stdAddChar t = 1 := by
      rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
    linear_combination (f x * conj (f (x + h)) * ZMod.stdAddChar (eval h P) *
      ZMod.stdAddChar (a ⬝ᵥ x)) * hc (eval x P)
  rw [e, norm_mul, AddChar.norm_apply, mul_one]; rfl
private lemma bit (a : ZMod 2) : a = 0 ∨ a = 1 := (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) a
private lemma coords (g : V → ZMod 2) (hg : ∀ x y, g (x + y) = g x + g y) (x : V) :
    g x = ∑ i, g (Pi.single i 1) * x i := by
  let L : V →+ ZMod 2 := AddMonoidHom.mk' g hg
  calc
    _ = L (∑ i, Pi.single i (x i)) := by rw [univ_sum_single]; rfl
    _ = _ := by
      rw [map_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rcases bit (x i) with h | h
      · rw [h, Pi.single_zero, map_zero, mul_zero]
      · rw [h, mul_one]; rfl
-- Integrate an alternating form by retaining the strictly upper triangular terms.
private lemma integrate (B : V → V → ZMod 2) (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsym : ∀ x y, B x y = B y x) (halt : ∀ x, B x x = 0) :
    ∃ P : Pol, P.totalDegree ≤ 2 ∧ ∀ x h, eval (x + h) P = eval x P + eval h P + B h x := by
  let m (i j : Fin n) := B (Pi.single i 1) (Pi.single j 1)
  let u (i j : Fin n) := if i < j then m i j else 0
  have hu (i j : Fin n) : u i j + u j i = m i j := by
    rcases lt_trichotomy i j with h|h|h
    · simp [u, h, h.not_gt]
    · subst j; simp [u, m, halt]
    · simp [u, h, h.not_gt, m, hsym (Pi.single j 1)]
  have expand (h x : V) : B h x = ∑ i, ∑ j, m i j * h i * x j := by
    rw [coords (fun y ↦ B y x) (fun y z ↦ hadd y z x) h]; refine sum_congr rfl fun i _ ↦ ?_
    rw [hsym, coords (fun y ↦ B y (Pi.single i 1)) (fun y z ↦ hadd y z _) x, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_; rw [hsym, show m i j = _ from rfl, mul_right_comm]
  refine ⟨∑ i, ∑ j, C (u i j) * X i * X j, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦
      (totalDegree_mul ..).trans ((Nat.add_le_add_right (totalDegree_mul ..) _).trans ?_)
    simp
  intro x h; simp only [map_sum, map_mul, eval_C, eval_X, Pi.add_apply, expand]
  have e : (∑ i, ∑ j, u i j * x i * h j) = ∑ i, ∑ j, u j i * h i * x j := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_right_comm ..
  simp only [mul_add, add_mul, sum_add_distrib, e, ← hu]; abel
local notation "Mat" => V →ₗ[ZMod 2] V
private lemma extend_form (M : Mat) (W : Submodule (ZMod 2) V) (hal : ∀ h ∈ W, M h ⬝ᵥ h = 0)
    (hs : ∀ h ∈ W, ∀ x ∈ W, M h ⬝ᵥ x = M x ⬝ᵥ h) :
    ∃ P : Pol, P.totalDegree ≤ 2 ∧ ∀ h ∈ W, ∀ x, eval (x + h) P = eval x P + eval h P + M h ⬝ᵥ x := by
  obtain ⟨U, hu⟩ := W.exists_isCompl
  let p := W.projection U hu
  have mem (x : V) : p x ∈ W := (W.projectionOnto U hu x).property
  let B (x y : V) := M (p x) ⬝ᵥ y + M (p y) ⬝ᵥ (x + p x)
  have hB (x y z : V) : B (x + y) z = B x z + B y z := by
    simp only [B, map_add, add_dotProduct, dotProduct_add]; abel
  have hS (x y : V) : B x y = B y x := by
    simp only [B, dotProduct_add, hs (p x) (mem x) (p y) (mem y)]; abel
  have hA (x : V) : B x x = 0 := by
    simp only [B, dotProduct_add, hal _ (mem x), add_zero, CharTwo.add_self_eq_zero]
  obtain ⟨P, hd, hp⟩ := integrate B hB hS hA
  refine ⟨P, hd, fun h hh x ↦ ?_⟩
  have ph : p h = h := congrArg Subtype.val (W.projectionOnto_apply_of_mem_left hu hh)
  simp [hp, B, ph, CharTwo.add_self_eq_zero]
private def diag (M : Mat) (h : V) := χ (M h) h
private def row (f : V → ℂ) (M : Mat) (s x : V) := f x * f (x + s) * χ (M x) s
private lemma χ_left (a b x : V) : χ (a + b) x = χ a x * χ b x := by
  simp [χ, add_dotProduct, AddChar.map_add_eq_mul]
-- After multiplication by the diagonal sign, the restriction to a linear graph
-- is an average of autocorrelations. In particular its Fourier coefficients are nonnegative.
private lemma rows (f : V → ℂ) (M : Mat) (h : V) :
    (𝔼 s, ac (row f M s) h) = (spectrum f (h, M h) : ℂ) * diag M h := by
  rw [spectrum, ← four_ac, four, expect_mul]; refine Fintype.expect_equiv (Equiv.addLeft h) _ _ fun s ↦ ?_
  simp only [ac, expect_mul, Equiv.coe_addLeft]; refine expect_congr rfl fun x _ ↦ ?_
  have he : x + h + s + h = x + s := by rw [add_right_comm, add_assoc x h h, vadd, add_zero]
  simp only [row, diag, multiplicativeDerivative, Complex.star_def, map_mul, map_add,
    starRingEnd_self_apply, χ_conj, χ_add, χ_left, he, ← add_assoc x h s]
  ring_nf; rw [sq, χ_self, sq, χ_self]; ring
private lemma diag_pd (f : V → ℂ) (M : Mat) (a : V) : four (fun h ↦ (spectrum f (h, M h) : ℂ) * diag M h) a =
      ↑(𝔼 s, ‖four (row f M s) a‖ ^ 2) := by
  simp only [four, ← rows, expect_mul, Complex.ofReal_expect]; rw [expect_comm]
  exact expect_congr rfl fun s _ ↦ four_ac (row f M s) a
private lemma graph_pd (f : V → ℂ) (M : Mat) (q : V → ℂ) : 0 ≤ (𝔼 h, (spectrum f (h, M h) : ℂ) * ac q h).re := by
  simp_rw [← self_dual f (_, _), sum_mul]; rw [expect_sum_comm, Complex.re_sum]; refine sum_nonneg fun z _ ↦ ?_
  let g (h : V) := z.2 ⬝ᵥ h + z.1 ⬝ᵥ M h
  have hg (x y : V) : g (x + y) = g x + g y := by
    simp only [g, map_add, dotProduct_add]; abel
  let a : V := fun i ↦ g (Pi.single i 1)
  have hc (h : V) : symp (h, M h) z = χ a h := by
    rw [symp, χ, χ, ← AddChar.map_add_eq_mul]; exact congrArg ZMod.stdAddChar (coords g hg h)
  simp_rw [hc, mul_assoc, mul_comm (χ a _) (ac q _), ← mul_expect]; change 0 ≤ ((wt f z : ℂ) * four (ac q) a).re
  rw [four_ac, ← Complex.ofReal_mul, Complex.ofReal_re]; exact mul_nonneg (wt_nn ..) (sq_nonneg _)
private lemma pd_sq (g q : V → ℂ) (w : V → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hfour : ∀ a, four g a = ↑(w a)) (h0 : (g 0).re ≤ 1) :
    (𝔼 h, g h * q h).re ^ 2 ≤ (𝔼 h, g h * ac q h).re := by
  have hs : ∑ a, w a ≤ 1 := by
    rw [← inversion g 0] at h0
    simpa only [hfour, χ_zero, mul_one, Complex.re_sum, Complex.ofReal_re] using h0
  have e (r : V → ℂ) : (𝔼 h, g h * r h).re = ∑ a, w a * (four r a).re := by
    conv_lhs => arg 1; arg 2; ext h; lhs; rw [← inversion g h]
    simp only [sum_mul, expect_sum_comm, hfour, mul_assoc, mul_comm (χ _ _) (r _),
      ← mul_expect, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rfl
  rw [e, e]
  have hn (a : V) (_ : a ∈ univ) : 0 ≤ w a * (four (ac q) a).re := by
    rw [four_ac, Complex.ofReal_re]; exact mul_nonneg (hw a) (sq_nonneg _)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun a _ ↦ hw a) hn ?_).trans
    (mul_le_of_le_one_left (sum_nonneg hn) hs)
  intro a _; rw [four_ac, Complex.ofReal_re, mul_pow, ← mul_assoc, ← sq (w a)]
  exact mul_le_mul_of_nonneg_left (by rw [sq, Complex.sq_norm]; exact Complex.re_sq_le_normSq _) (sq_nonneg _)
private lemma graph_sq {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (M : Mat) : (𝔼 h, spectrum f (h, M h)) ^ 2 ≤
      (𝔼 h, (spectrum f (h, M h) : ℂ) * diag M h * ac (diag M) h).re := by
  have e := pd_sq (fun h ↦ (spectrum f (h, M h) : ℂ) * diag M h) (diag M) (fun a ↦ 𝔼 s, ‖four (row f M s) a‖ ^ 2)
    (fun a ↦ expect_nonneg fun _ _ ↦ sq_nonneg _) (diag_pd f M)
    (by simpa [diag, χ_zero] using spec_le hf (0, M 0))
  simpa only [diag, mul_assoc, χ_self, mul_one, Complex.re_expect, Complex.ofReal_re] using e
private def rad (M : Mat) : Submodule (ZMod 2) V where
  carrier := {h | M h ⬝ᵥ h = 0 ∧ ∀ x, M h ⬝ᵥ x = M x ⬝ᵥ h}
  zero_mem' := by simp
  add_mem' := by
    intro h k hh hk; refine ⟨?_, fun x ↦ ?_⟩
    · simp only [map_add, add_dotProduct, dotProduct_add, hh.1, hk.1, hh.2 k, zero_add,
        add_zero, CharTwo.add_self_eq_zero]
    · rw [map_add, add_dotProduct, dotProduct_add, hh.2 x, hk.2 x]
  smul_mem' := by
    intro a h hh
    rcases bit a with ha|ha
    · simp [ha]
    · rwa [ha, one_smul]
private lemma diag_ac (M : Mat) (h : V) : (diag M h + 1) * ac (diag M) h = if h ∈ rad M then (2 : ℂ) else 0 := by
  let g (x : V) := M h ⬝ᵥ x + M x ⬝ᵥ h
  have hg (x y : V) : g (x + y) = g x + g y := by
    simp only [g, map_add, add_dotProduct, dotProduct_add]; abel
  let a : V := fun i ↦ g (Pi.single i 1)
  have hc (x : V) : D h (diag M) x = χ x a * diag M h := by
    have hx : χ x a = χ (M h) x * χ (M x) h := by
      rw [χ_symm, χ, χ, χ, ← AddChar.map_add_eq_mul]; exact congrArg ZMod.stdAddChar (coords g hg x).symm
    rw [hx]
    simp only [multiplicativeDerivative, diag, Complex.star_def, χ_conj, map_mul, map_add, χ_left, χ_add]; ring_nf
    rw [sq, χ_self]; ring
  have hav : ac (diag M) h = (if a = 0 then 1 else 0) * diag M h := by
    rw [ac]; simp_rw [hc, ← expect_mul, Fintype.expect_eq_sum_div_card, χ_sum]
    split_ifs
    · rw [div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    · rw [zero_div]
  rw [hav]
  by_cases ha : a = 0
  · have hs (x : V) : M h ⬝ᵥ x = M x ⬝ᵥ h := by
      have hx : g x = a ⬝ᵥ x := coords g hg x
      unfold g at hx
      rwa [ha, zero_dotProduct, add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two] at hx
    rw [ite_eq_left ha, one_mul]
    by_cases hh : M h ⬝ᵥ h = 0
    · rw [ite_eq_left (show h ∈ rad M from ⟨hh, hs⟩), diag, χ, hh, AddChar.map_zero_eq_one]; norm_num
    · have hn : diag M h ≠ 1 := by
        rw [diag, χ, ← (ZMod.stdAddChar (N := 2)).map_zero_eq_one]; exact ZMod.injective_stdAddChar.ne hh
      have hd : diag M h + 1 = 0 := (mul_eq_zero.mp (show (diag M h - 1) * (diag M h + 1) = 0 by
          rw [mul_comm, ← sq_sub_sq, sq, diag, χ_self, one_pow, sub_self])).resolve_left (sub_ne_zero.mpr hn)
      rw [ite_eq_right (show h ∉ rad M from fun hm ↦ hh hm.1), hd, zero_mul]
  · have hn : h ∉ rad M := by
      intro hm; apply ha; ext i
      exact (congrArg (· + M (Pi.single i 1) ⬝ᵥ h) (hm.2 (Pi.single i 1))).trans (CharTwo.add_self_eq_zero _)
    rw [ite_eq_right ha, ite_eq_right hn, zero_mul, mul_zero]
-- The diagonal sign's autocorrelation vanishes off the radical of the symmetrized
-- form. Adding the two positive definite estimates also removes the nonzero diagonal.
private lemma graph_inverse {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (M : Mat) : ∃ P : Pol, P.totalDegree ≤ 2 ∧
      (𝔼 h, spectrum f (h, M h)) ^ 2 / 2 ≤ phaseCorrelation 2 n f P ^ 2 := by
  obtain ⟨P, hd, hp⟩ := extend_form M (rad M) (fun _ hh ↦ hh.1) (fun _ hh x _ ↦ hh.2 x)
  obtain ⟨a, ha⟩ := inverse_two (twist_le hf P)
  refine ⟨P + linP a, (totalDegree_add ..).trans (max_le hd ((linP_deg a).trans (by decide))), ?_⟩; rw [phase_four]
  refine le_trans ?_ ha; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have bound := add_le_add (graph_sq hf M) (graph_pd f M (diag M))
  rw [add_zero] at bound; refine bound.trans ?_
  rw [← Complex.add_re, ← expect_add_distrib, Complex.re_expect, expect_mul]; refine expect_le_expect fun h _ ↦ ?_
  have eq (a b c : ℂ) : a * b * c + a * c = a * ((b + 1) * c) := by ring
  rw [eq, diag_ac]
  split_ifs with hh
  · rw [twist_deriv f P h _ (hp h hh), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    norm_num
  · simp
private lemma graph_shift (f : V → ℂ) (M : Mat) (b : V) :
    ∑ h, spectrum f (h, M h + b) ≤ ∑ h, spectrum f (h, M h) := by
  have pos (z : V × V) : ∃ r : ℝ, 0 ≤ r ∧ ∑ h, symp (h, M h) z = (r : ℂ) := by
    let g (h : V) := z.2 ⬝ᵥ h + z.1 ⬝ᵥ M h
    have hg (x y : V) : g (x + y) = g x + g y := by
      simp only [g, map_add, dotProduct_add]; abel
    let a : V := fun i ↦ g (Pi.single i 1)
    have hc (h : V) : symp (h, M h) z = χ h a := by
      rw [symp, χ_symm h, χ, χ, χ, ← AddChar.map_add_eq_mul]; exact congrArg ZMod.stdAddChar (coords g hg h)
    simp_rw [hc, χ_sum]
    split_ifs
    · exact ⟨_, Nat.cast_nonneg (Fintype.card V), by simp⟩
    · exact ⟨0, le_rfl, by simp⟩
  have he (d : V) : ∑ h, spectrum f (h, M h + d) =
      ∑ z, ((wt f z : ℂ) * ((∑ h, symp (h, M h) z) * symp (0, d) z)).re := by
    rw [← Complex.ofReal_re (∑ h, spectrum f (h, M h + d)), Complex.ofReal_sum]
    have hj (h : V) : (h, M h + d) = (h, M h) + (0, d) := by simp
    simp only [← self_dual, hj, symp_add, sum_mul, mul_sum, Complex.re_sum]; rw [sum_comm]
  rw [he b, ← add_zero (∑ h, spectrum f (h, M h))]
  have h0 := he 0
  simp only [add_zero] at h0; rw [add_zero, h0]; refine sum_le_sum fun z _ ↦ ?_
  obtain ⟨r, hr, e⟩ := pos z
  rw [e, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, symp, χ_zero, one_mul,
    symp, χ_zero, χ_zero, one_mul, mul_one, Complex.ofReal_re]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_of_le_one_right (mul_nonneg (wt_nn ..) hr)
    ((Complex.re_le_norm _).trans (by simp [χ, AddChar.norm_apply]))
private lemma subsum {α β : Type} [Fintype α] [Fintype β] (i : α → β)
    (hi : Function.Injective i) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, g (i a) ≤ ∑ b, g b := by
  rw [← sum_image hi.injOn]; exact sum_le_univ_sum_of_nonneg (fun b ↦ hg b)
local notation "Space" => Submodule (ZMod 2) (V × V)
private lemma spec_row {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h : V) : ∑ a, spectrum f (h, a) ≤ 1 := by
  simp only [spectrum]; exact parseval_bound (deriv_bound hf h)
-- Split H into its vertical kernel and a complement. Row Parseval bounds the sum
-- in one order, and the affine graph bound controls it in the other order.
private lemma subspace_graph {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (H : Space) (a : V × V) :
    ∃ M : Mat, (∑ z : H, spectrum f (a+z.val)) ^ 2 ≤ (Fintype.card H : ℝ) * ∑ h, spectrum f (h, M h) := by
  let L := (LinearMap.fst (ZMod 2) V V).comp H.subtype
  let R := (LinearMap.snd (ZMod 2) V V).comp H.subtype
  let K := LinearMap.ker L
  obtain ⟨T, ht⟩ := K.exists_isCompl
  let F : T →ₗ[ZMod 2] V := L.comp T.subtype
  have inj : LinearMap.ker F = ⊥ := by
    apply eq_bot_iff.mpr; intro x hx; change x = 0
    exact Subtype.ext (Submodule.disjoint_def.mp ht.disjoint x.val (show x.val ∈ K from hx) x.property)
  have hinj : Function.Injective F := by
    intro x y hxy
    have hsub : x.val - y.val ∈ K := by
      change L (x.val - y.val) = 0
      rw [map_sub, sub_eq_zero]
      exact hxy
    have hT : x.val - y.val ∈ T := T.sub_mem x.property y.property
    exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp ht.disjoint _ hsub hT))
  obtain ⟨W, hW⟩ := (LinearMap.range F).exists_isCompl
  let eF := LinearEquiv.ofInjective F hinj
  let proj := (LinearMap.range F).projectionOnto W hW
  let M : Mat := ((R.comp T.subtype).comp eF.symm.toLinearMap).comp proj
  refine ⟨M, ?_⟩
  let e := (K.prodEquivOfIsCompl T ht).toEquiv
  let U (t : T) := a.1 + F t
  let B (k : K) := a.2 - M a.1 + R k
  have hsum : (∑ z : H, spectrum f (a+z.val)) = ∑ k : K, ∑ t : T, spectrum f (U t, M (U t) + B k) := by
    rw [← Equiv.sum_comp e (fun z : H ↦ spectrum f (a+z.val)), Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun t _ ↦ ?_
    change spectrum f (a.1 + L (k.val + t.val), a.2 + R (k.val + t.val)) = _
    have hk : L k.val = 0 := k.property
    rw [map_add, hk, zero_add, map_add, add_comm (R k.val)]
    have he : M (F t) = R t.val := by
      have hp : proj (F t) = eF t :=
        Submodule.projectionOnto_apply_left hW (eF t)
      simp only [M, LinearMap.comp_apply, hp, LinearEquiv.coe_coe, eF.symm_apply_apply]; rfl
    simp only [U, B, map_add, he]; change spectrum f (a.1 + F t,_) = _; congr 2; abel
  have c : (Fintype.card H : ℝ) = Fintype.card T * (Fintype.card K : ℝ) := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm]
  rw [hsum, sq, c, mul_assoc]
  refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ spec_nn ..) (Nat.cast_nonneg _)
  · rw [sum_comm]; refine sum_le_card_nsmul _ _ 1 (fun t _ ↦ ?_) |>.trans (by simp)
    have hi : Function.Injective (fun k : K ↦ M (U t) + B k) := by
      intro x y h
      have hx : L x.val = 0 := x.property
      have hy : L y.val = 0 := y.property
      exact Subtype.ext (Subtype.ext (Prod.ext (hx.trans hy.symm) (add_left_cancel (add_left_cancel h))))
    exact (subsum _ hi (fun a ↦ spectrum f (U t, a)) (fun _ ↦ spec_nn ..)).trans (spec_row hf (U t))
  · refine (sum_le_card_nsmul _ _ (∑ h, spectrum f (h, M h)) (fun k _ ↦ ?_)).trans (by simp)
    exact (subsum U (fun _ _ h ↦ LinearMap.ker_eq_bot.mp inj (add_left_cancel h))
      (fun h ↦ spectrum f (h, M h + B k)) (fun _ ↦ spec_nn ..)).trans (graph_shift f M (B k))
local notation "N" => (Fintype.card V : ℝ)

private lemma graph_mass {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {d : ℝ} (hd : 0 < d)
    (h : d ≤ gowersNormPow 3 f ^ 2) :
    ∃ M : Mat, d ^ 32 ≤ 𝔼 x, spectrum f (x, M x) := by
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hs : ∑ x, spectrum f x ≤ N := by
    rw [Fintype.sum_prod_type]
    exact (sum_le_card_nsmul _ _ 1 (fun x _ ↦ spec_row hf x)).trans (by simp)
  have e (x y : V × V) : wt f x * (wt f y * spectrum f (x+y)) =
      spectrum f x * spectrum f y * spectrum f (x+y) / N ^ 2 := by unfold wt; ring
  have hh := h.trans (triple_bound hf)
  simp only [mul_sum,e,← sum_div] at hh
  obtain ⟨K,a,hK⟩ := weightedPFR _ (spec_nn f) (spec_le hf) (fun x ↦ Prod.ext (vadd x.1) (vadd x.2))
    hn hd hs ((le_div_iff₀ (pow_pos hn 2)).mp hh)
  obtain ⟨M,hM⟩ := subspace_graph hf K a
  refine ⟨M,?_⟩
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ hn]
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card K : ℝ) from Nat.cast_pos.mpr Fintype.card_pos)
  rw [mul_comm]; exact hK.trans hM

/--
The case $s = 2$ in characteristic $2$ [GGMT25, Corollary 1.6]: there is a constant $C_5$
such that if $f : \mathbb{F}_2^n \to \mathbb{C}$ is $1$-bounded and
$\lVert f \rVert_{U^3} \ge 1/K$, then there is a quadratic polynomial
$P : \mathbb{F}_2^n \to \mathbb{F}_2$ with
$|\mathbb{E}_x f(x) (-1)^{P(x)}| \gg K^{-C_5}$. Here $\delta = 1/K \in (0, 1]$, and
`ZMod.stdAddChar` on `ZMod 2` is $t \mapsto (-1)^t$. The constants are absolute.
-/
public theorem green_56.variants.s_two_char_two :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (f : 𝔽 2 n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ 3 ≤ gowersNormPow 3 f →
          ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
            c * δ ^ C ≤ phaseCorrelation 2 n f P := by
  refine ⟨(Real.sqrt 2)⁻¹, ((2 ^ 3 * 2 * 32 : ℕ) : ℝ), by positivity, by positivity, ?_⟩
  intro n f hf δ hd _ hu
  obtain ⟨M,hm⟩ := graph_mass hf (d := (δ ^ 2 ^ 3) ^ 2) (by positivity) (pow_le_pow_left₀ (by positivity) hu 2)
  obtain ⟨P,hP,h⟩ := graph_inverse hf M
  refine ⟨P,hP,(sq_le_sq₀ (by positivity) (show 0 ≤ phaseCorrelation 2 n f P from norm_nonneg _)).mp (le_trans ?_ h)⟩
  rw [Real.rpow_natCast, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), inv_mul_eq_div, pow_mul, pow_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) (by norm_num)

end
end Green56
