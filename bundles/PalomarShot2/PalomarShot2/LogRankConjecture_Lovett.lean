module

public import Mathlib

@[expose] public section

namespace LogRankConjecture

inductive Protocol (X Y : Type*) : Type _
  | leaf (b : Bool) : Protocol X Y
  | sendLeft (f : X → Bool) (next : Bool → Protocol X Y) : Protocol X Y
  | sendRight (g : Y → Bool) (next : Bool → Protocol X Y) : Protocol X Y

def Protocol.eval {X Y : Type*} : Protocol X Y → X → Y → Bool
  | .leaf b, _, _ => b
  | .sendLeft f next, x, y => (next (f x)).eval x y
  | .sendRight g next, x, y => (next (g y)).eval x y

def Protocol.depth {X Y : Type*} : Protocol X Y → ℕ
  | .leaf _ => 0
  | .sendLeft _ next => 1 + max (next false).depth (next true).depth
  | .sendRight _ next => 1 + max (next false).depth (next true).depth

noncomputable def detCommComplexity {X Y : Type*} (f : X → Y → Bool) : ℕ :=
  sInf {d : ℕ | ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ d}

def commMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => if f x y then 1 else 0

/- The proof has three parts.

* Bound the correlation of a matrix of rectangle weights with Gaussian sines.
* Among all subrectangles maximize area times exp(-2048 √(R e)), where R bounds
  the rank and e is the density of ones. The correlation bound implies that
  at least half of this maximizing rectangle lies in a single zero rectangle.
* Peel off low-rank strips and communicate their labels. The resulting protocol
  has depth at most 300000 √r + 2, which suffices also at ranks zero and one.
-/

open Finset Real MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace
noncomputable section
variable {X Y : Type}

-- A linear functional on the cube is maximized at a vertex.
private lemma vertex [Fintype X] (a b : X → ℝ) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1) :
    ∃ s : Finset X, ∑ x, a x * b x ≤ ∑ x ∈ s, b x := by
  refine ⟨univ.filter (fun x => 0 ≤ b x), ?_⟩
  rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  split
  · exact mul_le_of_le_one_left ‹_› (ha x).2
  · exact mul_nonpos_of_nonneg_of_nonpos (ha x).1 (le_of_not_ge ‹_›)

private lemma fractional [Fintype X] [Fintype Y] (w : X → Y → ℝ) {D : ℝ}
    (h : ∀ s t, ∑ x ∈ s, ∑ y ∈ t, w x y ≤ D)
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ y, b y ∈ Set.Icc (0:ℝ) 1) :
    ∑ x, ∑ y, a x * (b y * w x y) ≤ D := by
  obtain ⟨s, hs⟩ := vertex a (fun x => ∑ y, b y * w x y) ha
  obtain ⟨t, ht⟩ := vertex b (fun y => ∑ x ∈ s, w x y) hb
  simp only [mul_sum] at hs ht
  rw [sum_comm] at ht
  exact hs.trans (ht.trans (by rw [sum_comm]; exact h s t))

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

private lemma cosInt (u : E) :
    ∫ z, cos ⟪z, u⟫ ∂stdGaussian E = exp (-‖u‖ ^ 2 / 2) := by
  have hi : Integrable (fun z => Complex.exp (↑⟪z, u⟫ * Complex.I)) (stdGaussian E) :=
    .of_bound (by fun_prop) 1 (by simp)
  have h := integral_re hi
  change (∫ z, (Complex.exp (↑⟪z, u⟫ * Complex.I)).re ∂stdGaussian E) =
    (charFun (stdGaussian E) u).re at h
  simpa only [Complex.exp_ofReal_mul_I_re, charFun_stdGaussian, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, Complex.ofReal_re] using h

-- Gaussian sine rounding. Orthogonal vectors give zero correlation exactly.
private lemma gaussian [Fintype X] [Fintype Y] (w : X → Y → ℝ) {D : ℝ}
    (h : ∀ s t, ∑ x ∈ s, ∑ y ∈ t, w x y ≤ D) (hw : ∑ x, ∑ y, w x y = D)
    (u : X → E) (v : Y → E) :
    ∑ x, ∑ y, -w x y * (exp (-(‖u x‖ ^ 2 + ‖v y‖ ^ 2) / 2) * sinh ⟪u x, v y⟫) ≤ 3 * D := by
  let F := fun x y (z : E) => (-w x y / 2) *
    (cos ⟪z, u x - v y⟫ - cos ⟪z, u x + v y⟫)
  have ic (a : E) : Integrable (fun z => cos ⟪z, a⟫) (stdGaussian E) :=
    .of_bound (by fun_prop) 1 (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hi (x y) : Integrable (F x y) (stdGaussian E) :=
    ((ic _).sub (ic _)).const_mul _
  have hb (a : ℝ) : (1 + sin a) / 2 ∈ Set.Icc (0:ℝ) 1 ∧
      (1 - sin a) / 2 ∈ Set.Icc (0:ℝ) 1 := by
    have := sin_le_one a
    have := neg_one_le_sin a
    constructor <;> constructor <;> linarith
  -- Add the two fractional rectangles with opposite signs. Their linear terms
  -- cancel, leaving the constant term and the product of the two sines.
  have hp (z : E) : ∑ x, ∑ y, F x y z ≤ 3 * D := by
    have h₁ := fractional w h _ _ (fun x => (hb ⟪z, u x⟫).1) (fun y => (hb ⟪z, v y⟫).2)
    have h₂ := fractional w h _ _ (fun x => (hb ⟪z, u x⟫).2) (fun y => (hb ⟪z, v y⟫).1)
    refine le_trans ?_ (show 2 * ((∑ x, ∑ y, (1 + sin ⟪z, u x⟫) / 2 * ((1 - sin ⟪z, v y⟫) / 2 * w x y)) +
        ∑ x, ∑ y, (1 - sin ⟪z, u x⟫) / 2 * ((1 + sin ⟪z, v y⟫) / 2 * w x y)) - D ≤ 3 * D by
      linarith only [h₁, h₂])
    rw [← hw]
    simp only [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      simp only [F, inner_sub_right, inner_add_right, cos_sub, cos_add]; ring)
  have H := integral_mono (integrable_finsetSum univ fun x _ =>
    integrable_finsetSum univ fun y _ => hi x y) (integrable_const (3 * D)) hp
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum univ fun y _ => hi x y)] at H
  simp only [integral_finsetSum _ (fun y _ => hi _ y), integral_const,
    probReal_univ, one_smul] at H
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)) H
  dsimp [F]
  rw [integral_const_mul, integral_sub (ic _) (ic _), cosInt, cosInt, norm_sub_sq_real,
    norm_add_sq_real, sinh_eq, ← mul_div_assoc, mul_sub, ← exp_add, ← exp_add]
  ring_nf
end

private def area (s : Finset X) (t : Finset Y) : ℝ := (s.card : ℝ) * t.card
private def mass (f : X → Y → Bool) (s : Finset X) (t : Finset Y) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ t, commMatrix f x y

private lemma entry (f : X → Y → Bool) (x : X) (y : Y) :
    commMatrix f x y = 0 ∨ commMatrix f x y = 1 := by simp [commMatrix]

private lemma mass_nn (f : X → Y → Bool) (s : Finset X) (t : Finset Y) : 0 ≤ mass f s t :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by simp [commMatrix]; split <;> norm_num

private lemma area_nn (s : Finset X) (t : Finset Y) : 0 ≤ area s t := by
  unfold area; positivity

private lemma prune [Fintype X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : X → E) {a : ℝ} (ha : 0 < a) (h : ∑ x, ‖u x‖ ^ 2 ≤ a * Fintype.card X) :
    ∃ s : Finset X, 7 * (Fintype.card X : ℝ) ≤ 8 * s.card ∧
      ∀ x ∈ s, ‖(√(8 * a))⁻¹ • u x‖ ≤ 1 := by
  classical
  let s := univ.filter fun x => ‖u x‖ ^ 2 ≤ 8 * a
  refine ⟨s, ?_, fun x hx => ?_⟩
  · have h₁ : ∑ _x ∈ univ \ s, 8 * a ≤ ∑ x, ‖u x‖ ^ 2 := by
      apply le_trans (sum_le_sum (s := univ \ s) (g := fun x => ‖u x‖ ^ 2) ?_)
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      · intro x hx
        simp only [s, mem_sdiff, mem_filter, mem_univ, true_and, not_le] at hx
        exact hx.le
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _),
      Nat.cast_sub (card_le_card (subset_univ _)), card_univ] at h₁
    apply le_of_mul_le_mul_left _ ha
    linarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity),
      mul_one, Real.le_sqrt (norm_nonneg _) (by positivity)]
    exact (mem_filter.mp hx).2

-- Project the coordinate vectors onto the column space. Their total square norm
-- is the rank, while that of the columns is precisely the number of ones.
private lemma factors [Fintype X] [Fintype Y] (f : X → Y → Bool) {R e : ℝ}
    (hm : 0 < (Fintype.card X : ℝ)) (hR : 0 < R) (he : 0 < e)
    (hr : (commMatrix f).rank ≤ R) (hd : mass f univ univ = e * area (univ : Finset X) (univ : Finset Y)) :
    ∃ (u : X → EuclideanSpace ℝ X) (v : Y → EuclideanSpace ℝ X) (s : Finset X) (t : Finset Y),
      area (univ : Finset X) (univ : Finset Y) ≤ 2 * area s t ∧
      (∀ x ∈ s, ‖u x‖ ≤ 1) ∧ (∀ y ∈ t, ‖v y‖ ≤ 1) ∧
      ∀ x y, ⟪u x, v y⟫ = commMatrix f x y / (8 * √(R * e)) := by
  classical
  let m : ℝ := Fintype.card X
  let L := (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm
  let V := (Submodule.span ℝ (Set.range (commMatrix f).col)).map L.toLinearMap
  let u (x : X) := V.orthogonalProjectionOnto (EuclideanSpace.single x 1)
  let v (y : Y) := L ((commMatrix f).col y)
  have hv (y) : v y ∈ V := Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self y))
  have hi (x y) : ⟪(u x : EuclideanSpace ℝ X), v y⟫ = commMatrix f x y := by
    change ⟪u x, (⟨v y, hv y⟩ : V)⟫ = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_trivial, one_mul]; rfl
  have hu : ∑ x, ‖(u x : EuclideanSpace ℝ X)‖ ^ 2 ≤ R / m * Fintype.card X := by
    let B := stdOrthonormalBasis ℝ V
    rw [show R / m * (Fintype.card X : ℝ) = R from div_mul_cancel₀ _ hm.ne']
    simp only [Submodule.norm_coe, ← B.sum_sq_inner_right, u,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [sum_comm]
    have hb (i) : ∑ x, ⟪(B i : EuclideanSpace ℝ X), EuclideanSpace.single x 1⟫ ^ 2 = 1 := by
      have hnorm : ‖(B i : EuclideanSpace ℝ X)‖ = 1 := B.orthonormal.1 i
      simpa [EuclideanSpace.inner_single_right, Real.norm_eq_abs, hnorm] using
        (EuclideanSpace.norm_sq_eq (B i : EuclideanSpace ℝ X)).symm
    simp only [hb, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, V,
      L.finrank_map_eq, ← Matrix.rank_eq_finrank_span_cols]
    exact hr
  have hv' : ∑ y, ‖v y‖ ^ 2 ≤ e * m * Fintype.card Y := by
    have heq (x y) : ‖(v y).ofLp x‖ ^ 2 = commMatrix f x y := by
      change ‖commMatrix f x y‖ ^ 2 = _
      rcases entry f x y with h|h <;> simp [h]
    simp only [EuclideanSpace.norm_sq_eq, heq]
    rw [sum_comm]
    exact le_of_eq (hd.trans (by simp [area, m, mul_assoc]))
  obtain ⟨s, hs, hs'⟩ := prune (fun x => (u x : EuclideanSpace ℝ X)) (by unfold m; positivity) hu
  obtain ⟨t, ht, ht'⟩ := prune v (by unfold m; positivity) hv'
  refine ⟨fun x => (√(8 * (R / m)))⁻¹ • (u x : EuclideanSpace ℝ X),
    fun y => (√(8 * (e * m)))⁻¹ • v y, s, t, ?_, hs', ht', fun x y => ?_⟩
  · simp only [area, card_univ]
    nlinarith [mul_le_mul hs ht (by positivity) (by positivity),
      show (0:ℝ) ≤ (Fintype.card X : ℝ) * Fintype.card Y by positivity]
  · have hm' : 0 < m := hm
    have hsq : √(8 * (R / m)) * √(8 * (e * m)) = 8 * √(R * e) := by
      rw [← Real.sqrt_mul (by positivity), show 8 * (R / m) * (8 * (e * m)) = 8 ^ 2 * (R * e) by
        field_simp, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 8)]
    rw [real_inner_smul_left, real_inner_smul_right, hi, ← mul_assoc, ← mul_inv, hsq, div_eq_mul_inv,
      mul_comm]

private lemma weight_sum (f : X → Y → Bool) (s : Finset X) (t : Finset Y) (c d : ℝ) :
    (∑ x ∈ s, ∑ y ∈ t, (c - d * commMatrix f x y)) = c * area s t - d * mass f s t := by
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, area, mass]
  ring

-- Suppose the full rectangle maximizes the sum of the weights w below.
-- On the part retained by pruning, each one would force 8θ ≥ 1 by Cauchy-Schwarz.
-- The Gaussian bound and maximality together imply 448θ ≤ 1 instead.
private lemma force [Fintype X] [Fintype Y] (f : X → Y → Bool) {R e : ℝ}
    (hm : 0 < area (univ : Finset X) (univ : Finset Y)) (hR : 1 ≤ R) (he : 0 < e)
    (he' : e ≤ 1 / 2) (hr : (commMatrix f).rank ≤ R)
    (hd : mass f univ univ = e * area (univ : Finset X) (univ : Finset Y))
    (h : ∀ s t, (√(R*e) + 1024 * √(R*e) ^ 2) * area s t - 1024 * R * mass f s t ≤
      √(R*e) * area (univ : Finset X) (univ : Finset Y)) :
    ∃ s t, area (univ : Finset X) (univ : Finset Y) ≤ 2 * area s t ∧
      ∀ x ∈ s, ∀ y ∈ t, f x y = false := by
  classical
  let θ := √(R * e)
  let N := area (univ : Finset X) (univ : Finset Y)
  have hrp : 0 < R := by linarith
  have ht : 0 < θ := by unfold θ; positivity
  have ht2 : θ ^ 2 = R * e := Real.sq_sqrt (by positivity)
  have hX : 0 < (Fintype.card X : ℝ) := by
    simp only [area, card_univ] at hm
    exact pos_of_mul_pos_left hm (by positivity)
  obtain ⟨u, v, s, t, ha, hu, hv, huv⟩ := factors f hX hrp he hr hd
  refine ⟨s, t, ha, fun i hi j hj => ?_⟩
  by_contra hij
  have hij' : commMatrix f i j = 1 := by simp [commMatrix, Bool.eq_true_of_not_eq_false hij]
  have hbig := (real_inner_le_norm (u i) (v j)).trans
    (show ‖u i‖ * ‖v j‖ ≤ 1 from (mul_le_mul_of_nonneg_right (hu i hi) (norm_nonneg _)).trans (by simpa only [one_mul] using hv j hj))
  rw [huv, hij', div_le_iff₀ (by positivity)] at hbig
  change 1 ≤ 1 * (8 * θ) at hbig
  let c := θ + 1024 * θ ^ 2
  let w := fun x y => c - 1024 * R * commMatrix f x y
  have hw (a b) : ∑ x ∈ a, ∑ y ∈ b, w x y ≤ θ * N := by
    unfold w; rw [weight_sum]; exact h a b
  have hw' : ∑ x, ∑ y, w x y = θ * N := by
    unfold w c N; rw [weight_sum, hd, ht2]; ring
  have hg := gaussian w hw hw' (fun x => if x ∈ s then u x else 0)
    (fun y => if y ∈ t then v y else 0)
  -- Only ones in s × t contribute. Each contributes at least 256R / (24θ).
  have hb : 256 * R * mass f s t ≤ 72 * θ ^ 2 * N := by
    rw [show 72 * θ ^ 2 * N = 24 * θ * (3 * (θ * N)) by ring]
    apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 24 * θ))
    unfold mass
    conv_lhs =>
      rw [← univ_inter s, ← sum_ite_mem]
    simp only [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx]
      conv_lhs => rw [← univ_inter t, ← sum_ite_mem, mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ t
      · simp only [ite_eq_left hy, ite_eq_left hx, huv]
        rcases entry f x y with hz|hz
        · simp [hz]
        have hx' := pow_le_one₀ (norm_nonneg _) (hu x hx) (n := 2)
        have hy' := pow_le_one₀ (norm_nonneg _) (hv y hy) (n := 2)
        have hex : 1 / 3 ≤ exp (-(‖u x‖ ^ 2 + ‖v y‖ ^ 2) / 2) := by
          apply le_trans _ (exp_le_exp.mpr (show -1 ≤ _ by linarith only [hx', hy']))
          rw [exp_neg, one_div]
          exact (inv_le_inv₀ (by norm_num) (exp_pos 1)).mpr (by linarith [exp_one_lt_d9])
        have hn : 256 * R ≤ -w x y := by
          unfold w c; rw [hz]
          nlinarith [mul_le_mul_of_nonneg_left he' hrp.le, sq_nonneg (θ - 1)]
        rw [hz, mul_one]
        calc
          _ = 24 * θ * (256 * R * (1 / 3 * (1 / (8 * θ)))) := by field_simp; ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hn (mul_le_mul hex (self_le_sinh_iff.mpr (by positivity))
              (by positivity) (exp_pos _).le) (by positivity) (by linarith)
      · simp [hy]
    · simp [hx]
  have hs := hw s t
  unfold w at hs
  rw [weight_sum] at hs
  change N ≤ 2 * area s t at ha
  have hc : 0 ≤ c := by unfold c; positivity
  have hca := mul_le_mul_of_nonneg_left ha hc
  unfold c at hca hs
  have hN : 0 < N := hm
  have hpos := mul_pos ht hN
  linarith only [hca, hs, hb, hpos, mul_le_mul_of_nonneg_right hbig hpos.le]

-- Maximizing penalized area replaces iteration. The tangent to the exponential
-- gives a single linear weight for which the entire chosen rectangle is optimal.
private lemma tangent {R e N m a : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (h : a * exp (-2048 * √(R * (m/a))) ≤ N * exp (-2048 * √(R*e))) :
    (√(R*e) + 1024 * √(R*e) ^ 2) * a - 1024 * R * m ≤ √(R*e) * N := by
  let z := √(R*e)
  let y := √(R*(m/a))
  have hh : a * exp (2048 * (z-y)) ≤ N := by
    rw [show 2048 * (z-y) = -2048 * y - -2048 * z by ring, exp_sub,
      ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
    exact h
  have hy : y ^ 2 * a ≤ R * m := by
    rw [show y ^ 2 = R * (m/a) from sq_sqrt (by positivity), mul_assoc]
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha, mul_zero, mul_zero]; positivity
    · rw [div_mul_cancel₀ _ ha.ne']
  have h₁ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (add_one_le_exp (2048 * (z-y))) ha).trans hh) (show 0 ≤ z by unfold z; positivity)
  change (z + 1024 * z ^ 2) * a - 1024 * R * m ≤ z * N
  linarith only [h₁, hy, mul_nonneg (sq_nonneg (z-y)) ha]

-- The full matrix is an admissible competitor. Its area and density bound the
-- area from below and the density from above at the maximum.
private lemma thin [Fintype X] [Fintype Y] (f : X → Y → Bool) {R : ℝ}
    (hR : 1 ≤ R) (hr : (commMatrix f).rank ≤ R)
    (hN : 0 < area (univ : Finset X) (univ : Finset Y))
    (hd : 2 * mass f univ univ ≤ area (univ : Finset X) (univ : Finset Y)) :
    ∃ s t, area (univ : Finset X) (univ : Finset Y) * exp (-2048 * √R) ≤ 2 * area s t ∧
      ∀ x ∈ s, ∀ y ∈ t, f x y = false := by
  classical
  let N := area (univ : Finset X) (univ : Finset Y)
  let d (s : Finset X) (t : Finset Y) := mass f s t / area s t
  let b (e : ℝ) := exp (-2048 * √(R*e))
  have hp : 0 < R := by linarith
  have anti : StrictAntiOn b (Set.Ici 0) := by
    intro x hx y _ hxy
    exact exp_lt_exp.mpr (mul_lt_mul_of_neg_left
      (sqrt_lt_sqrt (mul_nonneg hp.le hx) (mul_lt_mul_of_pos_left hxy hp)) (by norm_num))
  obtain ⟨⟨s,t⟩, _, h⟩ := exists_max_image (univ : Finset (Finset X × Finset Y))
    (fun p => area p.1 p.2 * b (d p.1 p.2)) univ_nonempty
  let e := d s t
  have he : 0 ≤ e := div_nonneg (mass_nn _ _ _) (area_nn _ _)
  have hm : N * b (1/2) ≤ area s t * b e := by
    apply le_trans _ (h (univ, univ) (mem_univ _))
    have h₀ : d univ univ ≤ 1/2 := (div_le_iff₀ hN).mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (anti.antitoneOn
      (div_nonneg (mass_nn _ _ _) hN.le) (by norm_num : (0:ℝ) ≤ 1/2) h₀) hN.le
  have hst : 0 < area s t := pos_of_mul_pos_left
    ((mul_pos hN (show 0 < b (1/2) from exp_pos _)).trans_le hm) (exp_pos _).le
  have he' : e ≤ 1/2 := by
    have hle : area s t ≤ N := by
      simp only [N, area, card_univ]
      exact mul_le_mul (by exact_mod_cast card_le_univ s) (by exact_mod_cast card_le_univ t)
        (by positivity) (by positivity)
    by_contra! hlt
    exact (not_lt_of_ge hm) (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hle
      (anti (by norm_num : (0:ℝ) ≤ 1/2) he hlt) (exp_pos _).le hN)
  have hsize : N * exp (-2048 * √R) ≤ area s t := by
    have hb : b e ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (sqrt_nonneg _))
    apply le_trans _ (hm.trans (mul_le_of_le_one_right hst.le hb))
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (sqrt_le_sqrt (by linarith : R * (1/2) ≤ R)) (by norm_num))) hN.le
  have hme : mass f s t = e * area s t := (div_mul_cancel₀ _ hst.ne').symm
  rcases he.eq_or_lt with hz|he
  · refine ⟨s, t, by change N * _ ≤ _; linarith, fun x hx y hy => ?_⟩
    have hn (i j) : 0 ≤ commMatrix f i j := by rcases entry f i j with h|h <;> simp [h]
    have hl : commMatrix f x y ≤ mass f s t :=
      (single_le_sum (fun j _ => hn x j) hy).trans
        (single_le_sum (f := fun i => ∑ j ∈ t, commMatrix f i j)
          (fun i _ => sum_nonneg fun j _ => hn i j) hx)
    by_contra hxy
    rw [show commMatrix f x y = 1 by simp [commMatrix, Bool.eq_true_of_not_eq_false hxy]] at hl
    rw [← hz, zero_mul] at hme
    linarith
  let g (x : s) (y : t) := f x y
  have hA : area (univ : Finset s) (univ : Finset t) = area s t := by simp [area]
  have hM : mass g univ univ = mass f s t := by
    unfold mass
    change ∑ x : s, ∑ y : t, commMatrix f x y = _
    simp only [sum_coe_sort]
    exact sum_coe_sort s (fun x => ∑ y ∈ t, commMatrix f x y)
  have H := force g (R := R) (e := e) (by rwa [hA]) hR he he'
    ((Nat.cast_le.mpr ((commMatrix f).rank_submatrix_le (Subtype.val : s → X) (Subtype.val : t → Y))).trans hr)
    (by rw [hA, hM, hme])
  have img (u : Finset s) (v : Finset t) :
      area (u.image Subtype.val) (v.image Subtype.val) = area u v := by
    simp only [area, card_image_of_injective _ Subtype.val_injective]
  obtain ⟨u,v,huv,hz⟩ := H (by
    intro u v
    have hm' : mass f (u.image Subtype.val) (v.image Subtype.val) = mass g u v := by
      simp only [mass, sum_image Subtype.val_injective.injOn]; rfl
    have ht := h (u.image Subtype.val, v.image Subtype.val) (mem_univ _)
    change area _ _ * b (d _ _) ≤ area s t * b e at ht
    unfold d at ht
    rw [img, hm'] at ht
    rw [hA]
    exact tangent hp.le (mass_nn _ _ _) (area_nn _ _) ht)
  refine ⟨u.image Subtype.val,v.image Subtype.val, ?_, ?_⟩
  · rw [img]; rw [hA] at huv; exact hsize.trans huv
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hz i hi j hj

variable [Fintype X] [Fintype Y]

private lemma flip_rank (f : X → Y → Bool) :
    (commMatrix fun x y => !f x y).rank ≤ (commMatrix f).rank + 1 := by
  let S := Submodule.span ℝ (Set.range (commMatrix f).col)
  let T := Submodule.span ℝ (Set.range fun _ : Unit => (1 : X → ℝ))
  have ht : finrank ℝ T ≤ 1 := by
    simpa [T, Set.finrank] using finrank_range_le_card (R := ℝ) (fun _ : Unit => (1 : X → ℝ))
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono (t := S ⊔ T) (Submodule.span_le.mpr ?_))
    (show finrank ℝ ↥(S ⊔ T) ≤ finrank ℝ S + 1 by
      have := Submodule.finrank_sup_add_finrank_inf_eq S T; omega)
  rintro _ ⟨y, rfl⟩
  have he : (commMatrix fun x y => !f x y).col y = 1 - (commMatrix f).col y := by
    funext x; simp [commMatrix]; cases f x y <;> norm_num
  rw [he]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨(),rfl⟩))
    (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self _)))

-- Rank-nullity for restriction to A, first on all columns, then on columns in B.
private lemma strips (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y) :
    (M.submatrix (Subtype.val : A → X) id).rank + (M.submatrix id (Subtype.val : B → Y)).rank ≤
      M.rank + (M.submatrix (Subtype.val : A → X) (Subtype.val : B → Y)).rank := by
  let L := LinearMap.funLeft ℝ ℝ (Subtype.val : A → X)
  have h (S : Submodule ℝ (X → ℝ)) :
      finrank ℝ (S.map L) + finrank ℝ ↥(S ⊓ L.ker) = finrank ℝ S := by
    have eq := (L.domRestrict S).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at eq
    exact eq
  let S := Submodule.span ℝ (Set.range M.col)
  let T := Submodule.span ℝ (Set.range (M.submatrix id (Subtype.val : B → Y)).col)
  have ht : T ≤ S := Submodule.span_mono (by rintro _ ⟨y,rfl⟩; exact ⟨y.val,rfl⟩)
  have hh := Submodule.finrank_mono (inf_le_inf_left L.ker ht)
  rw [inf_comm, inf_comm L.ker] at hh
  have hs := h S
  have hb := h T
  rw [show S.map L = Submodule.span ℝ (Set.range (M.submatrix (Subtype.val : A → X) id).col)
    by unfold S; rw [Submodule.map_span, ← Set.range_comp]; rfl] at hs
  rw [show T.map L = Submodule.span ℝ (Set.range (M.submatrix (Subtype.val : A → X)
    (Subtype.val : B → Y)).col) by unfold T; rw [Submodule.map_span, ← Set.range_comp]; rfl] at hb
  simp only [Matrix.rank_eq_finrank_span_cols]
  unfold S T at *
  omega

private lemma rect (f : X → Y → Bool) {r : ℕ} (hr : (commMatrix f).rank ≤ r)
    (hN : 0 < area (univ : Finset X) (univ : Finset Y)) :
    (∃ (A : Finset X) (B : Finset Y),
      area (univ : Finset X) (univ : Finset Y) * exp (-2048 * √((r:ℝ)+1)) ≤ 2 * area A B ∧
      ((commMatrix f).submatrix (Subtype.val : A → X) id).rank ≤ (r+1)/2) ∨
    ∃ (A : Finset X) (B : Finset Y),
      area (univ : Finset X) (univ : Finset Y) * exp (-2048 * √((r:ℝ)+1)) ≤ 2 * area A B ∧
      ((commMatrix f).submatrix id (Subtype.val : B → Y)).rank ≤ (r+1)/2 := by
  have aux : ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      area (univ : Finset X) (univ : Finset Y) * exp (-2048 * √((r:ℝ)+1)) ≤ 2 * area A B ∧
      ∀ x ∈ A, ∀ y ∈ B, f x y = b := by
    have hR : 1 ≤ (r : ℝ) + 1 := by simp
    by_cases hd : 2 * mass f univ univ ≤ area (univ : Finset X) (univ : Finset Y)
    · obtain ⟨s,t,h,h'⟩ := thin f hR (by exact_mod_cast Nat.le_succ_of_le hr) hN hd
      exact ⟨s,t,false,h,h'⟩
    · let g := fun x y => !f x y
      have eq : mass g univ univ = area (univ : Finset X) (univ : Finset Y) - mass f univ univ := by
        have he (x y) : commMatrix g x y = 1 - 1 * commMatrix f x y := by
          simp [commMatrix, g]; cases f x y <;> norm_num
        unfold mass
        simp only [he]
        simpa only [one_mul, mass] using weight_sum f univ univ 1 1
      have hg : (commMatrix g).rank ≤ r + 1 := (flip_rank f).trans (by omega)
      obtain ⟨s,t,h,h'⟩ := thin g hR (by exact_mod_cast hg) hN (by linarith)
      exact ⟨s,t,true,h, fun x hx y hy => by simpa [g] using h' x hx y hy⟩
  obtain ⟨A,B,b,h,h'⟩ := aux
  have hone : ((commMatrix f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)).rank ≤ 1 := by
    let u := fun _ : A => if b then (1:ℝ) else 0
    have he : (commMatrix f).submatrix (Subtype.val : A → X) (Subtype.val : B → Y) =
        Matrix.vecMulVec u (fun _ => 1) := by
      ext x y; simp [Matrix.vecMulVec_apply, commMatrix, u, h' x x.property y y.property]
    rw [he]; exact Matrix.rank_vecMulVec_le _ _
  have hh := strips (commMatrix f) A B
  by_cases hl : ((commMatrix f).submatrix (Subtype.val : A → X) id).rank ≤ (r+1)/2
  · exact Or.inl ⟨A,B,h,hl⟩
  · exact Or.inr ⟨A,B,h,by omega⟩

-- Values on a basis of columns determine the entire Boolean row.
omit [Fintype X] in
private lemma row_count (f : X → Y → Bool) [Fintype (Set.range f)] :
    Fintype.card (Set.range f) ≤ 2 ^ (commMatrix f).rank := by
  classical
  obtain ⟨I, a, ha, hs, hl⟩ := exists_linearIndependent' ℝ (commMatrix f).col
  let := Fintype.ofInjective a ha
  let g := fun x : Set.range f => fun i : I => x.val (a i)
  have hg : Function.Injective g := by
    rintro ⟨_, x, rfl⟩ ⟨_, x', rfl⟩ h
    ext y
    have hh : (commMatrix f).col y ∈ Submodule.span ℝ (Set.range ((commMatrix f).col ∘ a)) :=
      hs.symm ▸ Submodule.subset_span (Set.mem_range_self y)
    have eq : (commMatrix f).col y x = (commMatrix f).col y x' := by
      generalize (commMatrix f).col y = z at hh ⊢
      induction hh using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        have hi : f x (a i) = f x' (a i) := congrFun h i
        simp [commMatrix, hi]
      | zero => rfl
      | add _ _ _ _ hi hj => simp [hi, hj]
      | smul _ _ _ hi => simp [hi]
    change f x y = f x' y
    simp only [Matrix.col_apply, commMatrix] at eq
    cases h₁ : f x y <;> cases h₂ : f x' y <;> simp_all only [Bool.false_eq_true,
      ite_false, ite_true, zero_ne_one, one_ne_zero]
  rw [Matrix.rank_eq_finrank_span_cols, ← hs, finrank_span_eq_card hl]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective g hg

section
omit [Fintype X] [Fintype Y]
private def pull {U V : Type} (a : U → X) (b : V → Y) : Protocol X Y → Protocol U V
  | .leaf c => .leaf c
  | .sendLeft h p => .sendLeft (h ∘ a) (fun i => pull a b (p i))
  | .sendRight h p => .sendRight (h ∘ b) (fun i => pull a b (p i))

private lemma pulled {U V : Type} (a : U → X) (b : V → Y) (P : Protocol X Y) :
    (pull a b P).depth = P.depth ∧ ∀ x y, (pull a b P).eval x y = P.eval (a x) (b y) := by
  induction P with
  | leaf _ => simp [pull, Protocol.depth, Protocol.eval]
  | sendLeft _ _ ih | sendRight _ _ ih =>
    simp [pull, Protocol.depth, Protocol.eval, fun i => (ih i).1, fun i => (ih i).2]

private def swap : Protocol X Y → Protocol Y X
  | .leaf c => .leaf c
  | .sendLeft h p => .sendRight h (fun i => swap (p i))
  | .sendRight h p => .sendLeft h (fun i => swap (p i))

private lemma swapped (P : Protocol X Y) :
    (swap P).depth = P.depth ∧ ∀ y x, (swap P).eval y x = P.eval x y := by
  induction P with
  | leaf _ => simp [swap, Protocol.depth, Protocol.eval]
  | sendLeft _ _ ih | sendRight _ _ ih =>
    simp [swap, Protocol.depth, Protocol.eval, fun i => (ih i).1, fun i => (ih i).2]

private lemma send (n : ℕ) (a : X → ℕ) (P : ℕ → Protocol X Y) {D : ℝ}
    (hp : ∀ i, ((P i).depth : ℝ) ≤ D) :
    ∃ Q : Protocol X Y, (Q.depth : ℝ) ≤ n + D ∧
      ∀ x y, a x < 2 ^ n → Q.eval x y = (P (a x)).eval x y := by
  induction n generalizing a P with
  | zero =>
    refine ⟨P 0, by simpa using hp 0, fun x y hx => ?_⟩
    simp only [pow_zero, Nat.lt_one_iff] at hx
    rw [hx]
  | succ n ih =>
    obtain ⟨L,hL,eL⟩ := ih a P hp
    obtain ⟨R,hR,eR⟩ := ih (fun x => a x - 2^n) (fun i => P (i+2^n)) (fun _ => hp _)
    refine ⟨.sendLeft (fun x => decide (2^n ≤ a x)) (fun b => if b then R else L), ?_, ?_⟩
    · simp only [Protocol.depth, Bool.false_eq_true, ite_false, ite_true, Nat.cast_add,
        Nat.cast_zero, Nat.cast_max, Nat.cast_succ]
      linarith [max_le hL hR]
    · intro x y hx
      rw [pow_succ] at hx
      by_cases h : 2 ^ n ≤ a x
      · simpa [Protocol.eval, h, Nat.sub_add_cancel h] using eR x y (by omega)
      · simpa [Protocol.eval, h] using eL x y (by omega)

private def solves (f : X → Y → Bool) (D : ℝ) : Prop :=
  ∃ P : Protocol X Y, (P.depth : ℝ) ≤ D ∧ ∀ x y, P.eval x y = f x y

end

omit [Fintype Y] in
private lemma small (f : X → Y → Bool) (hx : Fintype.card X ≤ 2) : solves f 2 := by
  classical
  let a := fun x => ((Fintype.equivFin X) x).val
  have hi : Function.Injective a := Fin.val_injective.comp (Fintype.equivFin X).injective
  let P := fun i => Protocol.sendRight (X := X) (fun y => decide (∃ x, a x = i ∧ f x y)) Protocol.leaf
  obtain ⟨Q,hQ,eQ⟩ := send 1 a P (D := 1) (by simp [P, Protocol.depth])
  refine ⟨Q, by norm_num at hQ; exact_mod_cast hQ, fun x y => ?_⟩
  rw [eQ x y (lt_of_lt_of_le ((Fintype.equivFin X) x).isLt (by simpa using hx))]
  simp [P, Protocol.eval, hi.eq_iff]

-- Each input has a label from 0 through n. For each pair of labels it suffices
-- to have a protocol correct on the inputs carrying that pair.
private def cells (f : X → Y → Bool) (n : ℕ) (D : ℝ) : Prop :=
  ∃ (a : X → ℕ) (b : Y → ℕ), (∀ x, a x ≤ n) ∧ (∀ y, b y ≤ n) ∧
    ∀ i j, ∃ P : Protocol X Y, (P.depth : ℝ) ≤ D ∧
      ∀ x y, a x = i → b y = j → P.eval x y = f x y

section
omit [Fintype X] [Fintype Y]
private lemma cells_swap {f : X → Y → Bool} {n : ℕ} {D : ℝ} (h : cells f n D) :
    cells (fun y x => f x y) n D := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  refine ⟨b,a,hb,ha,fun j i => ?_⟩
  obtain ⟨P,hP,eP⟩ := h i j
  exact ⟨swap P, by rwa [(swapped P).1], fun y x hy hx =>
    ((swapped P).2 y x).trans (eP x y hx hy)⟩

private lemma extend {p : X → Prop} {D : ℝ} (hd : 0 ≤ D) (P : Protocol (Subtype p) Y)
    (hP : (P.depth : ℝ) ≤ D) : ∃ Q : Protocol X Y, (Q.depth : ℝ) ≤ D ∧
      ∀ (x : Subtype p) y, Q.eval x.val y = P.eval x y := by
  classical
  by_cases h : Nonempty (Subtype p)
  · let a := fun x => if hx : p x then (⟨x,hx⟩ : Subtype p) else Classical.choice h
    refine ⟨pull a id P, by rwa [(pulled a id P).1], fun x y => ?_⟩
    rw [(pulled a id P).2]; simp [a, x.property]
  · exact ⟨.leaf false, by simpa [Protocol.depth] using hd, fun x => (h ⟨x⟩).elim⟩

-- Give the new strip label zero and increase every old row label by one.
-- This strip has a protocol valid for all columns, whatever their labels.
private lemma attach_strip (f : X → Y → Bool) (A : Finset X) {D : ℝ} {n : ℕ} (hd : 0 ≤ D)
    (left : solves (fun (x : A) y => f x y) D)
    (rest : cells (fun (x : {x // x ∉ A}) y => f x y) n D) : cells f (n+1) D := by
  classical
  obtain ⟨P,hP,eP⟩ := left
  obtain ⟨Q,hQ,eQ⟩ := extend hd P hP
  obtain ⟨a,b,ha,hb,h⟩ := rest
  let a' (x : X) := if hx : x ∉ A then a ⟨x,hx⟩ + 1 else 0
  refine ⟨a',b,fun x => ?_,fun y => Nat.le_succ_of_le (hb y),fun i j => ?_⟩
  · unfold a'; split
    · exact Nat.succ_le_succ (ha _)
    · exact Nat.zero_le _
  · cases i with
    | zero =>
      refine ⟨Q,hQ,fun x y hx _ => ?_⟩
      have hxa : x ∈ A := by by_contra hn; simp [a', hn] at hx
      exact (eQ ⟨x,hxa⟩ y).trans (eP _ _)
    | succ i =>
      obtain ⟨R,hR,eR⟩ := h i j
      obtain ⟨T,hT,eT⟩ := extend hd R hR
      refine ⟨T,hT,fun x y hx hy => ?_⟩
      have hxa : x ∉ A := by intro hn; simp [a', hn] at hx
      exact (eT ⟨x,hxa⟩ y).trans (eR _ _ (by simpa [a', hxa] using hx) hy)

private lemma send_cells (f : X → Y → Bool) {D : ℝ} {k : ℕ} (h : cells f (2^k) D) :
    solves f (↑(k+1 : ℕ) + (↑(k+1 : ℕ) + D)) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  choose P hP eP using h
  have aux (i : ℕ) : ∃ Q : Protocol Y X, (Q.depth : ℝ) ≤ ↑(k+1 : ℕ) + D ∧
      ∀ y x, Q.eval y x = (P i (b y)).eval x y := by
    obtain ⟨Q,hQ,eQ⟩ := send (k+1) b (fun j => swap (P i j)) (D := D)
      (fun j => by rw [(swapped _).1]; exact hP i j)
    refine ⟨Q,hQ,fun y x => ?_⟩
    rw [eQ y x (by rw [pow_succ]; have := hb y; have := Nat.two_pow_pos k; omega), (swapped _).2]
  choose Q hQ eQ using aux
  obtain ⟨T,hT,eT⟩ := send (k+1) a (fun i => swap (Q i)) (D := ↑(k+1 : ℕ) + D)
    (fun i => by rw [(swapped _).1]; exact hQ i)
  refine ⟨T,hT,fun x y => ?_⟩
  rw [eT x y (by rw [pow_succ]; have := ha x; have := Nat.two_pow_pos k; omega),
    (swapped _).2, eQ, eP _ _ _ _ rfl rfl]
end

private def rate (r : ℕ) := exp (-2048 * √((r:ℝ)+1)) / 2

private lemma shrink {n r : ℕ} (A : Finset X) (B : Finset Y)
    (hs : area (univ : Finset X) (univ : Finset Y) * exp (-2048 * √((r:ℝ)+1)) ≤ 2 * area A B)
    (h : area (univ : Finset X) (univ : Finset Y) < exp (↑(n+1 : ℕ) * rate r))
    [Fintype {x // x ∉ A}] :
    area (univ : Finset {x // x ∉ A}) (univ : Finset Y) < exp (n * rate r) := by
  let N := area (univ : Finset X) (univ : Finset Y)
  have h₁ : N * rate r ≤ (A.card : ℝ) * Fintype.card Y := by
    have hb : area A B ≤ (A.card : ℝ) * Fintype.card Y :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ B) (by positivity)
    unfold rate N; linarith
  have h₂ : area (univ : Finset {x // x ∉ A}) (univ : Finset Y) =
      N - (A.card : ℝ) * Fintype.card Y := by
    simp only [area, N, card_univ, Fintype.card_subtype_compl (fun x => x ∈ A),
      Fintype.card_coe, Nat.cast_sub (card_le_univ A), sub_mul]
  rw [h₂]
  apply lt_of_le_of_lt (show N - (A.card : ℝ) * Fintype.card Y ≤ N * exp (-rate r) by
    linarith only [h₁, mul_le_mul_of_nonneg_left (add_one_le_exp (-rate r))
      (show 0 ≤ N from area_nn _ _)])
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right h (exp_pos _))
  rw [← exp_add, Nat.cast_add, Nat.cast_one]; ring_nf

-- One removal reduces the area by a factor at most exp(-rate r). Thus n
-- removals suffice whenever the starting area is less than exp(n * rate r).
private lemma peel {r : ℕ} {D : ℝ} (hd : 0 ≤ D)
    (ih : ∀ {U V : Type} [Fintype U] [Fintype V] (g : U → V → Bool),
      (commMatrix g).rank ≤ (r+1)/2 → solves g D)
    (n : ℕ) (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r)
    (h : area (univ : Finset X) (univ : Finset Y) < exp (n * rate r)) : cells f n D := by
  classical
  induction n generalizing X Y
  all_goals
    by_cases hn : 0 < area (univ : Finset X) (univ : Finset Y)
    case neg =>
      refine ⟨fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _,
        fun _ _ => ⟨.leaf false, by simpa [Protocol.depth] using hd, fun x y => ?_⟩⟩
      have : Nonempty X := ⟨x⟩
      have : Nonempty Y := ⟨y⟩
      exact (hn (by simp only [area, card_univ]; positivity)).elim
  · simp only [area, card_univ, ← Nat.cast_mul] at hn h
    simp only [Nat.cast_zero, zero_mul, exp_zero] at h
    exact ((Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.cast_pos.mp hn))).not_gt
      (by exact_mod_cast h)).elim
  · rename_i n rec _ _
    rcases rect f hr hn with ⟨A,B,hs,hl⟩|⟨A,B,hs,hl⟩
    · exact attach_strip f A hd (ih _ hl) (rec _ ((commMatrix f).rank_submatrix_le _ id |>.trans hr)
        (shrink A B hs h))
    · apply cells_swap (f := fun y x => f x y)
      apply attach_strip _ B hd
      · apply ih
        rw [← Matrix.rank_transpose]; exact hl
      · apply rec
        · rw [← Matrix.rank_transpose]
          exact ((commMatrix f).rank_submatrix_le id (Subtype.val : {y // y ∉ B} → Y)).trans hr
        · apply shrink B A
          · simpa only [area, mul_comm, mul_left_comm, mul_assoc] using hs
          · simpa only [area, mul_comm, mul_left_comm, mul_assoc] using h

private def cost (r : ℕ) : ℝ := 300000 * √(r : ℝ) + 2

private lemma budget (r : ℕ) (hr : 2 ≤ r) : ∃ k : ℕ,
    (2 : ℝ)^r * 2^r < exp (↑(2^k : ℕ) * rate r) ∧
    ↑(k+1 : ℕ) + (↑(k+1 : ℕ) + cost ((r+1)/2)) ≤ cost r := by
  let k := ⌈10000 * √(r:ℝ)⌉₊
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
  have hs : 1 ≤ √(r:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hu : √((r:ℝ)+1) ≤ 2 * √(r:ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have hk : 10000 * √(r:ℝ) ≤ k := Nat.le_ceil _
  have aux (n : ℕ) : (2:ℝ)^n = exp (n * log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  refine ⟨k, ?_, ?_⟩
  · rw [aux r, ← exp_add, exp_lt_exp, rate, Nat.cast_pow, Nat.cast_ofNat, aux k,
      ← mul_div_assoc, ← exp_add]
    have ht : 2 * √(r:ℝ) + 2 < ↑k * log 2 + -2048 * √((r:ℝ)+1) := by
      linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]
    have hl : 4 * (r:ℝ) ≤ exp (2 * √(r:ℝ) + 2) := by
      rw [exp_add, two_mul, exp_add, show (2:ℝ) = 1 + 1 by norm_num, exp_add]
      have hex := add_one_le_exp √(r:ℝ)
      have h₀ := add_one_le_exp 1
      have h₁ : (r:ℝ) ≤ exp √(r:ℝ) * exp √(r:ℝ) := by nlinarith
      have h₂ : 4 ≤ exp 1 * exp 1 := by nlinarith
      exact (mul_comm (4:ℝ) (r:ℝ)).le.trans (mul_le_mul h₁ h₂ (by norm_num) (by positivity))
    linarith only [hl.trans_lt (exp_lt_exp.mpr ht),
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) r), hr']
  · have hn : 2 * ((r+1)/2) ≤ r+1 := by omega
    have hn' : 2 * (↑((r+1)/2 : ℕ) : ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hn
    have hd : √(↑((r+1)/2 : ℕ) : ℝ) ≤ 9/10 * √(r:ℝ) := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    have hceil : (k:ℝ) < 10000 * √(r:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    unfold cost
    push_cast
    linarith

-- Remove duplicate inputs at every rank scale. The two label messages cost
-- O(√r) bits at this scale, so their costs form a geometric series.
private lemma root (r : ℕ) (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) :
    solves f (cost r) := by
  classical
  induction r using Nat.strong_induction_on generalizing X Y with
  | h r ih =>
    let t := fun y x => f x y
    let a := Set.rangeFactorization f
    let b := Set.rangeFactorization t
    let u := Set.rangeSplitting f
    let v := Set.rangeSplitting t
    let g := fun (x : Set.range f) (y : Set.range t) => f (u x) (v y)
    have hX : Fintype.card (Set.range f) ≤ 2^r :=
      (row_count f).trans (Nat.pow_le_pow_right (by norm_num) hr)
    have hf : (commMatrix t).rank = (commMatrix f).rank := (commMatrix f).rank_transpose
    have hY : Fintype.card (Set.range t) ≤ 2^r :=
      (row_count t).trans (Nat.pow_le_pow_right (by norm_num) (hf.le.trans hr))
    have hgr : (commMatrix g).rank ≤ r := ((commMatrix f).rank_submatrix_le u v).trans hr
    have hg : solves g (cost r) := by
      by_cases hl : r ≤ 1
      · have h₂ : Fintype.card (Set.range f) ≤ 2 :=
          hX.trans (by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hl)
        obtain ⟨P,hP,eP⟩ := small g h₂
        exact ⟨P,hP.trans (by unfold cost; linarith [Real.sqrt_nonneg (r:ℝ)]),eP⟩
      · obtain ⟨k,hk,hk'⟩ := budget r (by omega)
        have ha : area (univ : Finset (Set.range f)) (univ : Finset (Set.range t)) <
            exp (↑(2^k : ℕ) * rate r) := by
          simp only [area, card_univ]
          exact lt_of_le_of_lt (mul_le_mul (by exact_mod_cast hX) (by exact_mod_cast hY)
            (by positivity) (by positivity)) hk
        have hc := peel (r := r) (D := cost ((r+1)/2)) (by unfold cost; positivity)
          (fun q hq => ih ((r+1)/2) (by omega) q hq) (2^k) g hgr ha
        obtain ⟨P,hP,eP⟩ := send_cells g hc
        exact ⟨P,hP.trans hk',eP⟩
    obtain ⟨P,hP,eP⟩ := hg
    refine ⟨pull a b P, by rwa [(pulled a b P).1], fun x y => ?_⟩
    have hx : f (u (a x)) = f x := Set.apply_rangeSplitting f (a x)
    have hy : t (v (b y)) = t y := Set.apply_rangeSplitting t (b y)
    rw [(pulled a b P).2, eP]
    unfold g
    rw [hx]
    exact congrFun hy x

private lemma toLog (r : ℕ) : cost r ≤ 300002 * √(r:ℝ) * logb 2 (r:ℝ) + 300002 := by
  unfold cost
  by_cases h : 2 ≤ r
  · have hr : 2 ≤ (r:ℝ) := by exact_mod_cast h
    have hl : 1 ≤ logb 2 (r:ℝ) := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
      exact Real.log_le_log (by norm_num) hr
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 300002 * √(r:ℝ) by positivity),
      Real.sqrt_nonneg (r:ℝ)]
  · interval_cases r <;> norm_num [Real.logb]

theorem lovett_root_rank_bound :
    ∃ C > (0 : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (detCommComplexity f : ℝ) ≤
        C * Real.sqrt (commMatrix f).rank * Real.logb 2 (commMatrix f).rank + C := by
  refine ⟨300002, by norm_num, ?_⟩
  intro X Y _ _ f
  obtain ⟨P,hP,eP⟩ := root _ f le_rfl
  have hd : detCommComplexity f ≤ P.depth := Nat.sInf_le ⟨P, funext fun x => funext (eP x), le_rfl⟩
  exact (Nat.cast_le.mpr hd).trans (hP.trans (toLog _))

end
end LogRankConjecture
