module
public import Mathlib

@[expose] public section

open Filter Real
namespace Erdos961
private lemma product_le_one {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (h : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb).trans (by rw [one_mul]; exact h)

noncomputable def Erdos961Prop (k n : ℕ) : Prop :=
  ∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ i ∈ Nat.smoothNumbers (k + 1)

noncomputable def f (k : ℕ) : ℕ :=
  if 0 < k then sInf {n | Erdos961Prop k n} else 0

noncomputable section
open Finset
open Complex (I re im ofReal)
open scoped Topology

-- Continue the regular part of the zeta function by a locally uniformly convergent series.
private def delta (n : ℕ) (s : ℂ) :=
  (s - 1) * (n + 1 : ℂ) ^ (-s) + ((n + 1 + 1 : ℂ) ^ (1 - s) - (n + 1 : ℂ) ^ (1 - s))

private theorem delta_bound {B e : ℝ} (he : 0 < e) (he' : e < 1) {s : ℂ}
    (hs : 1 - e / 2 < s.re) (hb : ‖s‖ ≤ B) (n : ℕ) :
    ‖delta n s‖ ≤ ‖s - 1‖ * (2 * B ^ e) * ((n : ℝ) + 1) ^ (-1 - e / 2) := by
  let a : ℝ := n + 1; have ha : 1 ≤ a := by unfold a; simp
  have hs' : 0 < s.re := by linarith
  have hz : s ≠ 0 := fun h ↦ by simp [h] at hs'
  have hB := (norm_pos_iff.mpr hz).trans_le hb
  have h (x : ℝ) (hx : x ∈ Set.Ico a (a + 1)) :
      ‖(x : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ 2 * B ^ e * a ^ (-1 - e / 2) := by
    have hx' : 0 < x := by linarith [hx.1]
    have H : B ^ e * a ^ (-s.re - e) ≤ B ^ e * a ^ (-1 - e / 2) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha (by linarith)) (by positivity)
    rw [mul_assoc]; apply le_trans _ (mul_le_mul_of_nonneg_left H two_pos.le)
    rcases le_total a B with h | h
    · refine (norm_sub_le ..).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.norm_cpow_eq_rpow_re_of_pos
        (show 0 < a by positivity), Complex.neg_re]
      have h₁ := rpow_le_rpow_of_nonpos (by positivity : 0 < a) hx.1 (neg_nonpos.mpr hs'.le)
      have h₂ := mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) h he.le)
        (by positivity : 0 ≤ a ^ (-s.re - e))
      rw [← rpow_add (by positivity), add_sub_cancel] at h₂; linarith
    · have h₁ := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := a+1)
        (fun y hy ↦ (hasDerivAt_ofReal_cpow_const
          (show y ≠ 0 by linarith [hy.1]) (neg_ne_zero.mpr hz)).hasDerivWithinAt)
        (C := B * a ^ (-s.re - 1)) (fun y hy ↦ by
          rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1]),
            Complex.sub_re, Complex.neg_re, Complex.one_re]
          exact mul_le_mul hb (rpow_le_rpow_of_nonpos (by positivity) hy.1 (by linarith))
            (rpow_nonneg (by linarith [hy.1]) _) hB.le) x (Set.Ico_subset_Icc_self hx)
      have h₂ := mul_le_mul_of_nonneg_left (rpow_le_rpow hB.le h (show 0 ≤ 1 - e by linarith))
        (by positivity : 0 ≤ B ^ e)
      rw [← rpow_add hB, add_sub_cancel, rpow_one] at h₂
      refine h₁.trans ((mul_le_of_le_one_right (by positivity) (by linarith [hx.2])).trans ?_)
      grw [h₂, mul_assoc, ← rpow_add (by positivity), show 1 - e + (-s.re - 1) = -s.re - e by ring]
      linarith [show 0 ≤ B ^ e * a ^ (-s.re - e) by positivity]
  by_cases h₁ : s = 1
  · simp [delta, h₁]
  let f (x : ℝ) := (x : ℂ) ^ (1 - s) + x * ((s - 1) * (a : ℂ) ^ (-s))
  have hder (x : ℝ) (hx : x ∈ Set.Icc a (a+1)) :
      HasDerivWithinAt f ((1 - s) * ((x : ℂ) ^ (-s) - (a : ℂ) ^ (-s))) (Set.Icc a (a+1)) x := by
    convert! ((hasDerivAt_ofReal_cpow_const (show x ≠ 0 by linarith [hx.1]) (sub_ne_zero.mpr (Ne.symm h₁))).add
        ((hasDerivAt_id' x).ofReal_comp.mul_const ((s - 1) * (a : ℂ) ^ (-s)))).hasDerivWithinAt using 1
    simp; ring
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hder (fun x hx ↦ by
    rw [norm_mul, norm_sub_rev (1 : ℂ)]; exact mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _)) (a+1) (by simp)
  rw [add_sub_cancel_left, mul_one, ← mul_assoc] at hm
  convert! hm using 2; unfold delta f a; push_cast; ring

private theorem delta_sum {s : ℂ} (hs : 1 < s.re) (h : Summable (fun n ↦ delta n s)) :
    1 + (∑' n, delta n s) = riemannZeta₁ s := by
  have hz : s ≠ 1 := by intro h; simp [h] at hs
  have ht : Tendsto (fun n : ℕ ↦ (n + 1 : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h₀ := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
      (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h₀.congr fun n ↦ ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [Function.comp, neg_sub]
  have hu := ((summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)).hasSum
  push_cast at hu; rw [← zeta_eq_tsum_one_div_nat_add_one_cpow hs] at hu
  have hv := (hu.tendsto_sum_nat.const_mul (s - 1)).add (ht.sub_const 1)
  have hw : ∑' n, delta n s = (s - 1) * riemannZeta s + (0 - 1) := by
    refine tendsto_nhds_unique h.hasSum.tendsto_sum_nat (hv.congr fun n ↦ ?_)
    simp only [delta, sum_add_distrib, ← mul_sum, Complex.cpow_neg, one_div]
    simpa [eq_comm] using (sum_range_sub (fun i : ℕ ↦ (i + 1 : ℂ) ^ (1 - s)) n)
  rw [hw, riemannZeta_eq_inv_sub_mul hz]; have := sub_ne_zero.mpr hz; field_simp; ring

private theorem zeta_growth {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 2 < B → ∀ s : ℂ, ‖s‖ < B → 1 - e/2 < s.re → ‖riemannZeta₀ s‖ ≤ C * B ^ e := by
  let u := fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-1 - e/2)
  have hu : Summable u := by
    simpa [u] using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -1 - e/2 < -1))
  have hpos : 0 ≤ ∑' i, u i := tsum_nonneg fun _ ↦ by unfold u; positivity
  refine ⟨1 + ‖riemannZeta₀ 1‖ + 2 * ∑' i, u i, by positivity, fun B hB s hbs hse ↦ ?_⟩
  let U := Metric.ball (0 : ℂ) B ∩ {z : ℂ | 1 - e/2 < z.re}
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hpre : IsPreconnected U :=
    ((convex_ball (0 : ℂ) B).inter (convex_halfSpace_gt Complex.reLm.isLinear _)).isPreconnected
  have hd (i : ℕ) : DifferentiableOn ℂ (delta i) U := by
    unfold delta; have h₁ : (i + 1 : ℂ) ≠ 0 := by norm_cast
    have h₂ : (i + 1 + 1 : ℂ) ≠ 0 := by norm_cast
    fun_prop (disch := first | left; assumption | assumption)
  have hbound (i : ℕ) (z : ℂ) (hz : z ∈ U) : ‖delta i z‖ ≤ ((B+1) * (2 * B ^ e)) * u i := by
    have hn : ‖z‖ < B := by simpa using hz.1
    refine (delta_bound he he' hz.2 hn.le i).trans ?_
    have h₁ : ‖z - 1‖ ≤ B+1 := (norm_sub_le ..).trans (by simpa using hn.le); unfold u; gcongr
  have hsum (z : ℂ) (hz : z ∈ U) := (hu.mul_left ((B+1) * (2 * B ^ e))).of_norm_bounded (fun i ↦ hbound i z hz)
  have hA := (Complex.differentiableOn_tsum_of_summable_norm
    (hu.mul_left ((B+1) * (2 * B ^ e))) hd hU hbound).const_add 1
  have h₂ : (2 : ℂ) ∈ U := by simp [U, hB]; linarith
  have hh := (hA.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU) hpre h₂ (by
      filter_upwards [hU.mem_nhds h₂, (isOpen_lt (continuous_const (y := (1 : ℝ)))
        Complex.continuous_re).mem_nhds (show 1 < (2 : ℂ).re by norm_num)]
        with z hz hz' using delta_sum hz' (hsum z hz))
  have h₀ : s ∈ U := ⟨by simpa, hse⟩; have hpow := Real.one_le_rpow (by linarith : 1 ≤ B) he.le
  by_cases hs : s = 1
  · subst s; nlinarith [norm_nonneg (riemannZeta₀ 1)]
  have h := hh h₀; simp only [riemannZeta₁, add_right_inj] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (sub_ne_zero.mpr hs)); rw [← norm_mul, ← h]
  refine (norm_tsum_le_tsum_norm (hsum s h₀).norm).trans <| le_trans
    ((hsum s h₀).norm.tsum_le_tsum (delta_bound he he' hse hbs.le) (hu.mul_left (‖s - 1‖ * (2 * B ^ e)))) ?_
  rw [tsum_mul_left]; unfold u; linarith [show 0 ≤ ‖s - 1‖ * B ^ e * (1 + ‖riemannZeta₀ 1‖) by positivity]

-- The Euler product and Cauchy estimates give a strip free of zeros.
private theorem zeta_product {a : ℝ} (ha : 0 < a) (t : ℝ) :
    1 ≤ ‖riemannZeta (1 + a)‖ ^ 3 * ‖riemannZeta (1 + a + I * t)‖ ^ 4 * ‖riemannZeta (1 + a + 2 * I * t)‖ := by
  have h := DirichletCharacter.norm_LSeries_product_ge_one (1 : DirichletCharacter ℂ 1) ha t
  simp only [one_pow, DirichletCharacter.LSeries_modOne_eq, norm_mul, norm_pow] at h
  simpa only [LSeries_one_eq_riemannZeta (s := 1 + a) (by simp [ha]),
    LSeries_one_eq_riemannZeta (s := 1 + a + I * t) (by simp [ha]),
    LSeries_one_eq_riemannZeta (s := 1 + a + 2 * I * t) (by simp [ha])] using h

private theorem zeta_upper {z : ℂ} {K : ℝ} (hz : z ≠ 1) (h : ‖riemannZeta₀ z‖ ≤ K) :
    ‖riemannZeta z‖ ≤ ‖z - 1‖⁻¹ + K := by
  rw [riemannZeta_eq_inv_sub_add hz]; exact (norm_add_le ..).trans (by rw [norm_inv]; gcongr)

private theorem zeta_lower {K a t : ℝ} (hk : 100 ≤ K) (ha : a = (K ^ 32)⁻¹)
    (h₀ : ‖riemannZeta₀ (1 + a)‖ ≤ K)
    (h₁ : ‖riemannZeta₀ (1 + a + I * t)‖ ≤ K)
    (h₂ : ‖riemannZeta₀ (1 + a + 2 * I * t)‖ ≤ K) :
    1 + |t| ≤ ‖riemannZeta₁ (1 + a + I * t)‖ * K ^ 27 := by
  have hk₀ : 1 ≤ K := by linarith
  have ha₀ : 0 < a := ha.symm ▸ (by positivity : 0 < (K ^ 32)⁻¹)
  have hk₁ (j : ℕ) (hj : 1 ≤ j) : K ≤ K ^ j := le_self_pow₀ hk₀ (by omega)
  let z := 1 + (a : ℂ) + I * t; let w := 1 + (a : ℂ) + 2 * I * t
  have hz : z ≠ 1 := by intro h; have := congrArg re h; simp [z, ha₀.ne'] at this
  have hw : w ≠ 1 := by intro h; have := congrArg re h; simp [w, ha₀.ne'] at this
  have h₃ := zeta_upper (by simp [ha₀.ne']) h₀
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha₀, ha, inv_inv] at h₃
  have h₄ : ‖riemannZeta (1 + a)‖ ≤ 2 * K ^ 32 := by rw [ha]; linarith [hk₁ 32 (by decide)]
  have ht : |t| ≤ ‖z - 1‖ := by simpa [z] using Complex.abs_im_le_norm (z - 1)
  have hzw : ‖z - 1‖ ≤ ‖w - 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, z, w]; nlinarith
  change _ ≤ ‖riemannZeta₁ z‖ * _; by_contra! h
  have h₅ : 1 ≤ ‖riemannZeta₁ z‖ + ‖z - 1‖ * K := by
    have hh := norm_sub_le (riemannZeta₁ z) ((z - 1) * riemannZeta₀ z)
    rw [show riemannZeta₁ z - (z - 1) * riemannZeta₀ z = 1 by simp [riemannZeta₁], norm_one, norm_mul] at hh
    exact hh.trans (by gcongr)
  have h₆ : 1 ≤ ‖z - 1‖ * (3 * K) := by
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ K ^ 27 by linarith [hk₁ 27 (by decide)])
      (norm_nonneg (riemannZeta₁ z)), mul_le_mul_of_nonneg_left hk₀ (norm_nonneg (z - 1))]
  have h₇ : ‖riemannZeta w‖ ≤ 4 * K := by
    have : ‖w - 1‖⁻¹ ≤ 3 * K := by
      rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hw))]
      exact h₆.trans (by rw [mul_comm (3 * K)]; gcongr)
    linarith [zeta_upper hw h₂]
  have h₈ : ‖riemannZeta z‖ ≤ (K ^ 25)⁻¹ := by
    have hh : 1 + |t| ≤ ‖z - 1‖ * K ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show 3 * K + 1 ≤ K ^ 2 by nlinarith) (norm_nonneg (z - 1))]
    have he : ‖riemannZeta₁ z‖ = ‖z - 1‖ * ‖riemannZeta z‖ := by
      rw [riemannZeta_eq_inv_sub_mul hz, norm_mul, norm_inv, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)), one_mul]
    rw [he, mul_assoc, show 27 = 25 + 2 by decide, pow_add, ← mul_assoc _ (K ^ 25)] at h
    rw [← one_div, le_div_iff₀ (by positivity)]
    have ht' := le_of_mul_le_mul_left (h.le.trans hh) (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact ht') (by positivity : 0 < K ^ 2)
  have hc : 1 ≤ (2 * K ^ 32) ^ 3 * ((K ^ 25)⁻¹) ^ 4 * (4 * K) := by
    refine (zeta_product ha₀ t).trans ?_; gcongr
  have hb : (2 * K ^ 32) ^ 3 * ((K ^ 25)⁻¹) ^ 4 * (4 * K) = 32 / K ^ 3 := by
    field_simp; ring
  rw [hb, le_div_iff₀ (by positivity)] at hc; linarith [hk₁ 3 (by decide)]

private def G (z : ℂ) := -deriv riemannZeta₁ z / riemannZeta₁ z - riemannZeta₀ z
private def Region (K R : ℝ) : Prop := ∀ z : ℂ, |z.re - 1| ≤ 2 / K → |z.im| ≤ 5 * R → ‖riemannZeta₀ z‖ ≤ K
private theorem strip {K R : ℝ} (hk : 100 ≤ K) (hr : 1 ≤ R) (H : Region K R)
    (z : ℂ) (hx : |z.re - 1| ≤ (K ^ 32)⁻¹) (ht : |z.im| ≤ 2 * R) :
    DifferentiableAt ℂ G z ∧ ‖G z‖ ≤ K ^ 32 := by
  let a := (K ^ 32)⁻¹; let t := z.im
  let c : ℂ := 1 + I * t; let w : ℂ := 1 + a + I * t
  let W := 1 + |t|; have hW : 0 < W := by unfold W; positivity
  have hk₀ : 1 ≤ K := by linarith
  have ha₀ : 0 < a := by unfold a; positivity
  have ha : a ≤ K⁻¹ := inv_anti₀ (by positivity) (le_self_pow₀ hk₀ (by decide : 32 ≠ 0))
  have hinv : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk₀; have ha' : a ≤ 2 / K := by rw [div_eq_mul_inv]; linarith
  have hlow : W ≤ ‖riemannZeta₁ w‖ * K ^ 27 := by
    apply zeta_lower hk (rfl : a = (K ^ 32)⁻¹)
    all_goals apply H <;> simp [abs_of_pos ha₀, abs_mul, t] <;> linarith
  have hz : z ∈ Metric.closedBall c a := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; simpa [c, t, a] using hx
  have hw : w ∈ Metric.closedBall c a := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [w, c, show 1 + (a : ℂ) + I * t - (1 + I * t) = a by ring, abs_of_pos ha₀]
  have hd (u : ℂ) (hu : u ∈ Metric.closedBall c a) : ‖deriv riemannZeta₁ u‖ ≤ W * K ^ 3 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := u) (C := W * K ^ 2)
      (by positivity : 0 < K⁻¹) differentiable_riemannZeta₁.diffContOnCl
    rw [show W * K ^ 3 = W * K ^ 2 / K⁻¹ by rw [div_inv_eq_mul, mul_assoc, ← pow_succ]]
    apply hh; intro v hv; rw [Metric.mem_sphere, dist_eq_norm] at hv
    have hv' := (norm_sub_le_norm_sub_add_norm_sub v u c).trans (add_le_add hv.le hu)
    have hv₁ := (Complex.abs_re_le_norm _).trans hv'; have hv₂ := (Complex.abs_im_le_norm _).trans hv'
    simp [c] at hv₁ hv₂
    have hvt : |v.im| ≤ 2 + |t| := by linarith [abs_sub_abs_le_abs_sub v.im t]
    have hvo : ‖v - 1‖ ≤ 4 * W := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      unfold W; linarith [abs_nonneg t]
    have hH := H v (by rw [div_eq_mul_inv]; linarith) (by unfold t at *; linarith)
    rw [riemannZeta₁]; refine (norm_add_le ..).trans ?_; rw [norm_one, norm_mul]
    have hK : 1 + 4 * K ≤ K ^ 2 := by nlinarith
    have hW' : 1 ≤ W := by unfold W; simp
    linarith [mul_le_mul hvo hH (norm_nonneg _) (by positivity), mul_le_mul_of_nonneg_left hK hW.le]
  have hd' := (convex_closedBall c a).norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ differentiable_riemannZeta₁ u) hd hz hw
  have hdw : ‖w - z‖ ≤ 2 * a := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right w z c).trans (by linarith [Metric.mem_closedBall.mp hz, Metric.mem_closedBall.mp hw])
  have hh : ‖riemannZeta₁ w‖ - ‖riemannZeta₁ z‖ ≤ W * K ^ 3 * (2 * a) :=
    (norm_sub_norm_le ..).trans (hd'.trans (by gcongr))
  have hl : W ≤ ‖riemannZeta₁ z‖ * K ^ 28 := by
    have hb : W * K ^ 3 * (2 * a) * K ^ 27 ≤ W / 2 := by
      unfold a; field_simp; nlinarith
    have hi : W / 2 ≤ ‖riemannZeta₁ z‖ * K ^ 27 := by
      linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ K ^ 27 by positivity)]
    rw [show 28 = 27 + 1 by decide, pow_succ, ← mul_assoc]; nlinarith
  have hn : riemannZeta₁ z ≠ 0 := fun h ↦ by simp [h, hW.not_ge] at hl
  refine ⟨by unfold G; fun_prop (disch := assumption), (norm_sub_le ..).trans ?_⟩; rw [norm_div, norm_neg]
  have hb : ‖deriv riemannZeta₁ z‖ / ‖riemannZeta₁ z‖ ≤ K ^ 31 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hn)]
    exact (hd z hz).trans ((mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ K ^ 3)).trans_eq (by ring))
  have hm := H z (hx.trans ha') (by linarith)
  rw [show 32 = 31 + 1 by decide, pow_succ]; nlinarith [le_self_pow₀ hk₀ (by decide : 31 ≠ 0)]

private structure Params (L R K : ℝ) : Prop where
  hk : 100 ≤ K
  hl : 10000000 * (K + 1) * K ^ 32 ≤ L
  hr : L ≤ R
  he : 10000000 * (2 * R) * K ^ 32 ≤ exp K
  region : Region K R

-- Move the contour to the left, gaining exponential decay at the cost of two short sides.
private theorem rect {a b c d : ℝ} {F : ℂ → ℂ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ z : ℂ, z.re ∈ Set.Icc a b → z.im ∈ Set.Icc c d → DifferentiableAt ℂ F z) :
    ‖∫ y in c..d, F (b + y * I)‖ ≤ ‖∫ y in c..d, F (a + y * I)‖ +
    (‖∫ x in a..b, F (x + c * I)‖ + ‖∫ x in a..b, F (x + d * I)‖) := by
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (a + c * I) (b + d * I) (by
      intro z hz; simp [Complex.mem_reProdIm, Set.uIcc_of_le hab, Set.uIcc_of_le hcd] at hz
      exact (h z hz.1 hz.2).differentiableWithinAt)
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add, sub_eq_zero] at hr
  have hh := eq_sub_of_add_eq' hr; have hle := le_trans (le_of_eq (congrArg norm hh)) (norm_sub_le ..)
  simp only [norm_smul, Complex.norm_I, one_mul] at hle; exact hle.trans (add_le_add_right (norm_sub_le ..) _)
private def wave (L t : ℝ) := Complex.exp (I * t * L) * G (1 + (L : ℂ)⁻¹ + t * I)

private theorem wave_small {L R K : ℝ} (p : Params L R K) (t : ℝ) (ht : |t| ≤ R) :
    ‖∫ y in -R..R, wave L (y + t)‖ ≤ 1 / 1000000 := by
  obtain ⟨hk, hl, hr, he, H⟩ := p; have hK : 1 ≤ K ^ 32 := one_le_pow₀ (by linarith)
  have hL : 10000000 ≤ L := by nlinarith [mul_le_mul_of_nonneg_left hK (show 0 ≤ K + 1 by positivity)]
  let a := -K / L; let b := L⁻¹
  have hab : a ≤ b := (div_nonpos_of_nonpos_of_nonneg (by linarith : -K ≤ 0) (by positivity)).trans
    (by unfold b; positivity)
  have hcd : -R + t ≤ R + t := by linarith
  let F (z : ℂ) := Complex.exp ((z - b) * L) * G (1 + z)
  have hf (z : ℂ) (hx : z.re ∈ Set.Icc a b) (hy : z.im ∈ Set.Icc (-R+t) (R+t)) :=
    strip hk (by linarith : 1 ≤ R) H (1 + z) (by
      simp only [Complex.add_re, Complex.one_re, add_sub_cancel_left]; apply le_trans (b := (K + 1) / L)
      · unfold a b at hx; rw [abs_le]; constructor
        · exact le_trans (by rw [← neg_div]; gcongr; linarith) hx.1
        · exact hx.2.trans (by rw [← one_div]; gcongr; linarith)
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show 0 ≤ (K + 1) * K ^ 32 by positivity]) (by
      simp only [Complex.add_im, Complex.one_im, zero_add]
      rw [abs_le] at ht ⊢; constructor <;> linarith [hy.1, hy.2])
  have hside (y : ℝ) (hy : y ∈ Set.Icc (-R+t) (R+t)) : ‖∫ x in a..b, F (x + y * I)‖ ≤ 1 / 10000000 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K ^ 32) ?_).trans ?_
    · intro x hx; rw [Set.uIoc_of_le hab] at hx
      have h := (hf (x + y * I) (by simpa using Set.Ioc_subset_Icc_self hx) (by simpa using hy)).2
      unfold F; rw [norm_mul, Complex.norm_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by
        simp; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (by positivity)))).trans h
    rw [abs_of_nonneg (sub_nonneg.mpr hab), show b - a = (K + 1) / L by
      unfold a b; field_simp; ring, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hvert : ‖∫ y in -R+t..R+t, F (a + y * I)‖ ≤ 1 / 10000000 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K ^ 32 / exp K) ?_).trans ?_
    · intro y hy; rw [Set.uIoc_of_le hcd] at hy
      have h := (hf (a + y * I) (by simp [hab]) (by simpa using Set.Ioc_subset_Icc_self hy)).2
      unfold F; rw [norm_mul, Complex.norm_exp, div_eq_mul_inv, mul_comm (K ^ 32), ← exp_neg]
      apply mul_le_mul _ h (by positivity) (by positivity); rw [exp_le_exp]; simp
      unfold a b; field_simp; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hcd), div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hmain := rect (F := F) hab hcd (fun z hx hy ↦
    DifferentiableAt.mul (by fun_prop) ((hf z hx hy).1.comp z (by fun_prop)))
  rw [intervalIntegral.integral_comp_add_right]
  have hEq (y : ℝ) : wave L y = F (b + y * I) := by
    unfold wave F b; push_cast; congr 2 <;> ring
  simp_rw [hEq]; linarith [hside _ (Set.left_mem_Icc.mpr hcd), hside _ (Set.right_mem_Icc.mpr hcd)]

-- Two integrations against a sharp cutoff give a nonnegative squared sinc kernel.
private def ph (u t : ℝ) := Complex.exp (↑(t * u) * I)
private theorem ph_int (R u : ℝ) : (∫ t in -R..R, ph u t) = 2 * R * (sinc (R * u) : ℂ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [ph, intervalIntegral.integral_const, Complex.real_smul]; ring
  rw [show ph u = (fun t ↦ (fun y : ℝ ↦ Complex.exp (y * I)) (t * u)) from rfl,
    intervalIntegral.integral_comp_mul_right _ hu, neg_mul, integral_exp_mul_I_eq_sinc,
    Complex.real_smul]
  push_cast; have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu; field_simp

private theorem ph_sum {R : ℝ} {a : ℕ → ℂ} {u : ℕ → ℝ} {F : ℝ → ℂ}
    (h : ∀ t : ℝ, HasSum (fun n ↦ a n * ph (u n) t) (F t)) :
    HasSum (fun n ↦ a n * (2 * R * (sinc (R * u n) : ℂ))) (∫ t in -R..R, F t) := by
  have hm : Summable (fun n ↦ ‖a n‖) := by simpa [ph] using (h 0).summable.norm
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := -R) (b := R) (f := F) (μ := MeasureTheory.volume)
    (F := fun n t ↦ a n * ph (u n) t) (fun n _ ↦ ‖a n‖)
    (fun i ↦ (show Continuous (fun t ↦ a i * ph (u i) t) by unfold ph; fun_prop).aestronglyMeasurable)
    (fun i ↦ Eventually.of_forall fun t _ ↦ by simp only [ph, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl])
    (Eventually.of_forall fun _ _ ↦ hm) intervalIntegrable_const
    (Eventually.of_forall fun t _ ↦ h t)
  simpa only [intervalIntegral.integral_const_mul, ph_int] using hi

private theorem double_sum {R : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ} {F : ℝ → ℂ} (hr : 0 < R)
    (h : ∀ t : ℝ, HasSum (fun n ↦ (a n : ℂ) * ph (u n) t) (F t))
    (hh : ∀ t, |t| ≤ R → ‖∫ y in -R..R, F (y + t)‖ ≤ 1 / 1000000) :
    |∑' n, a n * sinc (R * u n) ^ 2| ≤ 1 / 1000000 / R := by
  have h₁ (t : ℝ) :
      HasSum (fun n ↦ (a n : ℂ) * (2 * R * (sinc (R * u n) : ℂ)) * ph (u n) t) (∫ y in -R..R, F (y + t)) := by
    have h' (y : ℝ) : HasSum (fun n ↦ (a n : ℂ) * ph (u n) t * ph (u n) y) (F (y + t)) := by
      apply (h (y + t)).congr_fun; intro n; simp only [ph, add_mul, Complex.ofReal_add, Complex.exp_add]; ring
    simpa only [mul_right_comm _ (ph _ t)] using ph_sum (R := R) (a := fun n ↦
      (a n : ℂ) * ph (u n) t) (u := u) (F := fun y ↦ F (y + t)) h'
  have h₂ := ph_sum (R := R) (u := u) (F := fun t ↦ ∫ y in -R..R, F (y + t))
    (a := fun n ↦ (a n : ℂ) * (2 * R * (sinc (R * u n) : ℂ))) h₁
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -R) (b := R) (f := fun t ↦ ∫ y in -R..R, F (y+t)) fun t ht ↦
      hh t (by rw [Set.uIoc_of_le (by linarith)] at ht; exact abs_le.mpr ⟨ht.1.le, ht.2⟩)
  have he : (↑(∑' n, a n * sinc (R * u n) ^ 2) : ℂ) * (2 * R) ^ 2 = ∫ t in -R..R, ∫ y in -R..R, F (y + t) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_right, ← h₂.tsum_eq]; exact tsum_congr fun i ↦ by push_cast; ring
  rw [← he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos (by linarith : 0 < R - -R),
    Complex.norm_ofNat] at hb
  rw [le_div_iff₀ hr]; apply le_of_mul_le_mul_right _ hr; linarith

open ArithmeticFunction hiding log
private def base (L : ℝ) (n : ℕ) := ((n : ℝ) ^ (1 + L⁻¹ : ℝ))⁻¹
private def von (L : ℝ) (n : ℕ) := Λ n * base L n

private theorem wave_sum {L : ℝ} (hl : 0 < L) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (↑(von L n - base L n) : ℂ) * ph (L - log n) t) (wave L t) := by
  let z : ℂ := 1 + (L : ℂ)⁻¹ + t * I; have hz : 1 < z.re := by simp [z, hl]
  have hn : z ≠ 1 := fun h ↦ by simp [h] at hz
  have hne := riemannZeta_ne_zero_of_one_le_re hz.le
  have ho : riemannZeta₁ z ≠ 0 := by rw [riemannZeta_eq_inv_sub_mul hn] at hne; exact right_ne_zero_of_mul hne
  have hi := (LSeriesSummable_vonMangoldt hz).LSeriesHasSum.sub (LSeriesSummable_one_iff.mpr hz).LSeriesHasSum
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz, LSeries_one_eq_riemannZeta hz] at hi
  have hg : -deriv riemannZeta z / riemannZeta z - riemannZeta z = G z := by
    conv_lhs => rhs; rw [riemannZeta_eq_inv_sub_add hn]
    rw [G, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hn, riemannZeta_eq_inv_sub_mul hn]
    have := sub_ne_zero.mpr hn; field_simp; ring
  rw [hg] at hi; apply (hi.mul_left (Complex.exp (I * t * L))).congr_fun
  intro n; rcases eq_or_ne n 0 with rfl | hn₀
  · simp [von, base, Real.zero_rpow (by positivity : (1 + L⁻¹ : ℝ) ≠ 0)]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀
  simp only [LSeries.term_of_ne_zero hn₀, Pi.sub_apply, Pi.one_apply, von, base, ph, z]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n),
    Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, Complex.cpow_def_of_ne_zero hn',
    Complex.natCast_log, div_eq_mul_inv, ← Complex.exp_neg]
  ring_nf; simp only [mul_assoc, ← Complex.exp_add]; ring_nf

private theorem totals {L R K : ℝ} (p : Params L R K) (hl : 100 ≤ L) :
    Summable (base L) ∧ Summable (von L) ∧ ∑' n, von L n ≤ 4 * L := by
  have hk := p.hk; have hr := p.hr; have hK : K ≤ K ^ 32 := le_self_pow₀ (by linarith) (by decide)
  have hK' : K ^ 32 ≤ L := by
    refine le_trans ?_ p.hl; exact le_mul_of_one_le_left (by positivity) (by linarith)
  let z := 1 + (L : ℂ)⁻¹; have hz : 1 < z.re := by simp [z, show 0 < L by linarith]
  have hb : HasSum (base L) (riemannZeta z).re := by
    have hm := (Complex.summable_one_div_nat_cpow.mpr hz).hasSum; rw [← zeta_eq_tsum_one_div_nat_cpow hz] at hm
    apply (Complex.hasSum_re hm).congr_fun; intro n
    have he : (↑(base L n) : ℂ) = 1 / (n : ℂ) ^ z := by
      simp only [base, Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, z, one_div]
    rw [← he, Complex.ofReal_re]
  have hw : HasSum (fun n ↦ von L n - base L n) (G z).re := by
    simpa [wave, ph, z] using Complex.hasSum_re (wave_sum (show 0 < L by linarith) 0)
  have hv : HasSum (von L) ((G z).re + (riemannZeta z).re) := by simpa using hw.add hb
  refine ⟨hb.summable, hv.summable, ?_⟩
  have hx : |z.re - 1| ≤ (K ^ 32)⁻¹ := by
    simpa [z, abs_of_pos (show 0 < L by linarith)] using inv_anti₀ (by positivity) hK'
  have ha := (strip hk (by linarith : 1 ≤ R) p.region z hx (by simp [z]; linarith)).2
  have ha' := zeta_upper (z := z) (fun h ↦ by simp [h] at hz)
    (p.region z (hx.trans (by rw [← one_div]; gcongr; linarith)) (by simp [z]; linarith))
  rw [show z - 1 = (L : ℂ)⁻¹ by unfold z; ring, norm_inv, inv_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < L)] at ha'
  rw [hv.tsum_eq]; linarith [Complex.re_le_norm (G z), Complex.re_le_norm (riemannZeta z)]

private def kernel (L R : ℝ) (n : ℕ) := sinc (R * (L - log n)) ^ 2
private theorem ker_le (L R : ℝ) (n : ℕ) : kernel L R n ≤ 1 := by
  simpa [kernel, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one (R * (L - log n))) 2

private theorem ker_summable {L R : ℝ} {a : ℕ → ℝ} (ha : Summable a) (h : ∀ n, 0 ≤ a n) :
    Summable (fun n ↦ a n * kernel L R n) :=
  .of_nonneg_of_le (fun n ↦ mul_nonneg (h n) (sq_nonneg _))
    (fun n ↦ mul_le_of_le_one_right (h n) (ker_le L R n)) ha

private theorem ker_lo {u : ℝ} (hu : 0 < u) (hv : u ≤ 1) : 1 / 4 ≤ sinc (-u) ^ 2 := by
  rw [sinc_neg, sinc_of_ne_zero hu.ne', show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num]
  apply pow_le_pow_left₀ (by norm_num); rw [le_div_iff₀ hu]
  exact (mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 2 / π by
    rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]) hu.le).trans
    (mul_le_sin hu.le (by linarith [pi_gt_three]))

private theorem base_lower {L R : ℝ} (hl : 100 ≤ L) (hr : L ≤ R) (he : 2 * R ≤ exp L)
    (hb : Summable (fun n ↦ base L n * kernel L R n)) :
    1 / 1000 / R ≤ ∑' n, base L n * kernel L R n := by
  have hR : 1 ≤ R := by linarith
  let S := Ioc ⌊exp L⌋₊ (⌊exp L⌋₊ + ⌊exp L / R⌋₊)
  have hm : exp L / R / 2 ≤ (S.card : ℝ) := by
    have h : 2 ≤ exp L / R := (le_div_iff₀ (by positivity)).mpr he
    simp only [S, Nat.card_Ioc, Nat.add_sub_cancel_left]; linarith [Nat.lt_floor_add_one (exp L / R)]
  calc
    _ ≤ (exp L / R / 2) * ((27 * exp L)⁻¹ * (1 / 4)) := by field_simp; norm_num
    _ ≤ ∑ _n ∈ S, (27 * exp L)⁻¹ * (1 / 4) := by rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ ∑ n ∈ S, base L n * kernel L R n := by
      refine sum_le_sum fun n hn ↦ ?_; obtain ⟨ha, hb'⟩ := mem_Ioc.mp hn
      have hu := (Nat.floor_lt (exp_pos L).le).mp ha; have hn₀ : 0 < (n : ℝ) := (exp_pos _).trans hu
      have hv : (n : ℝ) ≤ exp L + exp L / R := by
        refine (Nat.cast_le.mpr hb').trans ?_; rw [Nat.cast_add]
        exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      have h₁ : L < log n := (lt_log_iff_exp_lt hn₀).mpr hu
      have h₂ : log n - L ≤ R⁻¹ := by
        have h := log_le_sub_one_of_pos (show 0 < (n : ℝ) / exp L by positivity)
        rw [log_div hn₀.ne' (exp_pos L).ne', log_exp] at h
        exact h.trans (by rw [sub_le_iff_le_add, div_le_iff₀ (exp_pos _)]; exact hv.trans_eq (by ring))
      apply mul_le_mul _ _ (by norm_num) (by unfold base; positivity)
      · apply inv_anti₀ (by positivity); rw [rpow_def_of_pos hn₀]
        have h₃ : log n ≤ L + 1 := by linarith [inv_le_one_of_one_le₀ hR]
        have ht : log n * (1 + L⁻¹) ≤ L + 3 := by
          refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 1 + L⁻¹)).trans ?_; field_simp; linarith
        apply (exp_le_exp.mpr ht).trans
        rw [add_comm L, exp_add, show (3 : ℝ) = ↑(3 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
        gcongr; exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 3).trans_eq (by norm_num)
      · rw [kernel, ← neg_sub (log n), mul_neg]
        exact ker_lo (mul_pos (by positivity) (sub_pos.mpr h₁))
          ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity)))
    _ ≤ _ := hb.sum_le_tsum _ fun i _ ↦ by unfold base kernel; positivity

private theorem ker_far {L R Q : ℝ} (hr : 0 < R) (hq : 0 < Q) {n : ℕ}
    (h : Q⁻¹ < |log n - L|) : kernel L R n ≤ (Q / R) ^ 2 := by
  rw [abs_sub_comm] at h; have h₁ := (inv_pos.mpr hq).trans h
  rw [kernel, ← sq_abs (sinc _), sinc_of_ne_zero (mul_ne_zero hr.ne' (abs_pos.mp h₁)),
    abs_div, abs_mul, abs_of_pos hr]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) hr, mul_comm Q, mul_assoc R, mul_comm _ R]
  exact mul_le_mul_of_nonneg_left ((abs_sin_le_one _).trans ((inv_le_iff_one_le_mul₀ hq).mp h.le)) hr.le

private theorem von_pos (L : ℝ) (n : ℕ) : 0 ≤ von L n :=
  mul_nonneg vonMangoldt_nonneg (by unfold base; positivity)
-- Separate the far tail of the kernel from the nearby higher prime powers.
private theorem von_upper {L R Q : ℝ} (hl : 100 ≤ L) (hr : L ≤ R) (hq : 1 ≤ Q)
    (he : 1000000 * R * L ≤ exp (L / 4))
    (hv : Summable (von L)) (hh : ∑' n, von L n ≤ 4 * L)
    (no : ∀ p : ℕ, p.Prime → Q⁻¹ < |log p - L|) :
    ∑' n, von L n * kernel L R n ≤ 4 * L * (Q / R) ^ 2 + 1 / 10000 / R := by
  have hR : 0 < R := by linarith
  let S := {n ∈ Ioc 0 ⌊exp (L+1)⌋₊ | ¬n.Prime}; let g (n : ℕ) := if n ∈ S then exp (1-L) * Λ n else 0
  have hsum : HasSum g (exp (1-L) * (Chebyshev.psi (exp (L+1)) - Chebyshev.theta (exp (L+1)))) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, mul_sum]
    convert! hasSum_sum_of_ne_finset_zero (s := S) (f := g) (L := .unconditional ℕ) (by intro b hb; simp [g, hb]) using 1
    exact sum_congr rfl fun n hn ↦ by simp [g, hn]
  refine (hasSum_le ?_ (ker_summable hv (von_pos L)).hasSum
    ((hv.hasSum.mul_right ((Q / R) ^ 2)).add hsum)).trans ?_
  · intro n; by_cases h : Q⁻¹ < |log n - L|
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (ker_far (by positivity) (by positivity) h) (von_pos L n))
        (by unfold g; split; exact mul_nonneg (exp_pos _).le vonMangoldt_nonneg; exact le_rfl)
    have ha := abs_le.mp (le_trans (le_of_not_gt h) (inv_le_one_of_one_le₀ hq))
    have hn : n ≠ 0 := by intro h'; simp [h'] at ha; linarith
    have hn' : 0 < (n : ℝ) := by positivity
    have hnS : n ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, Nat.le_floor
      ((log_le_iff_le_exp hn').mp (by linarith))⟩, fun hp ↦ h (no n hp)⟩
    apply le_add_of_nonneg_of_le (mul_nonneg (von_pos L n) (sq_nonneg _))
    refine (mul_le_of_le_one_right (von_pos L n) (ker_le _ _ _)).trans ?_
    rw [show g n = exp (1-L) * Λ n by simp [g, hnS], von, mul_comm (Λ n)]
    apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg; rw [base, rpow_def_of_pos hn', ← exp_neg, exp_le_exp]
    linarith [le_mul_of_one_le_right (log_natCast_nonneg n) (by simp; positivity : 1 ≤ 1 + L⁻¹)]
  refine add_le_add (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) ?_
  refine (mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le
    (one_le_exp_iff.mpr (show 0 ≤ L + 1 by linarith))) (exp_pos _).le).trans ?_
  rw [log_exp, ← exp_half, show exp (1-L) * (2 * exp ((L+1)/2) * (L+1)) =
    2 * (L+1) * exp (1-L+(L+1)/2) by rw [exp_add]; ring]
  have ha : 1-L+(L+1)/2 ≤ -(L/4) := by linarith
  grw [ha, exp_neg]; rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private theorem one_prime {L R Q K : ℝ} (p : Params L R K) (hl : 100 ≤ L) (hq : 1 ≤ Q)
    (hr : R = L ^ 4 * Q ^ 2) (he : 1000000 * R * L ≤ exp (L / 4)) :
    ∃ n : ℕ, n.Prime ∧ |log n - L| ≤ Q⁻¹ := by
  have hR := p.hr; have hR₀ : 0 < R := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨hb, hv, hh⟩ := totals p hl
  have hb' := ker_summable (L := L) (R := R) hb fun n ↦ by unfold base; positivity
  have hv' := ker_summable (L := L) (R := R) hv (von_pos L)
  have h₁ := base_lower hl hR (by
    apply le_trans _ (he.trans (exp_le_exp.mpr (show L / 4 ≤ L by linarith))); nlinarith) hb'
  by_contra! no; have h₂ := von_upper hl hR hq he hv hh no
  have h₃ := (abs_le.mp (double_sum (a := fun n ↦ von L n - base L n) (u := fun n ↦ L - log n)
    hR₀ (wave_sum hL) (wave_small p))).1
  simp_rw [sub_mul (von _ _)] at h₃; change _ ≤ ∑' n, (von L n * kernel L R n - base L n * kernel L R n) at h₃
  rw [(hv'.hasSum.sub hb'.hasSum).tsum_eq] at h₃
  have h₄ : 4 * L * (Q / R) ^ 2 ≤ 1 / 10000 / R := by
    field_simp; rw [hr]; have h₅ := pow_le_pow_left₀ (by norm_num) hl 3
    nlinarith only [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ L * Q ^ 2 by positivity),
      show 0 ≤ L * Q ^ 2 by positivity]
  have h₅ : 1 / 10000 / R + 1 / 10000 / R + 1 / 1000000 / R < 1 / 1000 / R := by
    rw [← add_div, ← add_div]; exact div_lt_div_of_pos_right (by norm_num) hR₀
  linarith only [h₁, h₂, h₃, h₄, h₅]

private theorem regions (d : ℕ) (hd : 1 ≤ d) : ∀ᶠ K : ℝ in atTop, Region K (K ^ d) := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  let e := 1 / 2 / (d : ℝ); have he : 0 < e := by unfold e; positivity
  have he' : e < 1 := by unfold e; rw [div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨C, hC, H⟩ := zeta_growth he he'
  filter_upwards [eventually_ge_atTop 100, eventually_gt_atTop (4 / e),
    eventually_ge_atTop ((C * 10 ^ e) ^ 2)] with K hk hk' hk''
  have h₀ : 1 ≤ K := by linarith
  have hr : K ≤ K ^ d := le_self_pow₀ h₀ (by omega)
  have hx : 2 / K < e / 2 := by
    rw [div_lt_iff₀ he] at hk'; rw [div_lt_iff₀ (by positivity)]; linarith
  intro z hz ht; obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  have hb : ‖z‖ < 10 * K ^ d := (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by
    rw [abs_of_pos (by linarith : 0 < z.re)]; linarith)
  refine (H _ (by linarith) z hb (by linarith)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), ← rpow_natCast_mul (by positivity),
    show (d : ℝ) * e = 1 / 2 by unfold e; field_simp, ← sqrt_eq_rpow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le hk'') (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (by positivity))

private theorem parameters (b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ K : ℝ in atTop, Params (K ^ 64) ((K ^ 64) ^ b) K ∧
      1000000 * (K ^ 64) ^ b * K ^ 64 ≤ exp (K ^ 64 / 4) := by
  filter_upwards [eventually_ge_atTop 100000000, regions (64*b) (by omega),
    (tendsto_exp_div_pow_atTop (64*b+64)).eventually (eventually_ge_atTop 100000000)] with K hk H he
  have h₀ : 1 ≤ K := by linarith
  have h₁ : 1 ≤ K ^ 64 := one_le_pow₀ h₀; have h₂ : K ^ 2 ≤ K ^ 64 := pow_le_pow_right₀ h₀ (by decide)
  have h₃ : K ^ 32 ≤ K ^ 64 := pow_le_pow_right₀ h₀ (by decide)
  rw [le_div_iff₀ (by positivity), pow_add, pow_mul] at he; rw [pow_mul] at H
  refine ⟨⟨by linarith, ?_, le_self_pow₀ h₁ (by omega), ?_, H⟩, ?_⟩
  · refine le_trans ?_ (pow_le_pow_right₀ h₀ (by decide : 34 ≤ 64))
    rw [show 34 = 2 + 32 by decide, pow_add]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (K ^ 64) ^ b by positivity),
      show 0 ≤ (K ^ 64) ^ b * K ^ 64 by positivity]
  · refine le_trans ?_ (he.trans (exp_le_exp.mpr (show K ≤ K ^ 64 / 4 by nlinarith)))
    linarith [show 0 ≤ (K ^ 64) ^ b * K ^ 64 by positivity]

private theorem prime_gap (A : ℕ) : ∀ᶠ L : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ |log p - L| ≤ (L ^ (A + 1))⁻¹ := by
  have ht := tendsto_rpow_atTop (by positivity : 0 < ((64 : ℕ) : ℝ)⁻¹)
  filter_upwards [eventually_ge_atTop 100, ht.eventually (parameters (4 + (A+1)*2) (by omega))] with L hl h
  rw [rpow_inv_natCast_pow (by positivity) (by decide)] at h
  exact one_prime h.1 hl (one_le_pow₀ (by linarith)) (by rw [pow_add, pow_mul]) h.2

/-- A block of smooth numbers gives a smooth binomial coefficient. -/
private theorem smooth_choose {n r k : ℕ} (hr : r ≤ n)
    (h : ∀ i, n - r < i → i ≤ n → i ∈ Nat.smoothNumbers (k + 1)) :
    n.choose r ∈ Nat.smoothNumbers (k + 1) := by
  refine Nat.mem_smoothNumbers'.mpr fun p hp hd ↦ ?_
  have hpd : p ∣ n.descFactorial r := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hd _
  rw [Nat.descFactorial_eq_prod_range] at hpd
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd; rw [mem_range] at hi
  exact Nat.mem_smoothNumbers'.mp (h (n - i) (by omega) (by omega)) p hp hpi

/-- For fixed lower index, the ratio to the corresponding power is increasing. -/
private theorem scale_choose {a b r : ℕ} (hb : a ≤ b) : a.choose r * b ^ r ≤ b.choose r * a ^ r := by
  apply Nat.le_of_mul_le_mul_left _ r.factorial_pos
  rw [← mul_assoc, ← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range, show b ^ r = ∏ _i ∈ range r, b by simp,
    show a ^ r = ∏ _i ∈ range r, a by simp, ← prod_mul_distrib, ← prod_mul_distrib]
  apply Finset.prod_le_prod; intro i hi; rw [mem_range] at hi
  rw [Nat.sub_mul, Nat.sub_mul, mul_comm a b]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hb) _

private theorem log_four : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
open scoped ArithmeticFunction.Moebius

-- Selberg weights. Möbius inversion diagonalizes the quadratic form from the sieve.
private def weight (D d : ℕ) : ℝ := ∑ q ∈ Icc 1 D with d ∣ q, (μ (q / d) : ℝ) * (μ q / (q : ℝ))
private def mass (D : ℕ) : ℝ := ∑ q ∈ Icc 1 D, (μ q : ℝ) ^ 2 / q
private theorem weight_one (D : ℕ) : weight D 1 = mass D := by
  simp [weight, mass, sq, mul_div_assoc]

private theorem weight_le (D d : ℕ) : |weight D d| ≤ D := by
  have hm (i : ℕ) : |(μ i : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  refine (abs_sum_le_sum_abs ..).trans ?_; apply le_trans (b := ∑ _q ∈ Icc 1 D with d ∣ _q, (1 : ℝ))
  · refine sum_le_sum fun q hq ↦ ?_; rw [abs_mul, abs_div, Nat.abs_cast]
    have h : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
    exact product_le_one (hm _) (by positivity) (div_le_one_of_le₀ ((hm q).trans h) (by positivity))
  · simpa using (card_filter_le (Icc 1 D) (d ∣ ·))

private theorem divisors_in {D q : ℕ} (hq : q ∈ Icc 1 D) : {d ∈ Icc 1 D | d ∣ q} = q.divisors := by
  obtain ⟨ha, hb⟩ := mem_Icc.mp hq; ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h ↦ ⟨h.2, by omega⟩, fun h ↦
    ⟨⟨Nat.pos_of_dvd_of_pos h.1 ha, (Nat.le_of_dvd ha h.1).trans hb⟩, h.1⟩⟩

private theorem weight_sum {l D : ℕ} (hl : l ∈ Icc 1 D) :
    (∑ d ∈ Icc 1 D, if l ∣ d then weight D d else 0) = μ l / (l : ℝ) := by
  have hi := (sum_eq_iff_sum_mul_moebius_eq (f := fun i ↦ if i = l then (1 : ℝ) else 0)
    (g := fun i ↦ if l ∣ i then 1 else 0)).mp (by intro i hi; simp [Nat.mem_divisors, hi.ne'])
  simp only [weight, sum_filter, ite_sum_zero, ← ite_and]
  rw [sum_comm, ← sum_ite_eq' (Icc 1 D) l (fun i ↦ (μ i : ℝ) / i) |>.trans (ite_eq_left hl)]
  refine sum_congr rfl fun q hq ↦ ?_; have h := hi q (mem_Icc.mp hq).1
  rw [Nat.sum_divisorsAntidiagonal' (fun i j ↦ (μ i : ℝ) * if l ∣ j then 1 else 0)] at h
  rw [← divisors_in hq, sum_filter] at h; convert congrArg (· * ((μ q : ℝ) / q)) h using 1
  · rw [sum_mul]
    exact sum_congr rfl fun d hd ↦ by split_ifs <;> simp_all only [zero_mul, mul_zero, mul_one] <;> tauto
  · split_ifs <;> simp_all

private theorem diagonal {D : ℕ} :
    (∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, weight D d * weight D e * (d.gcd e : ℝ)) ≤ mass D := by
  have hg (d e : ℕ) (hd : d ∈ Icc 1 D) :
      (d.gcd e : ℝ) = ∑ l ∈ Icc 1 D, if l ∣ d ∧ l ∣ e then (l.totient : ℝ) else 0 := by
    have hd' := (mem_Icc.mp hd).1
    have hm : d.gcd e ∈ Icc 1 D :=
      mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left e hd', (Nat.gcd_le_left _ hd').trans (mem_Icc.mp hd).2⟩
    simp_rw [← Nat.dvd_gcd_iff, ← sum_filter, divisors_in hm, ← Nat.cast_sum, Nat.sum_totient]
  calc
    _ = ∑ l ∈ Icc 1 D, (l.totient : ℝ) * (∑ d ∈ Icc 1 D, if l ∣ d then weight D d else 0) ^ 2 := by
      simp only [sq, mul_sum, sum_mul]; conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun d hd ↦ ?_; conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun e _ ↦ ?_; rw [hg d e hd, mul_sum]
      exact sum_congr rfl fun l _ ↦ by by_cases a : l ∣ d <;> by_cases b : l ∣ e <;> simp [a, b, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun l hl ↦ ?_; rw [weight_sum hl]; have hl' := (mem_Icc.mp hl).1
      calc
        _ ≤ (l : ℝ) * (μ l / (l : ℝ)) ^ 2 := by gcongr; exact Nat.totient_le l
        _ = _ := by field_simp

private def cost (D j : ℕ) : ℝ := (∑ d ∈ Icc 1 D, if d ∣ j then weight D d * d else 0) ^ 2
private def mean (D : ℕ) : ℝ := ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, weight D d * weight D e * (d.gcd e : ℝ)
private theorem cost_sum (D m t : ℕ) (ht : 0 < t) :
    |(∑ j ∈ Ioc 0 (m / t), cost D j) - (m : ℝ) / t * mean D| ≤ (D : ℝ) ^ 6 := by
  have he : (∑ j ∈ Ioc 0 (m / t), cost D j) =
      ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, weight D d * weight D e * (d * (e : ℝ)) * ↑(m / (t * d.lcm e)) := by
    simp only [cost, sq, mul_sum, sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun d _ ↦ ?_; rw [sum_comm]; refine sum_congr rfl fun e _ ↦ ?_
    rw [mul_comm _ (↑(m / (t * d.lcm e)) : ℝ), ← Nat.div_div_eq_div_mul,
      ← Nat.Ioc_filter_dvd_card_eq_div (m / t) (d.lcm e), ← nsmul_eq_mul,
      ← sum_const, sum_filter]
    exact sum_congr rfl fun j _ ↦ by
      by_cases a : d ∣ j <;> by_cases b : e ∣ j <;> simp [a, b, Nat.lcm_dvd_iff]
      ring
  rw [he, mean, mul_sum, ← sum_sub_distrib]
  have bnd : (∑ _d ∈ Icc 1 D, ∑ _e ∈ Icc 1 D, (D : ℝ) ^ 4) = (D : ℝ) ^ 6 := by
    simp; ring
  refine (abs_sum_le_sum_abs ..).trans ?_; rw [← bnd]
  refine sum_le_sum fun d hd ↦ ?_; rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun e he' ↦ ?_
  obtain ⟨hd₀, hd₁⟩ := mem_Icc.mp hd; obtain ⟨he₀, he₁⟩ := mem_Icc.mp he'
  have hp := Nat.lcm_pos hd₀ he₀; have hq := Nat.mod_lt m (Nat.mul_pos ht hp)
  have hm := Nat.div_add_mod m (t * d.lcm e)
  have hg : (d.gcd e : ℝ) * d.lcm e = d * (e : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hu : (↑(m / (t * d.lcm e)) : ℝ) * (t * (d.lcm e : ℝ)) +
      ↑(m % (t * d.lcm e)) = m := by exact_mod_cast (by rw [mul_comm]; exact hm :
        m / (t * d.lcm e) * (t * d.lcm e) + m % (t * d.lcm e) = m)
  have hv : (↑(m % (t * d.lcm e)) : ℝ) < t * (d.lcm e : ℝ) := by exact_mod_cast hq
  have hs : |(↑(m / (t * d.lcm e)) : ℝ) - m / (t * (d.lcm e : ℝ))| ≤ 1 := by
    rw [sub_div' (by positivity), abs_div, abs_of_pos (by positivity : 0 < (t : ℝ) * d.lcm e),
      div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith [(m % (t * d.lcm e)).cast_nonneg (α := ℝ)]
  calc
    _ = |weight D d * weight D e * (d * (e : ℝ)) * (↑(m / (t * d.lcm e)) - m / (t * (d.lcm e : ℝ)))| := by
      rw [← hg]; congr 1; field_simp
    _ ≤ D * (D : ℝ) * (D * (D : ℝ)) * 1 := by
      simp only [abs_mul, Nat.abs_cast]; gcongr <;> apply weight_le
    _ = _ := by ring

private theorem sift {D u v t : ℕ} (hd : 1 ≤ D) (hu : u ≤ v) (ht : 0 < t) :
    (#{p ∈ Ioc (u / t) (v / t) | p.Prime ∧ D < p} : ℝ) * (mass D) ^ 2 ≤
      ((v : ℝ) - u) / t * mass D + 2 * (D : ℝ) ^ 6 := by
  have h₁ := (abs_le.mp (cost_sum D u t ht)).1; have h₂ := (abs_le.mp (cost_sum D v t ht)).2
  have h₃ := mul_le_mul_of_nonneg_left (diagonal (D := D))
    (show 0 ≤ ((v : ℝ) - u) / t from div_nonneg (sub_nonneg.mpr (by exact_mod_cast hu)) (by positivity))
  rw [← sum_Ioc_consecutive (cost D) (Nat.zero_le (u / t)) (Nat.div_le_div_right hu)] at h₂
  calc
    _ = ∑ p ∈ Ioc (u / t) (v / t) with p.Prime ∧ D < p, cost D p := by
      rw [← nsmul_eq_mul, ← sum_const]; refine sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hp₀, hp₁⟩ := (mem_filter.mp hp).2
      rw [cost, sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hd⟩)]
      · simp [weight_one]
      intro d hdd hne; rw [ite_eq_right (show ¬ d ∣ p from fun h ↦
        ((hp₀.eq_one_or_self_of_dvd d h).resolve_left hne) |>.not_lt (lt_of_le_of_lt (mem_Icc.mp hdd).2 hp₁))]
    _ ≤ ∑ p ∈ Ioc (u / t) (v / t), cost D p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ _ := by
      change _ * mean D ≤ _ at h₃; rw [sub_div] at h₃ ⊢; linarith

private theorem sum_squares (D : ℕ) : (∑ b ∈ Icc 1 D, ((b : ℝ) ^ 2)⁻¹) ≤ 2 := by
  suffices ∑ b ∈ Icc 1 D, ((b : ℝ) ^ 2)⁻¹ ≤ 2 - (D : ℝ)⁻¹ from this.trans (sub_le_self _ (by positivity))
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ D + 1)]; rcases Nat.eq_zero_or_pos D with rfl | h
    · norm_num
    have ht : ((D + 1 : ℕ) : ℝ)⁻¹ + ((↑(D + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (D : ℝ)⁻¹ := by
      push_cast; field_simp; linarith
    linarith

private theorem mass_log (D : ℕ) : log (D + 1 : ℝ) ≤ 2 * mass D := by
  choose b a he hs using (fun n : ℕ => exists_sq_mul_squarefree n)
  let f (n : ℕ) := (b n, a n); let g (u : ℕ × ℕ) := ((u.1 : ℝ) ^ 2)⁻¹ * ((μ u.2 : ℝ) ^ 2 / u.2)
  have hi : Function.Injective f := fun i j h ↦ by
    rw [← he i, ← he j]; exact congrArg (fun u : ℕ × ℕ ↦ u.1 ^ 2 * u.2) h
  have hsub : (Icc 1 D).image f ⊆ Icc 1 D ×ˢ Icc 1 D := by
    intro u hu; obtain ⟨n, hn, rfl⟩ := mem_image.mp hu
    obtain ⟨hn₀, hn₁⟩ := mem_Icc.mp hn; rw [← he n] at hn₀ hn₁
    have hp : 0 < b n ^ 2 ∧ 0 < a n := CanonicallyOrderedAdd.mul_pos.mp hn₀
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; nlinarith [hp.1],
      (Nat.le_of_dvd hn₀ (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)).trans hn₁⟩,
      mem_Icc.mpr ⟨hp.2, (Nat.le_of_dvd hn₀ (dvd_mul_left _ _)).trans hn₁⟩⟩
  calc
    _ ≤ (harmonic D : ℝ) := by simpa using log_add_one_le_harmonic D
    _ = ∑ u ∈ (Icc 1 D).image f, g u := by
      rw [sum_image hi.injOn, harmonic_eq_sum_Icc]; push_cast; refine sum_congr rfl fun i _ ↦ ?_
      have hm : (μ (a i) : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree (hs i)
      simp only [f, g, hm, one_div, ← mul_inv, ← Nat.cast_pow, ← Nat.cast_mul, he]
    _ ≤ ∑ u ∈ Icc 1 D ×ˢ Icc 1 D, g u := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by unfold g; positivity
    _ = (∑ b ∈ Icc 1 D, ((b : ℝ) ^ 2)⁻¹) * mass D := by
      rw [sum_product, mass, sum_mul]; simp only [g, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_squares _) (sum_nonneg fun _ _ ↦ by positivity)

private theorem interval_sum {k r x : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (hkx : k ≤ x) :
    (∑ t ∈ Ioc (x / k) ((x + r) / r), (t : ℝ)⁻¹) ≤ 2 + log k - log r := by
  have hk : 1 ≤ k := by omega
  have hx : 1 ≤ x := by omega
  have ht : x / k ≤ (x + r) / r := (Nat.div_le_div_left hrk hr).trans (Nat.div_le_div_right (by omega))
  have he (a : ℕ) : ∑ t ∈ Ioc 0 a, (t : ℝ)⁻¹ = harmonic a := by
    simp [harmonic_eq_sum_Icc, ← Icc_add_one_left_eq_Ioc]
  rw [← add_le_add_iff_left (∑ t ∈ Ioc 0 (x / k), (t : ℝ)⁻¹), sum_Ioc_consecutive _ (Nat.zero_le _) ht, he, he]
  have hl := log_le_harmonic_floor ((x : ℝ) / k) (by positivity)
  rw [Nat.floor_div_natCast, Nat.floor_natCast, log_div (by positivity) (by positivity)] at hl
  have hv : 1 ≤ (x + r) / r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hu : (↑((x + r) / r) : ℝ) ≤ 2 * (x : ℝ) / r :=
    Nat.cast_div_le.trans (by push_cast; gcongr; linarith [show (r : ℝ) ≤ x by exact_mod_cast hrk.trans hkx])
  have hb := log_le_log (by positivity) hu
  rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity)] at hb
  linarith [harmonic_le_one_add_log ((x + r) / r), log_two_lt_d9]

private def hits (x r D t : ℕ) := {p ∈ Ioc (x / t) ((x + r) / t) | p.Prime ∧ D < p}
-- Group prime factors larger than the block length by their complementary divisor.
private theorem count_factors {k r x D : ℕ} (hr : 1 ≤ r)
    (hdr : D ≤ r) (hs : (x + r).choose r ∈ Nat.smoothNumbers (k + 1)) :
    ((x + r).choose r).primeFactors.card ≤ r.primeCounting +
      ∑ t ∈ Ioc (x / k) ((x + r) / r), (hits x r D t).card := by
  let I := Ioc (x / k) ((x + r) / r)
  have hsub : ((x + r).choose r).primeFactors ⊆ r.primesLE ∪ I.biUnion (hits x r D) := by
    intro p hp; have hpr := Nat.prime_of_mem_primeFactors hp; have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpk := Nat.mem_smoothNumbers'.mp hs p hpr hpd
    rw [mem_union, Nat.mem_primesLE]; by_cases h : p ≤ r
    · exact .inl ⟨h, hpr⟩
    have ha : p ∣ (x + r).descFactorial r := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hpd _
    rw [Nat.descFactorial_eq_prod_range] at ha
    obtain ⟨i, hi, t, ht⟩ := (hpr.prime.dvd_finsetProd_iff _).mp ha; rw [mem_range] at hi
    have h₀ : 0 < t := Nat.pos_of_ne_zero fun h₀ ↦ by rw [h₀, mul_zero] at ht; omega
    refine .inr (mem_biUnion.mpr ⟨t, mem_Ioc.mpr ⟨?_, ?_⟩, mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hpr, by omega⟩⟩)
    · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < k), mul_comm]
      exact lt_of_lt_of_le (by omega : x < p * t) (Nat.mul_le_mul_right t (by omega))
    · rw [Nat.le_div_iff_mul_le hr, mul_comm]
      exact le_trans (Nat.mul_le_mul_right t (by omega : r ≤ p)) (by omega)
    · rw [Nat.div_lt_iff_lt_mul h₀]; omega
    · rw [Nat.le_div_iff_mul_le h₀]; omega
  exact (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add (Nat.primesLE_card_eq_primeCounting r).le card_biUnion_le))

private theorem hits_le {r n t D : ℕ} (hd : 1 ≤ D) (ht : 0 < t)
    (hl : 200 ≤ log r) (hm : log r ≤ 200 * mass D)
    (h : (D : ℝ) ^ 6 * t ≤ r) :
    (hits n r D t).card * log r ≤ 600 * r * (t : ℝ)⁻¹ := by
  have h₁ := sift hd (Nat.le_add_right n r) ht; rw [Nat.cast_add, add_sub_cancel_left, div_eq_mul_inv] at h₁
  have h₂ : (D : ℝ) ^ 6 ≤ (r : ℝ) * (t : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h
  have hg : 1 ≤ mass D := by linarith
  have hh : (hits n r D t).card * mass D ≤ 3 * (r : ℝ) * (t : ℝ)⁻¹ := by
    apply le_of_mul_le_mul_right _ (show 0 < mass D by linarith); unfold hits
    linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ (r : ℝ) * (t : ℝ)⁻¹ by positivity)]
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (hits n r D t).card)]

private theorem log_support {r N : ℕ} (hr : 0 < r) (hN : r ≤ N) :
    r * (log N - log r) ≤ (N.choose r).primeFactors.card * log N := by
  have hp : 0 < N := by omega
  have hb : N.choose r ≤ N ^ (N.choose r).primeFactors.card := by
    calc
      _ = ∏ p ∈ (N.choose r).primeFactors, p ^ (N.choose r).factorization p :=
        Nat.prod_primeFactors_pow_factorization (Nat.choose_ne_zero hN)
      _ ≤ ∏ _p ∈ (N.choose r).primeFactors, N := Finset.prod_le_prod fun _ _ ↦ Nat.pow_factorization_choose_le hp
      _ = _ := by simp
  have h := (scale_choose (r := r) hN).trans (Nat.mul_le_mul_right (r ^ r) hb)
  rw [Nat.choose_self, one_mul] at h
  have h' := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr h); push_cast at h'
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow] at h'; linarith

private theorem smooth_location {k x r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (hx : k ≤ x)
    (hl : 200 ≤ log r) (hp : (r.primeCounting : ℝ) * log r ≤ 2 * r)
    (hk : 25 * k.primeCounting ≤ 12 * r)
    (hs : (x + r).choose r ∈ Nat.smoothNumbers (k + 1)) :
    log (x + r : ℕ) - log r ≤ 4 + 1200 * (2 + log k - log r) := by
  let N := x + r; let P := (N.choose r).primeFactors
  have hN : 0 < N := by unfold N; omega
  have h₀ : 0 < (r : ℝ) := by positivity
  have h₁ : 25 * (P.card : ℝ) ≤ 12 * r := by
    have ht : P.card ≤ k.primeCounting :=
      (card_le_card (Nat.primeFactors_subset_of_mem_smoothNumbers hs)).trans_eq
        (Nat.primesLE_card_eq_primeCounting k)
    exact_mod_cast (show 25 * P.card ≤ 12 * r by omega)
  have h₂ := log_support hr (show r ≤ N from Nat.le_add_left ..)
  have h₃ : 13 * log N ≤ 25 * log r := by
    apply le_of_mul_le_mul_left _ h₀; linarith [mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg N)]
  let D := ⌊exp (log r / 100)⌋₊
  have hd : 1 ≤ D := Nat.one_le_floor_iff _ |>.mpr (Real.one_le_exp_iff.mpr (by linarith))
  have hu := Nat.floor_le (exp_pos (log r / 100)).le
  have hdr : D ≤ r := by
    rw [← Nat.cast_le (α := ℝ)]; exact hu.trans ((le_log_iff_exp_le h₀).mp (by linarith))
  have hD : log D ≤ log r / 100 := (log_le_iff_le_exp (by positivity)).mpr hu
  have hm : log r ≤ 200 * mass D := by
    have ht : exp (log r / 100) < D + (1 : ℝ) := Nat.lt_floor_add_one _
    linarith [mass_log D, (lt_log_iff_exp_lt (by positivity)).mpr ht]
  have hcount : P.card * log r ≤ 2 * (r : ℝ) + 600 * r * (2 + log k - log r) := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr (count_factors hr hdr hs); push_cast at hc
    refine (mul_le_mul_of_nonneg_right hc (log_natCast_nonneg r)).trans ?_; rw [add_mul, sum_mul]
    refine add_le_add hp <| le_trans ?_
      (mul_le_mul_of_nonneg_left (interval_sum hr hrk hx) (show 0 ≤ 600 * (r : ℝ) by positivity))
    rw [mul_sum]; refine sum_le_sum fun t ht ↦ ?_
    obtain ⟨ht₁, ht₂⟩ := mem_Ioc.mp ht; have ht₀ : 0 < t := (Nat.zero_le _).trans_lt ht₁
    apply hits_le hd ht₀ hl hm
    have ht₃ : (t : ℝ) * r ≤ N := by exact_mod_cast (Nat.le_div_iff_mul_le hr).mp ht₂
    have ht₄ := log_le_log (by positivity) ht₃; rw [log_mul (by positivity) h₀.ne'] at ht₄
    rw [← log_le_log_iff (by positivity) h₀, log_mul (by positivity) (by positivity), log_pow]; norm_num; linarith
  apply le_of_mul_le_mul_left _ h₀; change _ * (log N - _) ≤ _
  have h₄ : log N ≤ 2 * log r := by linarith
  linarith [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) P.card)]

private theorem pi_upper : ∀ᶠ k : ℕ in atTop, k.primeCounting * log k ≤ 7 / 5 * (k : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1 / 100) (by norm_num)),
    eventually_gt_atTop 1] with k hk hk'
  rw [Nat.floor_natCast] at hk; have hp := log_pos (show 1 < (k : ℝ) by exact_mod_cast hk')
  exact ((le_div_iff₀ hp).mp hk).trans
    (mul_le_mul_of_nonneg_right (by rw [log_four]; linarith [log_two_lt_d9]) (by positivity))

-- The sieve bounds the position of a smooth block, so the prime gap estimate applies.
private theorem locate {k x r A : ℕ} (hA : 4000 ≤ (A : ℝ)) (hr : 1 ≤ r) (hrk : r ≤ k) (hx : k ≤ x)
    (hl : 200 ≤ log r) (hp : (r.primeCounting : ℝ) * log r ≤ 2 * r)
    (hk : 25 * k.primeCounting ≤ 12 * r) (ha : (k : ℝ) ≤ r * log k)
    (hs : (x + r).choose r ∈ Nat.smoothNumbers (k + 1)) :
    let L := (log x + log (x + r : ℕ)) / 2
    2 * (L ^ (A + 1))⁻¹ < log (x + r : ℕ) - log x := by
  intro L; have hk₀ : 0 < k := by omega
  have hx₀ : 0 < x := by omega
  have h₁ := log_le_log (by positivity) (show (r : ℝ) ≤ k by exact_mod_cast hrk)
  have h₂ := log_le_log (by positivity) (show (k : ℝ) ≤ x by exact_mod_cast hx)
  have h₃ := log_le_log (by positivity) (show (x : ℝ) ≤ ↑(x + r : ℕ) by exact_mod_cast Nat.le_add_right x r)
  have hL : log k ≤ L := by unfold L; linarith
  have hL' : 200 ≤ L := by linarith
  have hl' : 1 ≤ log L := (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_three])
  have h₄ := log_le_log (by positivity) (ha.trans (mul_le_mul_of_nonneg_left hL (by positivity)))
  rw [log_mul (by positivity) (by positivity)] at h₄
  have h₅ := smooth_location hr hrk hx hl hp hk hs
  have h₆ : ((x + r : ℕ) : ℝ) ≤ r * L ^ A := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
    push_cast at h₅ ⊢; linarith [mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ log L)]
  have h₇ := log_le_sub_one_of_pos (show 0 < (x : ℝ) / ↑(x + r : ℕ) by positivity)
  rw [log_div (by positivity) (by positivity)] at h₇
  calc
    _ < (r : ℝ) / ↑(x + r : ℕ) := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity), pow_succ, ← mul_assoc, mul_comm 2]
      exact (mul_le_mul_of_nonneg_right h₆ (by norm_num : (0 : ℝ) ≤ 2)).trans_lt
        (mul_lt_mul_of_pos_left (by linarith) (by positivity))
    _ = 1 - (x : ℝ) / ↑(x + r : ℕ) := by push_cast; field_simp; ring
    _ ≤ _ := by linarith

private theorem upper_of_primes {A : ℕ} (hA : 4000 ≤ (A : ℝ))
    (gap : ∀ᶠ L : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ |log p - L| ≤ (L ^ (A + 1))⁻¹) :
    ∀ᶠ k in atTop, f k < 3 * k / log k := by
  let y (k : ℕ) := (k : ℝ) / log k; let r (k : ℕ) := ⌊59 / 20 * y k⌋₊
  have ht : Tendsto (fun k : ℕ ↦ log k) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto y atTop atTop := by
    refine ((tendsto_exp_div_pow_atTop 1).comp ht).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk; simp [y, exp_log (show 0 < (k : ℝ) by positivity)]
  have hr : Tendsto r atTop atTop := tendsto_nat_floor_atTop.comp (hy.const_mul_atTop (by norm_num))
  obtain ⟨a, hgap⟩ := eventually_atTop.1 gap
  filter_upwards [ht.eventually (eventually_ge_atTop (max 4 a)), hy.eventually (eventually_ge_atTop 40),
    pi_upper, hr.eventually pi_upper, (ht.comp hr).eventually (eventually_ge_atTop 200),
    hr.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with k hl hy' hk hp hlr hr₀ hk₀
  change 200 ≤ log (r k) at hlr; obtain ⟨hl₀, hl₁⟩ := max_le_iff.mp hl
  have hu : (r k : ℝ) ≤ 59 / 20 * y k := Nat.floor_le (by positivity)
  have hd : 59 / 20 * y k < (r k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hc : 35 / 12 * y k ≤ (r k : ℝ) := by linarith
  have hk' : (k.primeCounting : ℝ) ≤ 7 / 5 * y k := by
    unfold y; rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < log k)]; exact hk
  have hπ : 25 * k.primeCounting ≤ 12 * r k := by
    exact_mod_cast (show 25 * (k.primeCounting : ℝ) ≤ 12 * r k by linarith)
  have he : y k * log k = k := div_mul_cancel₀ _ (by linarith)
  have hrk : r k ≤ k := by
    rw [← Nat.cast_le (α := ℝ)]; nlinarith [mul_le_mul_of_nonneg_left hl₀ (by linarith : 0 ≤ y k)]
  have ha : (k : ℝ) ≤ r k * log k := by
    exact he.symm.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  suffices Erdos961Prop k (r k) by
    have hf : f k ≤ r k := by rw [f, ite_eq_left hk₀]; exact Nat.sInf_le (s := {n | Erdos961Prop k n}) this
    rw [mul_div_assoc]; exact (Nat.cast_le.mpr hf).trans_lt (show (r k : ℝ) < 3 * y k by linarith)
  intro m hm; obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hx : k ≤ x := by omega
  have hx₀ : 0 < x := by omega
  by_contra! hs
  have hs' := smooth_choose (k := k) (r := r k) (n := x + r k) (by omega)
    (fun i hi hj ↦ hs i (by constructor <;> omega))
  have hb := locate hA hr₀ hrk hx hlr (by linarith [(r k).cast_nonneg (α := ℝ)]) hπ ha hs'
  have h₁ := log_le_log (by positivity) (show (k : ℝ) ≤ x by exact_mod_cast hx)
  have h₂ := log_le_log (by positivity) (show (x : ℝ) ≤ ↑(x + r k : ℕ) by exact_mod_cast Nat.le_add_right x _)
  obtain ⟨p, hpp, hp'⟩ := hgap ((log x + log (x + r k : ℕ)) / 2) (by linarith); obtain ⟨h₃, h₄⟩ := abs_le.mp hp'
  have hxp : x < p := by
    by_contra! h; linarith [log_le_log (by exact_mod_cast hpp.pos) (show (p : ℝ) ≤ x by exact_mod_cast h)]
  have hpx : p ≤ x + r k := by
    by_contra! h; linarith [log_le_log (by positivity) (show (↑(x + r k : ℕ) : ℝ) ≤ p by exact_mod_cast h.le)]
  have := Nat.mem_smoothNumbers'.mp (hs p (by constructor <;> omega)) p hpp (dvd_refl p); omega

theorem erdos_961.variants.erdos_upper_bound :
    ∀ᶠ k in atTop, f k < 3 * k / log k := by
  exact upper_of_primes (A := 4000) (by norm_num) (prime_gap 4000)

end
end Erdos961
