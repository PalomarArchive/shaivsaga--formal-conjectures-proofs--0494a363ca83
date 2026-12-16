module
/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/

public import Mathlib

@[expose] public section

open Matrix
open scoped MatrixGroups

section DiagonalSubgroups

variable (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R]

/-- The multiplicative group homomorphism `(Rˣ)ⁿ →* GL(n, R)` given by mapping a vector `x` to
`Matrix.diagonal x`. -/
def Matrix.GeneralLinearGroup.diagonalHom : (n → Rˣ) →* GeneralLinearGroup n R where
  toFun := fun d ↦ ⟨Matrix.diagonal (fun i ↦ d i), Matrix.diagonal (fun i ↦ (d i).inv), by simp, by simp⟩
  map_mul' x y := by ext; simp [-mul_diagonal, -diagonal_mul]
  map_one' := by ext; simp

/-- The group of invertible diagonal matrices. -/
def Matrix.GeneralLinearGroup.diagonalSubgroup : Subgroup (GeneralLinearGroup n R) :=
  Subgroup.map (Matrix.GeneralLinearGroup.diagonalHom n R) ⊤

/-- The group of invertible diagonal matrices with determinant 1. -/
def Matrix.SpecialLinearGroup.diagonalSubgroup : Subgroup (SpecialLinearGroup n R) :=
  (Matrix.GeneralLinearGroup.diagonalSubgroup n R).comap Matrix.SpecialLinearGroup.toGL

end DiagonalSubgroups

namespace Margulis

open Matrix SpecialLinearGroup
open scoped MatrixGroups Polynomial LaurentSeries

universe u

section FunctionFieldDiagonalOrbit

variable (F : Type u) [Field F] [Fintype F]

/-- The natural inclusion `F[t] →+* F((t⁻¹))`. The field `F((t⁻¹))` is modelled by the Laurent
series field `F⸨X⸩`, whose variable `X` plays the role of `t⁻¹`, so the polynomial variable `t`
is sent to `X⁻¹`. -/
noncomputable def polyToLaurent : F[X] →+* F⸨X⸩ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) 1)

/-!
We adapt the even–odd descent of Lai and Sprang (arXiv:2606.00633, Proposition 2.3)
to two reciprocal places. Write q = 2b + 1 for the cardinality of F. We sum
the values of z / (z^(2b) + 1) along successive squares of z. The product bound
holds for every nonzero constant separating the two forms at each place.

As in Huang and Shi (arXiv:2504.17644), the two places give four coordinates
over the field with parameter t = z + z⁻¹. We reduce bases by their leading
coefficients. Two choices of the separating constant give different lattices
related by a contracting shear. This last observation replaces the need to
classify compact orbits.
-/

open Polynomial IsUltrametricDist Filter Topology IntermediateField
open scoped WithZero
noncomputable section
variable {F}
section Descent
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [Algebra F K]

omit [IsUltrametricDist K] in
private lemma constNorm {a : F} (ha : a ≠ 0) : ‖algebraMap F K a‖ = 1 := by
  have h : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) h, ← norm_pow, ← map_pow,
    FiniteField.pow_card_sub_one_eq_one _ ha, map_one, norm_one]

private lemma polyNorm {z : K} (hz : 0 < ‖z‖) (hn : ‖z‖ ≠ 1) (P : F[X]) (hp : P ≠ 0) :
    ∃ i ≤ P.natDegree, ‖aeval z P‖ = ‖z‖ ^ i ∧ (1 < ‖z‖ → i = P.natDegree) ∧
      (P.coeff 0 = 0 → i ≠ 0) := by
  induction P using Polynomial.recOnHorner with
  | M0 => contradiction
  | MX P h ih =>
    obtain ⟨i, hi, he, hd, -⟩ := ih h
    refine ⟨i + 1, ?_, ?_, ?_, by simp⟩
    · simpa [h]
    · rw [map_mul, aeval_X, norm_mul, he, pow_succ]
    · intro hl; simp [h, hd hl]
  | MC P a h ha ih =>
    rw [map_add, aeval_C, natDegree_add_C]
    have hc : ‖algebraMap F K a‖ = 1 := constNorm ha
    by_cases hP : P = 0
    · exact ⟨0, by simp [hP, hc, ha]⟩
    obtain ⟨i, hi, he, hd, hnz⟩ := ih hP
    rw [norm_add_eq_max_of_norm_ne_norm (by
      rw [he, hc]; exact mt (pow_eq_one_iff_of_nonneg hz.le (hnz h)).mp hn), he, hc]
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact ⟨0, by simp [max_eq_right (pow_le_one₀ hz.le hl.le), hl.not_gt, h, ha]⟩
    · exact ⟨i, hi, max_eq_left (one_le_pow₀ hl.le), hd, by simp [h, ha]⟩

private lemma prodNorm {z : K} (hz : 1 < ‖z‖) (P : F[X]) (hp : P ≠ 0) :
    1 ≤ ‖aeval z P‖ * ‖aeval z⁻¹ P‖ := by
  obtain ⟨i, -, hi, hd, -⟩ := polyNorm (zero_lt_one.trans hz) hz.ne' P hp
  obtain ⟨j, hj, he, -⟩ := polyNorm (z := z⁻¹) (by rw [norm_inv]; positivity)
    (by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hz).ne) P hp
  rw [hi, hd hz, he, norm_inv, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact pow_le_pow_right₀ hz.le hj

-- Even and odd powers cannot cancel. Nonzero elements of F(z²) have norms
-- that are even powers of ‖z‖, including when ‖z‖ < 1.
private lemma parity {z : K} (hz : 0 < ‖z‖) (hn : ‖z‖ ≠ 1) {a d : K}
    (ha : a ∈ F⟮z ^ 2⟯) (hd : d ∈ F⟮z ^ 2⟯) :
    ‖a + z * d‖ = max ‖a‖ ‖z * d‖ := by
  by_cases ha0 : a = 0
  · simp [ha0, mul_nonneg hz.le (norm_nonneg d)]
  by_cases hd0 : d = 0
  · simp [hd0]
  have ex (w : K) (hw : w ∈ F⟮z ^ 2⟯) (hw0 : w ≠ 0) :
      ∃ n m : ℕ, ‖w‖ = ‖z‖ ^ (2 * n) / ‖z‖ ^ (2 * m) := by
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff F w).mp hw
    have h : ‖z ^ 2‖ ≠ 1 := by rw [norm_pow, ne_eq, pow_eq_one_iff_of_nonneg hz.le (by decide)]; exact hn
    have h' : 0 < ‖z ^ 2‖ := by rw [norm_pow]; positivity
    obtain ⟨n, -, hP, -⟩ := polyNorm h' h P (by rintro rfl; simp at hw0)
    obtain ⟨m, -, hQ, -⟩ := polyNorm h' h Q (by rintro rfl; simp at hw0)
    exact ⟨n, m, by rw [norm_div, hP, hQ, norm_pow, pow_mul, pow_mul]⟩
  obtain ⟨i, j, hi⟩ := ex _ ha ha0
  obtain ⟨k, l, hk⟩ := ex _ hd hd0
  apply norm_add_eq_max_of_norm_ne_norm
  rw [hi, norm_mul, hk, ← mul_div_assoc, ne_eq, div_eq_div_iff (by positivity) (by positivity),
    mul_comm ‖z‖, ← pow_succ, ← pow_add, ← pow_add, pow_right_inj₀ hz hn]
  omega

omit [Fintype F] in
private lemma splitPoly (P : F[X]) : ∃ A B : F[X], P = A.comp (X ^ 2) + X * B.comp (X ^ 2) ∧
    A.natDegree ≤ P.natDegree ∧ B.natDegree ≤ P.natDegree := by
  induction P using Polynomial.recOnHorner with
  | M0 => exact ⟨0, 0, by simp⟩
  | MC P a _ _ ih =>
    obtain ⟨A, B, h, hA, hB⟩ := ih
    refine ⟨A + C a, B, ?_, by simpa, by simpa⟩
    rw [add_comp, C_comp, h]; ring
  | MX P hP ih =>
    obtain ⟨A, B, h, hA, hB⟩ := ih
    refine ⟨B * X, A, ?_, ?_, by rw [natDegree_mul_X hP]; omega⟩
    · rw [mul_comp, X_comp, h]; ring
    · rw [natDegree_mul_X hP]
      exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)

-- The roots of X^b + 1 are simple and lie in F. At each such root x the
-- determinant identity gives A(x)² = x B(x)², and x is a nonsquare.
private lemma poleDvd (hF : ringChar F ≠ 2) {b : ℕ} (hb : 2 * b + 1 = Fintype.card F)
    (A B U V : F[X])
    (h : (X ^ b + 1) * (U * B - V * A) + (X ^ b - 1) * (X * B ^ 2 - A ^ 2) = 0) :
    (X ^ b + 1) ∣ A ∧ (X ^ b + 1) ∣ B := by
  let H : F[X] := X ^ b + 1
  let G : F[X] := X ^ Fintype.card F - X
  have gn : G ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
  have gd : H ∣ G := ⟨X * (X ^ b - 1), by dsimp [G, H]; rw [← hb, pow_succ, mul_comm 2, pow_mul]; ring⟩
  have hn : H ≠ 0 := ne_zero_of_dvd_ne_zero gn gd
  have gs : G.Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
    simp
  have nd : H.roots.Nodup := Multiset.nodup_of_le (roots.le_of_dvd gn gd)
    (by rw [FiniteField.roots_X_pow_card_sub_X]; exact Finset.univ.nodup)
  have vanish (x : F) (hx : x ∈ H.roots) : A.eval x = 0 ∧ B.eval x = 0 := by
    have hx' : x ^ b + 1 = 0 := by simpa [H, IsRoot] using (mem_roots hn).mp hx
    have hd : x ^ b - 1 ≠ 0 := sub_ne_zero.mpr (by
      rw [eq_neg_of_add_eq_zero_left hx']; exact Ring.neg_one_ne_one_of_char_ne_two hF)
    have he := congrArg (eval x) h
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_zero, hx',
      zero_mul, zero_add, mul_eq_zero, hd, false_or, sub_eq_zero] at he
    by_cases hB : B.eval x = 0
    · simp [hB] at he ⊢; by_contra ha; exact pow_ne_zero 2 ha he.symm
    have ha : A.eval x / B.eval x ≠ 0 := by
      refine div_ne_zero (fun hz ↦ ?_) hB
      have : x = 0 := by simpa [hz, hB] using he
      simp [this, show b ≠ 0 from by have : 1 < Fintype.card F := Fintype.one_lt_card; omega] at hx'
    have hh := FiniteField.pow_card_sub_one_eq_one _ ha
    rw [← hb, Nat.add_sub_cancel, pow_mul, div_pow, ← he, mul_div_cancel_right₀ _ (pow_ne_zero _ hB)] at hh
    exact (hd (sub_eq_zero.mpr hh)).elim
  have claim (P : F[X]) (hp : ∀ x ∈ H.roots, P.eval x = 0) : H ∣ P := by
    by_cases hp0 : P = 0
    · rw [hp0]; exact dvd_zero _
    exact (gs.of_dvd gn gd).dvd_of_roots_le_roots hn ((Multiset.le_iff_subset nd).mpr fun x hx ↦
      (mem_roots hp0).mpr (hp x hx))
  exact ⟨claim A fun x hx ↦ (vanish x hx).1, claim B fun x hx ↦ (vanish x hx).2⟩

-- We descend on finite sums and take a common subsequence for the two places.
-- The factor z^(2b) - 1 on Q allows cancellation of the poles in each step.
private def fold (b : ℕ) : ℕ → K → K
  | 0, _ => 0
  | n + 1, z => fold b n (z ^ 2) + z / ((z ^ 2) ^ b + 1)

private def form (b n : ℕ) (P Q : F[X]) (z : K) (a : F) : K :=
  aeval z P + (fold b n z + algebraMap F K a) * ((z ^ 2) ^ b - 1) * aeval z Q

private def mass (b n : ℕ) (P Q : F[X]) (z : K) (a : F) : ℝ :=
  ‖form b n P Q z 0‖ * ‖form b n P Q z a‖

omit [Fintype F] [IsUltrametricDist K] in
private lemma fold_mem (b n : ℕ) {z : K} {L : IntermediateField F K} (hz : z ∈ L) :
    fold b n z ∈ L := by
  induction n generalizing z with
  | zero => exact L.zero_mem
  | succ n ih =>
    rw [fold]
    exact L.add_mem (ih (pow_mem hz _))
      (L.div_mem hz (L.add_mem (pow_mem (pow_mem hz _) _) L.one_mem))

omit [Fintype F] [IsUltrametricDist K] in
private lemma eval_mem (P : F[X]) (z : K) : aeval z P ∈ F⟮z⟯ :=
  (mem_adjoin_simple_iff F _).mpr ⟨P, 1, by simp⟩

omit [Fintype F] in
private lemma normPole {z : K} (hz : 0 < ‖z‖) (hn : ‖z‖ ≠ 1) {b : ℕ} (hb : b ≠ 0) :
    ‖(z ^ 2) ^ b + 1‖ = max (‖z‖ ^ (2 * b)) 1 ∧ ‖(z ^ 2) ^ b - 1‖ = max (‖z‖ ^ (2 * b)) 1 := by
  have ne : ‖(z ^ 2) ^ b‖ ≠ 1 := by
    rw [norm_pow, norm_pow, ← pow_mul, ne_eq, pow_eq_one_iff_of_nonneg hz.le (by positivity)]; exact hn
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by rwa [norm_one]),
    norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg, norm_one])]
  simp [pow_mul]

-- Write P = U(z²) + z V(z²) and Q = A(z²) + z B(z²). Splitting each form
-- gives L + z M. Taking the determinant of (L, z M) for the two constants
-- cancels the shorter sum. What remains is z times the displayed polynomial
-- times a factor of norm one.
set_option maxHeartbeats 1000000 in
private lemma splitBound {z : K} (hz : 0 < ‖z‖) (hn : ‖z‖ ≠ 1) {b n : ℕ} (hb : b ≠ 0)
    {a : F} (ha : a ≠ 0) {P Q U V A B : F[X]} (hp : P = U.comp (X ^ 2) + X * V.comp (X ^ 2))
    (hq : Q = A.comp (X ^ 2) + X * B.comp (X ^ 2)) :
    ‖z‖ * ‖aeval (z ^ 2) ((X ^ b + 1) * (U * B - V * A) + (X ^ b - 1) * (X * B ^ 2 - A ^ 2))‖ ≤
      mass b (n + 1) P Q z a ∧
    ∀ R S : F[X], A = (X ^ b + 1) * R → B = (X ^ b + 1) * S →
      mass b n (U + X * (X ^ b - 1) * S) R (z ^ 2) a ≤ mass b (n + 1) P Q z a ∧
      ‖z‖ ^ 2 * mass b n (V + (X ^ b - 1) * R) S (z ^ 2) a ≤ mass b (n + 1) P Q z a := by
  let y := z ^ 2
  let e := y ^ b - 1
  let h := y ^ b + 1
  have hh : h ≠ 0 := norm_pos_iff.mp ((lt_max_of_lt_right zero_lt_one).trans_eq (normPole hz hn hb).1.symm)
  have hu : ‖e / h‖ = 1 := by
    rw [norm_div, show ‖e‖ = ‖h‖ from (normPole hz hn hb).2.trans (normPole hz hn hb).1.symm]
    exact div_self (norm_ne_zero_iff.mpr hh)
  let t (c : F) := (fold b n y + algebraMap F K c) * e
  let L (c : F) := aeval y U + t c * aeval y A + (e / h) * y * aeval y B
  let M (c : F) := aeval y V + t c * aeval y B + (e / h) * aeval y A
  have split (c : F) : ‖L c‖ ≤ ‖form b (n + 1) P Q z c‖ ∧
      ‖z * M c‖ ≤ ‖form b (n + 1) P Q z c‖ := by
    have h1 : form b (n + 1) P Q z c = L c + z * M c := by
      simp only [form, hp, hq, map_add, map_mul, aeval_X, aeval_comp, map_pow,
        fold, L, M, t, e, h, y, div_eq_mul_inv]
      ring
    have hy := mem_adjoin_simple_self F y
    have he : e ∈ F⟮y⟯ := sub_mem (pow_mem hy _) (one_mem _)
    have ht : t c ∈ F⟮y⟯ := mul_mem (add_mem (fold_mem b n hy) (IntermediateField.algebraMap_mem _ _)) he
    have hd : e / h ∈ F⟮y⟯ := div_mem he (add_mem (pow_mem hy _) (one_mem _))
    rw [h1, parity (F := F) hz hn
      (add_mem (add_mem (eval_mem U y) (mul_mem ht (eval_mem A y)))
        (mul_mem (mul_mem hd hy) (eval_mem B y)))
      (add_mem (add_mem (eval_mem V y) (mul_mem ht (eval_mem B y))) (mul_mem hd (eval_mem A y)))]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  constructor
  · have eq : z * (algebraMap F K a * (e / h)) *
        aeval y ((X ^ b + 1) * (U * B - V * A) + (X ^ b - 1) * (X * B ^ 2 - A ^ 2)) =
        L 0 * (z * M a) - (z * M 0) * L a := by
      simp only [map_add, map_sub, map_pow, map_one, map_mul, aeval_X, L, M, t, map_zero]
      change z * (_ * (e / h)) * (h * _ + e * _) = _
      field_simp; ring
    have hrw (w : K) : ‖z‖ * ‖w‖ = ‖z * (algebraMap F K a * (e / h)) * w‖ := by
      rw [norm_mul, norm_mul, norm_mul, constNorm ha, hu, one_mul, mul_one]
    rw [hrw, eq, sub_eq_add_neg]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul, norm_neg, norm_mul (z * M 0)]
    exact max_le (mul_le_mul (split 0).1 (split a).2 (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (split 0).2 (split a).1 (norm_nonneg _) (norm_nonneg _))
  · intro R S hR hS
    have hl (c : F) : form b n (U + X * (X ^ b - 1) * S) R (z ^ 2) c = L c := by
      simp only [form, L, t, hR, hS, map_add, map_sub, map_mul, map_pow, map_one, aeval_X]
      dsimp [e, h, y] at hh ⊢; rw [pow_right_comm (z ^ 2) 2 b]; field_simp; ring
    have hm (c : F) : form b n (V + (X ^ b - 1) * R) S (z ^ 2) c = M c := by
      simp only [form, M, t, hR, hS, map_add, map_sub, map_mul, map_pow, map_one, aeval_X]
      dsimp [e, h, y] at hh ⊢; rw [pow_right_comm (z ^ 2) 2 b]; field_simp; ring
    simp only [mass, hl, hm]
    rw [sq ‖z‖, mul_mul_mul_comm ‖z‖ ‖z‖, ← norm_mul z, ← norm_mul z]
    exact ⟨mul_le_mul (split 0).1 (split a).1 (norm_nonneg _) (norm_nonneg _),
      mul_le_mul (split 0).2 (split a).2 (norm_nonneg _) (norm_nonneg _)⟩

-- Multiply the two local bounds. A nonzero determinant has product of norms
-- at least one. If it vanishes, cancel X^b + 1 and descend on a nonzero part.
private lemma descent (hF : ringChar F ≠ 2) {b : ℕ} (hb : 2 * b + 1 = Fintype.card F)
    {a d : F} (ha : a ≠ 0) (hd : d ≠ 0) {z : K} (hz : 1 < ‖z‖) (P Q : F[X])
    (hne : P ≠ 0 ∨ Q ≠ 0) (n : ℕ) (hn : Q.natDegree < n) :
    1 ≤ mass b n P Q z a * mass b n P Q z⁻¹ d := by
  induction n generalizing P Q z with
  | zero => omega
  | succ n ih =>
    have hb' : b ≠ 0 := by have : 1 < Fintype.card F := Fintype.one_lt_card; omega
    by_cases hQ : Q = 0
    · have h := one_le_pow₀ (prodNorm hz P (hne.resolve_right (not_ne_iff.mpr hQ))) (n := 2)
      rw [mul_pow] at h
      simpa only [mass, form, hQ, map_zero, mul_zero, add_zero, sq] using h
    obtain ⟨U, V, hp, -⟩ := splitPoly P
    obtain ⟨A, B, hq, hA, hB⟩ := splitPoly Q
    have h0 := zero_lt_one.trans hz
    have h1 := splitBound (n := n) h0 hz.ne' hb' ha hp hq
    have h2 := splitBound (n := n) (z := z⁻¹) (by rw [norm_inv]; positivity)
      (by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hz).ne) hb' hd hp hq
    rw [norm_inv, inv_pow] at h2
    have hz' : 1 < ‖z ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hz (by decide)
    have cancel (x y : ℝ) (k : ℕ) : ‖z‖ ^ k * x * ((‖z‖⁻¹) ^ k * y) = x * y := by
      rw [mul_mul_mul_comm, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
    by_cases he : (X ^ b + 1) * (U * B - V * A) + (X ^ b - 1) * (X * B ^ 2 - A ^ 2) = 0
    · obtain ⟨⟨R, hr⟩, ⟨S, hs⟩⟩ := poleDvd hF hb A B U V he
      obtain ⟨er, es⟩ := h1.2 R S hr hs
      obtain ⟨fr, fs⟩ := h2.2 R S hr hs
      have small (W : F[X]) (hw : W ≠ 0) (hw' : ((X ^ b + 1) * W).natDegree ≤ Q.natDegree) :
          W.natDegree < n := by
        rw [natDegree_mul (by simpa using X_pow_add_C_ne_zero (Nat.pos_of_ne_zero hb') (1 : F)) hw,
          ← C_1, natDegree_X_pow_add_C] at hw'
        omega
      by_cases hr0 : R = 0
      · have hs0 : S ≠ 0 := by rintro rfl; simp [hr, hr0, hs] at hq; contradiction
        have h := ih hz' (V + (X ^ b - 1) * R) S (Or.inr hs0) (small S hs0 (hs ▸ hB))
        rw [← cancel _ _ 2] at h
        exact h.trans (mul_le_mul es fs (by unfold mass; positivity) (by unfold mass; positivity))
      exact (ih hz' (U + X * (X ^ b - 1) * S) R (Or.inr hr0) (small R hr0 (hr ▸ hA))).trans
        (mul_le_mul er fr (by unfold mass; positivity) (by unfold mass; positivity))
    · have h := prodNorm hz' _ he
      rw [← cancel _ _ 1, pow_one, pow_one] at h
      exact h.trans (mul_le_mul h1.1 h2.1 (by positivity) (by unfold mass; positivity))

omit [Fintype F] in
private lemma fold_bound {b : ℕ} (hb : b ≠ 0) (n : ℕ) {z : K}
    (hz : 0 < ‖z‖) (hn : ‖z‖ ≠ 1) : ‖fold b n z‖ ≤ 1 := by
  induction n generalizing z with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold]
    apply (norm_add_le_max _ _).trans
    refine max_le (ih (by rw [norm_pow]; positivity)
      (by rw [norm_pow, ne_eq, pow_eq_one_iff_of_nonneg hz.le (by decide)]; exact hn)) ?_
    rw [norm_div, (normPole hz hn hb).1, div_le_one (lt_max_of_lt_right zero_lt_one)]
    rcases lt_or_gt_of_ne hn with h|h
    · exact le_max_of_le_right h.le
    · exact le_max_of_le_left (le_self_pow₀ h.le (by positivity))

private def pair (P Q : F[X]) (z u a : K) :=
  ‖aeval z P + u * aeval z Q‖ * ‖aeval z P + (u + a) * aeval z Q‖

private lemma products [ProperSpace K] (hF : ringChar F ≠ 2) {z : K} (hz : 1 < ‖z‖) :
    ∃ (u v : K) (c : ℝ), 0 < c ∧ ∀ (a : F), a ≠ 0 → ∀ P Q : F[X], P ≠ 0 ∨ Q ≠ 0 →
    c ≤ pair P Q z u (algebraMap F K a) * pair P Q z⁻¹ v 1 := by
  let b := Fintype.card F / 2
  have hb : 2 * b + 1 = Fintype.card F := by
    have := FiniteField.odd_card_of_char_ne_two hF; dsimp [b]; omega
  have hb' : b ≠ 0 := by have : 1 < Fintype.card F := Fintype.one_lt_card; omega
  let D : F[X] := (X ^ 2) ^ b - 1
  have hd : D ≠ 0 := by
    dsimp [D]; rw [← pow_mul, ← C_1]; exact X_pow_sub_C_ne_zero (by positivity) _
  let C₀ := ‖aeval z D‖ ^ 2 * ‖aeval z⁻¹ D‖ ^ 2
  have hc : 0 < C₀ := by
    dsimp [C₀]; rw [← mul_pow]; exact pow_pos (zero_lt_one.trans_le (prodNorm hz D hd)) _
  obtain ⟨⟨u, v⟩, -, f, hf, hl⟩ := (isCompact_closedBall (0 : K × K) 1).tendsto_subseq
    (x := fun n ↦ (fold b n z, fold b n z⁻¹)) (fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (fold_bound hb' n (zero_lt_one.trans hz) hz.ne') (fold_bound hb' n
        (by rw [norm_inv]; positivity) (by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hz).ne)))
  refine ⟨u, v, C₀⁻¹, inv_pos.mpr hc, ?_⟩
  intro a ha P Q hne
  have hm (w : K) (d : F) (n : ℕ) : mass b n (D * P) Q w d =
      ‖aeval w D‖ ^ 2 * pair P Q w (fold b n w) (algebraMap F K d) := by
    have h (r : F) : form b n (D * P) Q w r =
        aeval w D * (aeval w P + (fold b n w + algebraMap F K r) * aeval w Q) := by
      simp only [D, form, map_mul, map_sub, map_one, map_pow, aeval_X]; ring
    rw [mass, h, h, norm_mul, norm_mul (aeval w D), map_zero, add_zero, pair, sq, mul_mul_mul_comm]
  have cont : Continuous (fun x : K × K ↦ pair P Q z x.1 (algebraMap F K a) *
      pair P Q z⁻¹ x.2 1) := by unfold pair; fun_prop
  apply ge_of_tendsto (cont.continuousAt.tendsto.comp hl)
  filter_upwards [hf.tendsto_atTop.eventually (eventually_gt_atTop Q.natDegree)] with n hn
  have h := descent hF hb ha one_ne_zero hz (D * P) Q (hne.imp_left (mul_ne_zero hd)) _ hn
  rw [hm, hm, map_one, mul_mul_mul_comm (‖aeval z D‖ ^ 2)] at h
  rw [mul_comm] at h
  exact (inv_le_iff_one_le_mul₀ hc).mpr h

end Descent

open scoped Valued PowerSeries
open WithZero MonoidWithZeroHom.ValueGroup₀
local notation "I" => Fin 4

@[instance_reducible] private def rank (F : Type u) [Field F] : (Valued.v (R := F⸨X⸩)).RankOne := by
  haveI : (Valued.v (R := F⸨X⸩)).IsNontrivial :=
    (Valuation.isNontrivial_iff_exists_lt_one _).mpr ⟨HahnSeries.single 1 1, by simp,
      by rw [LaurentSeries.valuation_single_zpow, ← exp_zero, exp_lt_exp]; decide⟩
  exact (Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
    (MulArchimedean.comap embedding.toMonoidHom embedding_strictMono)).some

attribute [local instance] rank

private def psEquiv (F : Type u) [Field F] : F⟦X⟧ ≃+* 𝒪[F⸨X⸩] :=
  RingEquiv.ofBijective ((HahnSeries.ofPowerSeries ℤ F).codRestrict 𝒪[F⸨X⸩] fun x ↦
    (LaurentSeries.val_le_one_iff_eq_coe F _).mpr ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h), fun y ↦ by
      obtain ⟨x, hx⟩ := (LaurentSeries.val_le_one_iff_eq_coe F _).mp y.prop
      exact ⟨x, Subtype.ext hx⟩⟩

private theorem proper : ProperSpace F⸨X⸩ :=
  Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
    ⟨inferInstance, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (psEquiv F),
      Finite.of_injective _ (((IsLocalRing.ResidueField.mapEquiv (psEquiv F).symm).trans
        PowerSeries.residueFieldOfPowerSeries).injective)⟩

private def t (F : Type u) [Field F] : F⸨X⸩ := HahnSeries.single (-1) 1

omit [Fintype F] in
private lemma t_gt : 1 < ‖t F‖ := by
  rw [Valued.toNormedField.one_lt_norm_iff, t, LaurentSeries.valuation_single_zpow,
    ← exp_zero, exp_lt_exp]; decide

omit [Fintype F] in
private lemma poly_eq (P : F[X]) : polyToLaurent F P = aeval (t F) P := by
  have h : (algebraMap F F⸨X⸩) = HahnSeries.C := RingHom.ext (LaurentSeries.algebraMap_apply F)
  rw [aeval_def, h]; rfl

omit [Fintype F] in
private lemma norm_discrete {x : F⸨X⸩} {i : ℤ} (h : ‖x‖ < ‖t F‖ ^ i) : ‖x‖ ≤ ‖t F‖ ^ (i - 1) := by
  have hv (j : ℤ) : Valued.v (t F ^ j) = exp j := by
    rw [map_zpow₀, t, LaurentSeries.valuation_single_zpow, neg_neg, ← WithZero.exp_zsmul, smul_eq_mul, mul_one]
  rw [← norm_zpow, Valued.toNormedField.norm_lt_iff, hv] at h
  rw [← norm_zpow, Valued.toNormedField.norm_le_iff, hv]
  by_cases h0 : Valued.v x = 0
  · rw [h0]; exact zero_le
  rw [← exp_log h0, exp_lt_exp] at h
  rw [← exp_log h0, exp_le_exp]; omega

-- The Catalan identity supplies a root of s² - t s + 1. Take the larger root.
omit [Fintype F] in
private lemma split_t : ∃ z : F⸨X⸩, 1 < ‖z‖ ∧ z + z⁻¹ = t F := by
  let f := (HahnSeries.ofPowerSeries ℤ F).comp <|
    (PowerSeries.expand 2 (by decide)).toRingHom.comp (PowerSeries.map (Nat.castRingHom F))
  let x : F⸨X⸩ := HahnSeries.single 1 1
  let s := f PowerSeries.catalanSeries * x
  have ht : x * t F = 1 := by simp [x, t, HahnSeries.single_mul_single]
  have hx : f PowerSeries.X = x ^ 2 := by
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      PowerSeries.map_X, PowerSeries.expand_X, map_pow, HahnSeries.ofPowerSeries_X]; rfl
  have hs : s ^ 2 + 1 = s * t F := by
    dsimp [s]; rw [mul_pow, mul_assoc _ x, ht, mul_one, ← hx, ← map_pow, ← map_mul,
      ← map_one f, ← map_add, PowerSeries.catalanSeries_sq_mul_X_add_one]
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have he : s + s⁻¹ = t F := by field_simp; linear_combination hs
  rcases lt_trichotomy ‖s‖ 1 with h|h|h
  · exact ⟨s⁻¹, by rw [norm_inv]; exact one_lt_inv₀ (norm_pos_iff.mpr hs0) |>.mpr h,
      by rw [inv_inv, add_comm, he]⟩
  · have hl := norm_add_le_max s s⁻¹
    rw [he, norm_inv, h, inv_one, max_self] at hl
    exact (t_gt.not_ge hl).elim
  exact ⟨s, h, he⟩

omit [Fintype F] in
private lemma ps_small (x : F⟦X⟧) : ‖HahnSeries.ofPowerSeries ℤ F x‖ < 1 ↔
    PowerSeries.constantCoeff x = 0 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  change Valued.v ((psEquiv F x : 𝒪[F⸨X⸩]) : F⸨X⸩) < 1 ↔ _
  rw [← Valuation.Integer.not_isUnit_iff_valuation_lt_one, isUnit_map_iff,
    PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_ne_iff]

local notation "K" => F⸨X⸩
local notation "G" => SL(4, K)
local notation "p₀" => polyToLaurent F
local notation "ι" => Matrix.SpecialLinearGroup.map (n := I) p₀
local notation "Γ" => MonoidHom.range ι
local notation "D₄" => diagonalSubgroup I K

section Reduction
omit [Fintype F]
private def fits (g : G) (s : I → ℤ) := ∀ i j, ‖g i j‖ ≤ ‖t F‖ ^ s j

private lemma t_pos : 0 < ‖t F‖ := zero_lt_one.trans t_gt

private lemma t_ne : t F ≠ 0 := norm_pos_iff.mp t_pos

-- Divide each column by its height. A positive sum of exponents makes
-- the reduction of this integral matrix singular over F.
private lemma leading (g : G) (s : I → ℤ) (hs : fits g s) (hp : 0 < ∑ j, s j) :
    ∃ v : I → F, v ≠ 0 ∧ ∀ i, ‖∑ j, g i j * (t F ^ (-s j)) * algebraMap F K (v j)‖ < 1 := by
  let E := HahnSeries.ofPowerSeries ℤ F
  let R := PowerSeries.constantCoeff (R := F)
  have he (i j) : ∃ a : F⟦X⟧, E a = g i j * t F ^ (-s j) := by
    rw [← LaurentSeries.val_le_one_iff_eq_coe, ← Valued.toNormedField.norm_le_one_iff,
      norm_mul, norm_zpow, _root_.zpow_neg, ← div_eq_mul_inv, div_le_one (zpow_pos t_pos _)]
    exact hs i j
  choose M hM using he
  let B := Matrix.of M
  have hB : E.mapMatrix B = g.1 * diagonal (fun j ↦ t F ^ (-s j)) := by
    apply Matrix.ext; intro i j; rw [mul_diagonal]; exact hM i j
  have hk : (R.mapMatrix B).det = 0 := by
    rw [← R.map_det, ← ps_small]
    change ‖E B.det‖ < 1
    rw [E.map_det, hB, det_mul, g.prop, one_mul, det_diagonal, Fin.prod_univ_four,
      ← zpow_add₀ t_ne, ← zpow_add₀ t_ne, ← zpow_add₀ t_ne, norm_zpow, zpow_lt_one_iff_right₀ t_gt]
    rw [Fin.sum_univ_four] at hp; omega
  obtain ⟨v, hv, hk⟩ := exists_mulVec_eq_zero_iff.mpr hk
  refine ⟨v, hv, fun i ↦ ?_⟩
  have hh : ‖E ((B *ᵥ (PowerSeries.C ∘ v)) i)‖ < 1 := by
    apply (ps_small _).mpr
    change R _ = 0
    rw [R.map_mulVec]
    have h : R ∘ (PowerSeries.C ∘ v) = v := by ext; simp [R]
    rw [h, ← RingHom.mapMatrix_apply, hk]; rfl
  rw [E.map_mulVec, ← RingHom.mapMatrix_apply, hB] at hh
  simpa only [mulVec, dotProduct, mul_diagonal, Function.comp_apply, E,
    HahnSeries.ofPowerSeries_C, LaurentSeries.algebraMap_apply] using hh

end Reduction

set_option maxHeartbeats 800000 in
private lemma improve (g : G) (s : I → ℤ) (hs : fits g s) (hp : 0 < ∑ j, s j) :
    ∃ (γ : SL(4, F[X])) (r : I → ℤ), fits (g * ι γ) r ∧ ∑ j, r j < ∑ j, s j := by
  classical
  obtain ⟨v, hv, h⟩ := leading g s hs hp
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun i ↦ v i ≠ 0).exists_max_image s
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have hj' := (Finset.mem_filter.mp hj).2
  let c (i : I) := C (v i / v j) * X ^ (s j - s i).toNat
  have hc : c j = 1 := by simp [c, div_self hj']
  have hd : ((1 : Matrix I I F[X]).updateCol j c).det = 1 := by
    simpa [one_apply, hc] using det_updateCol_sum (1 : Matrix I I F[X]) j c
  let γ : SL(4, F[X]) := ⟨_, hd⟩
  refine ⟨γ, Function.update s j (s j - 1), ?_, Finset.sum_lt_sum ?_ ?_⟩
  · have pc (i : I) : p₀ (c i) = t F ^ (-s i) * algebraMap F K (v i) *
        (t F ^ s j / algebraMap F K (v j)) := by
      unfold c; rw [poly_eq, map_mul, aeval_C, map_div₀, map_pow, aeval_X]
      by_cases hi : v i = 0
      · simp [hi]
      have hs' := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), sub_eq_add_neg, zpow_add₀ t_ne]
      ring
    have hg : (g * ι γ).1 = g.1.updateCol j (g.1 *ᵥ (p₀ ∘ c)) := by
      change g.1 * (p₀).mapMatrix ((1 : Matrix I I F[X]).updateCol j c) = _
      rw [RingHom.mapMatrix_apply, Matrix.map_updateCol, ← RingHom.mapMatrix_apply, map_one,
        mul_updateCol, mul_one]
    intro i l
    rw [hg, updateCol_apply]
    split
    · subst l
      rw [Function.update_self]
      apply norm_discrete
      have eq : (g.1 *ᵥ (p₀ ∘ c)) i =
          (∑ m, g i m * t F ^ (-s m) * algebraMap F K (v m)) * (t F ^ s j / algebraMap F K (v j)) := by
        simp only [mulVec, dotProduct, Function.comp_apply, pc, Finset.sum_mul, mul_assoc]
      rw [eq, norm_mul, norm_div, norm_zpow, constNorm hj', div_one]
      exact mul_lt_of_lt_one_left (zpow_pos t_pos _) (h i)
    · next hlj => rw [Function.update_of_ne hlj]; exact hs i l
  · intro i _; by_cases hi : i = j <;> simp [Function.update, hi]
  · exact ⟨j, Finset.mem_univ _, by simp⟩

-- A positive lower bound on coordinate products bounds every column height
-- from below. Minimize their sum among bases related by polynomial matrices.
private def good (g : G) (c : ℝ) :=
  ∀ v : I → F[X], g.1 *ᵥ (p₀ ∘ v) ≠ 0 → c ≤ ∏ i, ‖(g.1 *ᵥ (p₀ ∘ v)) i‖

private lemma reduce (g : G) {c : ℝ} (hg : good g c)
    {m : ℤ} (hm : (‖t F‖ ^ (4 : ℕ)) ^ m ≤ c) :
    ∃ γ : SL(4, F[X]), fits (g * ι γ) (fun _ ↦ -3 * m) := by
  have lo (γ : SL(4, F[X])) (s : I → ℤ) (h : fits (g * ι γ) s) (j : I) : m ≤ s j := by
    let B := g * ι γ
    have hn : (fun i ↦ B i j) ≠ 0 := fun he ↦ one_ne_zero
      (B.prop.symm.trans (det_eq_zero_of_column_eq_zero j (fun i ↦ congrFun he i)))
    have hp : c ≤ ∏ i, ‖B i j‖ := hg (fun i ↦ γ i j) hn
    have hprod : ∏ i : I, ‖B i j‖ ≤ ∏ _i : I, ‖t F‖ ^ s j := by
      have aux : ∀ u : Finset I, ∏ i ∈ u, ‖B i j‖ ≤ ∏ _i ∈ u, ‖t F‖ ^ s j := by
        intro u; induction u using Finset.induction_on with
        | empty => simp
        | @insert a u ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (h a j) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (zpow_nonneg t_pos.le _)
      exact aux Finset.univ
    have h' := (hm.trans hp).trans hprod
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast,
      ← zpow_natCast _ 4, ← _root_.zpow_mul, ← _root_.zpow_mul, zpow_le_zpow_iff_right₀ t_gt] at h'
    omega
  let P (n : ℤ) := ∃ (γ : SL(4, F[X])) (s : I → ℤ), fits (g * ι γ) s ∧ ∑ j, s j = n
  have hmin : ∃ n, P n ∧ ∀ z, P z → n ≤ z := by
    apply Int.exists_least_of_bdd
    · refine ⟨∑ _ : I, m, ?_⟩
      rintro _ ⟨γ, s, h, rfl⟩
      exact Finset.sum_le_sum (fun j _ ↦ lo γ s h j)
    · obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image
        (fun p : I × I ↦ ‖g p.1 p.2‖) Finset.univ_nonempty
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖g i.1 i.2‖ (t_gt (F := F))
      refine ⟨_, 1, fun _ ↦ n, ?_, rfl⟩
      intro j k; simpa using (hi (j, k) (Finset.mem_univ _)).trans hn.le
  obtain ⟨_, ⟨γ, s, h, rfl⟩, hmin⟩ := hmin
  have hsum : ∑ i, s i ≤ 0 := by
    by_contra! hh
    obtain ⟨δ, r, hr, lt⟩ := improve _ _ h hh
    rw [mul_assoc, ← map_mul] at hr
    exact lt.not_ge (hmin _ ⟨_, _, hr, rfl⟩)
  refine ⟨γ, fun i j ↦ (h i j).trans ((zpow_le_zpow_iff_right₀ t_gt).mpr ?_)⟩
  have he : (∑ i ∈ Finset.univ.erase j, m) ≤ ∑ i ∈ Finset.univ.erase j, s i :=
    Finset.sum_le_sum fun i _ ↦ lo γ s h i
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at he
  change s j ≤ -3 * m
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at he
  norm_num at he; omega

private lemma closed_lattice : IsClosed (Γ : Set G) := by
  have : DiscreteTopology Γ := by
    apply discreteTopology_of_isOpen_singleton_one
    have he : ({1} : Set Γ) = ⋂ i, ⋂ j, {x : Γ | ‖x.val i j - (1 : G) i j‖ < 1} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; simp
      intro hx
      obtain ⟨γ, hγ⟩ := x.prop
      apply Subtype.ext
      change x.val = (1 : G)
      rw [← hγ, ← map_one ι]
      congr 1
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      have hs : ‖p₀ (γ i j - (1 : SL(4, F[X])) i j)‖ < 1 := by
        rw [map_sub]
        change ‖ι γ i j - ι 1 i j‖ < 1
        rw [hγ, map_one]; exact hx i j
      by_contra hn
      rw [poly_eq] at hs
      obtain ⟨k, -, hk, -⟩ := polyNorm (z := t F) t_pos t_gt.ne' _ (sub_ne_zero.mpr hn)
      rw [hk] at hs; exact hs.not_ge (one_le_pow₀ t_gt.le)
    rw [he]
    have hc : Continuous fun x : Γ ↦ (x.val : G).val :=
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous).comp continuous_subtype_val
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt (((hc.matrix_elem i j).sub continuous_const).norm) continuous_const
  exact Subgroup.isClosed_of_discreteTopology

omit [Fintype F] in
private lemma diagRep (d : D₄) : ∃ v : I → K, d.val.val = diagonal v := by
  obtain ⟨u, _, hu⟩ := d.prop
  exact ⟨fun i ↦ u i, congrArg Units.val hu.symm⟩

omit [Fintype F] in
private lemma good_diag {g : G} {c : ℝ} (hg : good g c) (d : D₄) : good (d.val * g) c := by
  obtain ⟨u, hu⟩ := diagRep d
  have hp : ∏ i, u i = 1 := by rw [← det_diagonal, ← hu, d.val.prop]
  intro v h
  rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hu] at h ⊢
  simp only [mulVec_diagonal, norm_mul, Finset.prod_mul_distrib]
  rw [← norm_prod _ u, hp, norm_one, one_mul]
  exact hg v (by intro he; rw [he, mulVec_zero] at h; contradiction)

private lemma compact_orbit {g : G} {c : ℝ} (hc : 0 < c) (hg : good g c) :
    IsCompact (closure (MulAction.orbit D₄ (QuotientGroup.mk g : G ⧸ Γ))) := by
  have : ProperSpace K := proper
  have : IsClosed (Γ : Set G) := closed_lattice
  obtain ⟨m, hm, -⟩ := exists_mem_Ico_zpow hc (one_lt_pow₀ (t_gt (F := F)) (n := 4) (by decide))
  have h := (SpecialLinearGroup.isClosedEmbedding_val (n := I)).isCompact_preimage
    (isCompact_closedBall (0 : K) (‖t F‖ ^ (-3 * m))).matrix
  have h' := h.image (QuotientGroup.continuous_mk (N := Γ))
  apply h'.closure_of_subset
  rintro _ ⟨d, rfl⟩
  obtain ⟨γ, hγ⟩ := reduce _ (good_diag hg d) hm
  refine ⟨d.val * g * ι γ, ?_, QuotientGroup.mk_mul_of_mem _ ⟨γ, rfl⟩⟩
  intro i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hγ i j

-- Clear negative powers simultaneously at r and r⁻¹. The two scale factors
-- cancel when taking the product of norms.
omit [Fintype F] in
private lemma clearPoly (P : F[X]) :
    ∃ (n : ℕ) (Q : F[X]), ∀ z : K, z ≠ 0 → z + z⁻¹ = t F → aeval z Q = z ^ n * p₀ P := by
  induction P using Polynomial.recOnHorner with
  | M0 => exact ⟨0, 0, by simp⟩
  | MC P a _ _ ih =>
    obtain ⟨n, Q, h⟩ := ih
    refine ⟨n, Q + X ^ n * C a, fun z hz he ↦ ?_⟩
    rw [map_add, h z hz he, map_mul, map_pow, aeval_X, aeval_C, map_add, mul_add, poly_eq (C a), aeval_C]
  | MX P _ ih =>
    obtain ⟨n, Q, h⟩ := ih
    refine ⟨n + 1, Q * (X ^ 2 + 1), fun z hz he ↦ ?_⟩
    rw [map_mul, h z hz he, map_add, map_pow, aeval_X, map_one, map_mul, poly_eq X, aeval_X, ← he]
    rw [pow_succ]; field_simp; ring

omit [Fintype F] in
private lemma clearVec (x : I → F[X]) : ∃ (n : ℕ) (P Q : F[X]),
    ∀ z : K, z ≠ 0 → z + z⁻¹ = t F →
      aeval z P = z ^ n * (p₀ (x 0) + z * p₀ (x 1)) ∧ aeval z Q = z ^ n * (p₀ (x 2) + z * p₀ (x 3)) := by
  choose d A h using fun i ↦ clearPoly (x i)
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image d Finset.univ_nonempty
  let B (i : I) := X ^ (d j - d i) * A i
  have hh (z : K) (hz : z ≠ 0) (he : z + z⁻¹ = t F) (i : I) : aeval z (B i) = z ^ (d j) * p₀ (x i) := by
    dsimp [B]; rw [map_mul, map_pow, aeval_X, h i z hz he, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hj i (Finset.mem_univ _))]
  exact ⟨d j, B 0 + X * B 1, B 2 + X * B 3, fun z hz he ↦ by
    simp only [map_add, map_mul, aeval_X, hh z hz he]; constructor <;> ring⟩

-- Each pair of rows evaluates the same polynomial pair at one place.
-- The coefficient k normalizes the determinant. Changing a adds a multiple
-- of the first row to the second.
private def frame {R : Type*} [CommRing R] (r s u v k a : R) : Matrix I I R :=
  !![1, r, u, u * r; a, a * r, a * u + 1, (a * u + 1) * r;
     1, s, v, v * s; k, k * s, k * (v + 1), k * (v + 1) * s]

private lemma frame_det {R : Type*} [CommRing R] (r s u v k a : R) :
    (frame r s u v k a).det = -k * (r - s) ^ 2 := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp [det_fin_three, submatrix_apply, frame, Fin.succAbove, Fin.lt_def]
  ring

set_option maxHeartbeats 1000000 in
private lemma frame_good {r u v k : K} (hr : r ≠ 0) (he : r + r⁻¹ = t F)
    {a : F} (ha : a ≠ 0) {c : ℝ} (h : ∀ P Q : F[X], P ≠ 0 ∨ Q ≠ 0 →
      c ≤ pair P Q r u (algebraMap F K a) * pair P Q r⁻¹ v 1)
    {g : G} (hg : g.val = frame r r⁻¹ u v k (algebraMap F K a)⁻¹) : good g (‖k‖ * c) := by
  intro x hx
  let w := g.1 *ᵥ (p₀ ∘ x)
  obtain ⟨n, P, Q, hPQ⟩ := clearVec x
  obtain ⟨hp, hq⟩ := hPQ r hr he
  obtain ⟨hp', hq'⟩ := hPQ r⁻¹ (inv_ne_zero hr) (by rw [inv_inv, add_comm, he])
  have ha' : algebraMap F K a ≠ 0 := fun h0 ↦ ha ((algebraMap F K).injective (h0.trans (map_zero _).symm))
  have e0 : r ^ n * w 0 = aeval r P + u * aeval r Q := by
    simp [w, hg, frame, dotProduct, Fin.sum_univ_four, hp, hq]; ring
  have e1 : algebraMap F K a * (r ^ n * w 1) = aeval r P + (u + algebraMap F K a) * aeval r Q := by
    simp [w, hg, frame, dotProduct, Fin.sum_univ_four, hp, hq]; field_simp; ring
  have e2 : (r⁻¹) ^ n * w 2 = aeval r⁻¹ P + v * aeval r⁻¹ Q := by
    simp [w, hg, frame, dotProduct, Fin.sum_univ_four, hp', hq']; ring
  have e3 : (r⁻¹) ^ n * w 3 = k * (aeval r⁻¹ P + (v + 1) * aeval r⁻¹ Q) := by
    simp [w, hg, frame, dotProduct, Fin.sum_univ_four, hp', hq']; ring
  have hn : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra! h0
    simp [h0.1, h0.2, hr, ha'] at e0 e1 e2 e3
    apply hx; change w = 0; funext i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  specialize h P Q hn
  unfold pair at h
  rw [← e0, ← e1, ← e2] at h
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg k)).trans_eq
  rw [Fin.prod_univ_four]
  change _ = ‖w 0‖ * ‖w 1‖ * ‖w 2‖ * ‖w 3‖
  have e := congrArg norm e3
  rw [norm_mul k] at e
  calc
    _ = ‖r ^ n * w 0‖ * ‖algebraMap F K a * (r ^ n * w 1)‖ * ‖(r⁻¹) ^ n * w 2‖ * ‖(r⁻¹) ^ n * w 3‖ := by
      rw [e]; ring
    _ = _ := by simp only [norm_mul, norm_pow, norm_inv, inv_pow, constNorm ha]; field_simp

private def shear (a : K) : G := Matrix.SpecialLinearGroup.transvection (show (1 : I) ≠ 0 by decide) a

private def axis (w : Kˣ) : D₄ :=
  let b : I → Kˣ := ![w, 1, w⁻¹, 1]
  ⟨⟨diagonal (fun i ↦ (b i).val), by simp [det_diagonal, Fin.prod_univ_four, b]⟩, b,
    Subgroup.mem_top _, Units.ext rfl⟩

omit [Fintype F] in
private lemma shear_axis (w : Kˣ) (a : K) : shear (a * (w : K)⁻¹) * (axis w).val = (axis w).val * shear a := by
  let b : I → Kˣ := ![w, 1, w⁻¹, 1]
  let d : I → K := fun i ↦ (b i).val
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ((1 + Matrix.single (1 : I) (0 : I) (a * (w : K)⁻¹)) * diagonal d) i j =
    (diagonal d * (1 + Matrix.single (1 : I) (0 : I) a)) i j
  rw [mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.add_apply, Matrix.single_apply,
    Matrix.single_apply, Matrix.one_apply]
  by_cases h : (1 : I) = i ∧ (0 : I) = j
  · obtain ⟨rfl, rfl⟩ := h; simp [d, b]
  simp only [h, ↓reduceIte, add_zero]; split <;> simp_all

omit [Fintype F] in
private lemma continuous_shear : Continuous (shear (F := F)) := by
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  change Continuous fun a : K ↦ ((1 : Matrix I I K) + Matrix.single (1 : I) (0 : I) a) i j
  simp only [Matrix.add_apply, Matrix.single_apply]
  split <;> fun_prop

-- A convergent subsequence of the first orbit and the matching subsequence
-- of the second have the same limit. If both orbits are closed, the diagonal
-- element relating the two points fixes the limit, hence the entire orbit.
private lemma proximal (x : G ⧸ Γ) (a : K) (hx : IsCompact (MulAction.orbit D₄ x))
    (hy : IsClosed (MulAction.orbit D₄ (shear a • x))) : shear a • x = x := by
  have : IsClosed (Γ : Set G) := closed_lattice
  have : FirstCountableTopology (Matrix I I K) := inferInstanceAs (FirstCountableTopology (I → I → K))
  have : FirstCountableTopology G :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.firstCountableTopology
  let d (n : ℕ) := axis (Units.mk0 (t F ^ n) (pow_ne_zero _ t_ne))
  obtain ⟨p, ⟨b, hb⟩, f, hf, hp⟩ := hx.tendsto_subseq (x := fun n ↦ d n • x) fun n ↦ ⟨d n, rfl⟩
  have ht : Tendsto (fun n : ℕ ↦ shear (a * (t F ^ n)⁻¹)) atTop (𝓝 (1 : G)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(t F)⁻¹‖ < 1 by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ t_gt)
    simpa [inv_pow, shear, Function.comp_def] using! (continuous_shear.tendsto _).comp (h.const_mul a)
  have hp' : Tendsto (fun n ↦ d (f n) • (shear a • x)) atTop (𝓝 p) := by
    have h := (ht.comp hf.tendsto_atTop).smul hp
    rw [one_smul] at h
    refine h.congr' (Eventually.of_forall fun n ↦ ?_)
    change shear (a * (t F ^ f n)⁻¹) • ((d (f n)).val • x) = (d (f n)).val • (shear a • x)
    rw [← mul_smul, ← mul_smul]
    exact congrArg (· • x) (shear_axis (Units.mk0 _ _) a)
  obtain ⟨e, he⟩ := hy.mem_of_tendsto hp' (Eventually.of_forall fun n ↦ ⟨d (f n), rfl⟩)
  have hcomm (i j : D₄) : i * j = j * i := by
    obtain ⟨u, hu⟩ := diagRep i
    obtain ⟨v, hv⟩ := diagRep j
    apply Subtype.ext; apply Subtype.ext
    change i.val.val * j.val.val = j.val.val * i.val.val
    rw [hu, hv, diagonal_mul_diagonal, diagonal_mul_diagonal]; simp [mul_comm]
  change b • x = p at hb
  change e • (shear a • x) = p at he
  let w := e⁻¹ * b
  have hw : w • x = shear a • x := by rw [show w = e⁻¹ * b from rfl, mul_smul, hb, ← he, inv_smul_smul]
  have hwp : w • p = p := tendsto_nhds_unique (hp.const_smul w.val)
    (hp'.congr' (Eventually.of_forall fun n ↦ by
      change d (f n) • (shear a • x) = w • (d (f n) • x)
      rw [← hw, ← mul_smul, ← mul_smul, hcomm]))
  apply MulAction.injective b
  change b • (shear a • x) = b • x
  rw [← hw, ← mul_smul, hcomm, mul_smul, hb, hwp]

-- A nontrivial shear fixing the coset would give a nonzero lattice vector
-- supported in the second coordinate alone.
omit [Fintype F] in
private lemma distinct {g : G} {c : ℝ} (hc : 0 < c) (hg : good g c) {a : K} (ha : a ≠ 0) :
    shear a • (QuotientGroup.mk g : G ⧸ Γ) ≠ QuotientGroup.mk g := by
  intro he
  change (QuotientGroup.mk (shear a * g) : G ⧸ Γ) = QuotientGroup.mk g at he
  obtain ⟨γ, hγ⟩ := QuotientGroup.eq.mp he.symm
  have eq : g * ι γ = shear a * g := by rw [hγ, mul_inv_cancel_left]
  obtain ⟨j, hj⟩ : ∃ j, g 0 j ≠ 0 := by
    by_contra! h
    exact one_ne_zero (g.prop.symm.trans (det_eq_zero_of_row_eq_zero 0 h))
  let v (i : I) := γ i j - (1 : SL(4, F[X])) i j
  let w := g.1 *ᵥ (p₀ ∘ v)
  have hw (i) : w i = (Matrix.transvection (1 : I) (0 : I) a * g.1) i j - g i j := by
    have h : p₀ ∘ v = (fun i ↦ ι γ i j) - (fun i ↦ ι 1 i j) := by
      funext l; exact map_sub p₀ _ _
    dsimp only [w]; rw [h, mulVec_sub]
    change (g * ι γ) i j - (g * ι 1) i j = _
    rw [eq, map_one, mul_one]; rfl
  have hn : w ≠ 0 := by
    intro h
    have he' := hw 1
    rw [h, Pi.zero_apply, transvection_mul_apply_same, add_sub_cancel_left] at he'
    exact mul_ne_zero ha hj he'.symm
  have h0 := hw 0
  rw [transvection_mul_apply_of_ne 1 0 0 j (by decide), sub_self] at h0
  exact (hc.trans_le (hg v hn)).ne' (Finset.prod_eq_zero (Finset.mem_univ 0) (norm_eq_zero.mpr h0))

private lemma shift_frame {R : Type*} [CommRing R] (r s u v k a d : R) :
    Matrix.transvection (1 : I) (0 : I) d * frame r s u v k a = frame r s u v k (a + d) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = 1
  · subst i; rw [transvection_mul_apply_same]; fin_cases j <;> simp [frame] <;> ring
  rw [transvection_mul_apply_of_ne _ _ _ _ hi]
  fin_cases i
  · rfl
  · exact (hi rfl).elim
  · rfl
  · rfl

private lemma two_frames (hF : ringChar F ≠ 2) :
    ∃ (g : G) (c : ℝ), 0 < c ∧ good g c ∧ ∃ a : K, a ≠ 0 ∧ good (shear a * g) c := by
  have : ProperSpace K := proper
  obtain ⟨r, hr, he⟩ := split_t (F := F)
  have hr0 := norm_pos_iff.mp (zero_lt_one.trans hr)
  have hr' : r - r⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hh := congrArg norm h
    rw [norm_inv] at hh
    exact (inv_lt_one_of_one_lt₀ hr).not_ge (hh ▸ hr.le)
  obtain ⟨u, v, c, hc, h⟩ := products hF hr
  let k := -((r - r⁻¹) ^ 2)⁻¹
  have hk : k ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hr'))
  let g : G := ⟨frame r r⁻¹ u v k 1, by rw [frame_det]; simp [k, hr']⟩
  have ha : (-1 : K) ≠ 1 := by
    intro hh
    exact Ring.neg_one_ne_one_of_char_ne_two hF ((algebraMap F K).injective (by simpa using hh))
  refine ⟨g, ‖k‖ * c, mul_pos (norm_pos_iff.mpr hk) hc, ?_, -1 - 1, sub_ne_zero.mpr ha, ?_⟩
  · apply frame_good hr0 he one_ne_zero (h _ one_ne_zero)
    rw [map_one, inv_one]
  · apply frame_good hr0 he (neg_ne_zero.mpr one_ne_zero) (h _ (neg_ne_zero.mpr one_ne_zero))
    rw [map_neg, map_one, inv_neg, inv_one]
    change Matrix.transvection (1 : I) (0 : I) (-1 - 1:K) * frame r r⁻¹ u v k 1 = _
    rw [shift_frame, show (1 : K) + (-1 - 1) = -1 by ring]

private lemma conclude (hF : ringChar F ≠ 2) :
    ∃ z : G ⧸ Γ, IsCompact (closure (MulAction.orbit D₄ z)) ∧ ¬IsClosed (MulAction.orbit D₄ z) := by
  obtain ⟨g, c, hc, hg, a, ha, hy⟩ := two_frames hF
  have h := compact_orbit hc hg
  by_cases hx : IsClosed (MulAction.orbit D₄ (QuotientGroup.mk g : G ⧸ Γ))
  · refine ⟨QuotientGroup.mk (shear a * g), compact_orbit hc hy, ?_⟩
    rw [hx.closure_eq] at h
    exact fun h' ↦ distinct hc hg ha (proximal _ a h h')
  exact ⟨_, h, hx⟩

end

attribute [-instance] SetLike.GradeZero.instMonoid SetLike.GradeZero.instSemiring
  SetLike.GradeZero.instCommSemiring SetLike.GradeZero.instAlgebraSubtypeMemOfNat
  SetLike.GradeZero.instRing SetLike.GradeZero.instCommRing in
/-- **Huang–Shi, Theorem 1.2**

Let `F` be a finite field of characteristic `p ∈ {3, 5, 7, 11}`, and set
`K = F((t⁻¹))`, `A = F[t]`. Here `K` is modelled by the Laurent series field `F⸨X⸩` with
`X = t⁻¹`, so that `A` is embedded via `t ↦ X⁻¹`. Let

* `D` be the diagonal subgroup of `SL₄(K)`,
* `Γ = SL₄(A)` the lattice subgroup embedded into `SL₄(K)` via the natural inclusion `A →+* K`.

Then there exists `z : SL₄(K)/Γ` such that the `D`-orbit of `z` has
compact closure but is not closed.
-/
theorem huang_shi_theorem_1_2
    (hchar : ringChar F ∈ ({3, 5, 7, 11} : Finset ℕ)) :
    ∃ z : SL(4, F⸨X⸩) ⧸ (  Matrix.SpecialLinearGroup.map
    (polyToLaurent F)).range,
      IsCompact (closure (MulAction.orbit (diagonalSubgroup (Fin 4) (F⸨X⸩)) z)) ∧
      ¬ IsClosed (MulAction.orbit (diagonalSubgroup (Fin 4) (F⸨X⸩)) z) := by
  apply conclude
  simp only [Finset.mem_insert, Finset.mem_singleton] at hchar
  omega

end FunctionFieldDiagonalOrbit

end Margulis
