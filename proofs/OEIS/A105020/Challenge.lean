/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Original proofs under the MIT license.
Adapted from Formal Conjectures for standalone verification.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Mathlib

/-!
# Consecutive odd endpoints in the antidiagonal array

The position and the value of an entry give two quadratic identities.
Subtracting them at the second endpoint determines its offset from the end
of its row. After the endpoints are fixed, the position within the row
recovers the smaller summand of a Goldbach partition.
-/

public section

namespace OeisA105020

@[expose] def triangularNumber (c : ℕ) : ℕ := Nat.choose (c + 1) 2

@[expose] def antidiagonalIndex (n : ℕ) : ℕ :=
  (Nat.sqrt (8 * n + 1) - 1) / 2

@[expose] def a (n : ℕ) : ℕ :=
  let c := antidiagonalIndex n
  let k := n - triangularNumber c
  let i := c - k
  let m := c + 1
  m^2 - i^2

private theorem tri_step (c : ℕ) :
    triangularNumber (c + 1) = triangularNumber c + (c + 1) := by
  unfold triangularNumber
  rw [Nat.choose_succ_succ' (c + 1) 1, Nat.choose_one_right, Nat.add_comm]

private theorem twice_tri (c : ℕ) : 2 * triangularNumber c = c * (c + 1) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [tri_step, Nat.mul_add, ih]
    ring

private theorem index_ge (i c : ℕ) :
    c ≤ antidiagonalIndex i ↔ triangularNumber c ≤ i := by
  have hroot : 1 ≤ Nat.sqrt (8 * i + 1) := Nat.le_sqrt'.mpr (by norm_num <;> omega)
  unfold antidiagonalIndex
  calc
    _ ↔ 2 * c + 1 ≤ Nat.sqrt (8 * i + 1) := by omega
    _ ↔ (2 * c + 1) ^ 2 ≤ 8 * i + 1 := Nat.le_sqrt'
    _ ↔ triangularNumber c ≤ i := by
      constructor <;> intro h <;> nlinarith only [h, twice_tri c]

private theorem row_iff (i c : ℕ) :
    antidiagonalIndex i = c ↔ triangularNumber c ≤ i ∧ i < triangularNumber (c + 1) := by
  have h := index_ge i c
  have h' := index_ge i (c + 1)
  omega

/-- The reverse offset in a row determines both the index and the entry. -/
private theorem cell (i c : ℕ) (hc : antidiagonalIndex i = c) :
    ∃ r : ℕ, r ≤ c ∧ i + r + 1 = triangularNumber (c + 1) ∧ a i + r ^ 2 = (c + 1) ^ 2 := by
  obtain ⟨hl, hu⟩ := (row_iff i c).mp hc
  rw [tri_step] at hu
  let r := c - (i - triangularNumber c)
  have hr : r ≤ c := Nat.sub_le _ _
  refine ⟨r, hr, ?_, ?_⟩
  · rw [tri_step]
    dsimp [r]
    omega
  · unfold a
    rw [hc]
    exact Nat.sub_add_cancel (Nat.pow_le_pow_left (show r ≤ c + 1 by omega) 2)

private theorem row_start (c : ℕ) : a (triangularNumber c) = 2 * c + 1 := by
  have hc : antidiagonalIndex (triangularNumber c) = c := by
    rw [row_iff, tri_step]
    omega
  obtain ⟨r, _, he, ha⟩ := cell _ _ hc
  rw [tri_step] at he
  have hr : r = c := by omega
  subst r
  nlinarith only [ha]

/-- The value conditions alone would allow other occurrences of the two odd numbers.
The spacing condition rules them out. -/
theorem endpoints (n i j : ℕ) (hn : 1 ≤ n)
    (hi : a i = 2 * n + 1) (hj : a j = 2 * n + 3) (he : j = i + n + 1) :
    i = triangularNumber n ∧ j = triangularNumber (n + 1) := by
  let c := antidiagonalIndex i
  let d := antidiagonalIndex j
  obtain ⟨r, hr, hir, hv⟩ := cell i c rfl
  obtain ⟨s, hs, hjs, hw⟩ := cell j d rfl
  rw [hi] at hv
  rw [hj] at hw
  have hcd : c < d := by
    have hle : c ≤ d := (index_ge j c).mpr <|
      ((index_ge i c).mp le_rfl).trans (by omega)
    by_contra! h
    have heq : d = c := by omega
    rw [heq] at hjs hw
    have hgap : s + 2 ≤ r := by omega
    nlinarith only [hv, hw, Nat.pow_le_pow_left hgap 2, Nat.zero_le s]
  -- Write the distance between row numbers as 1 + t.
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show c + 1 ≤ d from hcd)
  have hshift : r + t + 1 ≤ s := by
    by_contra! h
    have ha := Nat.mul_le_mul_right (s + r) (show s ≤ r + t by omega)
    have hb := Nat.mul_le_mul_left t (show s + r ≤ c + 1 + t + c by omega)
    have hw' := hw
    rw [ht] at hw'
    nlinarith only [hv, hw', ha, hb, Nat.zero_le c, Nat.zero_le t]
  have left : 2 * (i + r + 1) = (c + 1) * (c + 1 + 1) := by
    rw [hir, twice_tri]
  have right : 2 * (j + s + 1) = (d + 1) * (d + 1 + 1) := by
    rw [hjs, twice_tri]
  have key : (c + 1) ^ 2 + c + 2 * s = s ^ 2 + d + 1 + 2 * r := by
    nlinarith only [left, right, he, hw]
  have hsm : s = c + 1 := by
    rcases lt_trichotomy s (c + 1) with h | h | h
    · have hsq := Nat.pow_le_pow_left (show s ≤ c by omega) 2
      nlinarith only [key, hsq, hshift, ht, Nat.zero_le c, Nat.zero_le t]
    · exact h
    · have hsq := Nat.mul_le_mul_right (s + c) (show c + 2 ≤ s from h)
      nlinarith only [key, hsq, hcd, Nat.zero_le r]
  rw [hsm] at key
  have hrc : r = c := by omega
  rw [hrc] at hv hir
  have hcn : c = n := by nlinarith only [hv]
  rw [hcn, tri_step] at hir
  rw [he, tri_step]
  omega

/-- In row `n`, column `p - 1` contains the product of the two parts of
the partition of `2 * (n + 1)` with smaller part `p`. -/
private theorem entry (n k p q : ℕ) (hk : k + 1 = triangularNumber n + p)
    (hp : 1 ≤ p) (hord : p ≤ q) (hsum : p + q = 2 * (n + 1)) :
    a k = p * q := by
  have hc : antidiagonalIndex k = n := by
    rw [row_iff, tri_step]
    omega
  obtain ⟨r, _, he, ha⟩ := cell k n hc
  rw [tri_step] at he
  have h1 : n + 1 = p + r := by omega
  have h2 : q = p + 2 * r := by omega
  rw [h1] at ha
  rw [h2]
  nlinarith only [ha]

private theorem factors_prime {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : (p * q).IsSemiprime) : p.Prime ∧ q.Prime := by
  have hl := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < p from hp)
  have hr := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < q from hq)
  have he := h.2
  rw [ArithmeticFunction.cardFactors_mul (by omega : p ≠ 0) (by omega : q ≠ 0)] at he
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime,
      ← ArithmeticFunction.cardFactors_eq_one_iff_prime]
  omega

/-- A Goldbach pair gives an interior witness, with its smaller prime first. -/
private theorem from_pair (n i j p q : ℕ)
    (hi : i = triangularNumber n) (hj : j = triangularNumber (n + 1))
    (hp : p.Prime) (hq : q.Prime) (hord : p ≤ q) (hsum : p + q = 2 * (n + 1)) :
    ∃ k : ℕ, i < k ∧ k < j ∧ (a k).IsSemiprime := by
  have h2 := hp.two_le
  rw [tri_step] at hj
  refine ⟨i + p - 1, by omega, by omega, ?_⟩
  rw [entry n (i + p - 1) p q (by omega) (by omega) hord hsum]
  exact hp.mul_isAlmostPrime_two hq

theorem prime_last (n i j : ℕ) (hn : 1 ≤ n)
    (hi : a i = 2 * n + 1) (hj : a j = 2 * n + 3)
    (he : j = i + n + 1) (hp : (n + 1).Prime) :
    i < j - 1 ∧ j - 1 < j ∧ (a (j - 1)).IsSemiprime := by
  obtain ⟨h, _⟩ := endpoints n i j hn hi hj he
  refine ⟨by omega, by omega, ?_⟩
  rw [entry n (j - 1) (n + 1) (n + 1) (by omega) (by omega) le_rfl (by omega)]
  exact hp.mul_isAlmostPrime_two hp

theorem equivalence :
    (∀ (n i j : ℕ), 1 ≤ n →
      a i = 2 * n + 1 →
      a j = 2 * n + 3 →
      j = i + n + 1 →
      ∃ (k : ℕ), i < k ∧ k < j ∧ (a k).IsSemiprime) ↔
    (∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) := by
  constructor
  · intro h m hm
    let n := m - 1
    have hn : n + 1 = m := by dsimp [n]; omega
    obtain ⟨k, hl, hu, hk⟩ := h n (triangularNumber n) (triangularNumber (n + 1))
      (by omega) (row_start n) (by rw [row_start]; omega) (by rw [tri_step]; omega)
    rw [tri_step] at hu
    let p := k + 1 - triangularNumber n
    let q := 2 * m - p
    have hp : 2 ≤ p := by dsimp [p]; omega
    have hpos : k + 1 = triangularNumber n + p := by dsimp [p]; omega
    have hord : p ≤ q := by dsimp [q]; omega
    have hsum : p + q = 2 * (n + 1) := by dsimp [q]; omega
    rw [entry n k p q hpos (by omega) hord hsum] at hk
    obtain ⟨h1, h2⟩ := factors_prime hp (by omega : 2 ≤ q) hk
    exact ⟨p, q, h1, h2, by omega⟩
  · intro h n i j hn hi hj he
    obtain ⟨h1, h2⟩ := endpoints n i j hn hi hj he
    obtain ⟨p, q, hp, hq, hsum⟩ := h (n + 1) (by omega)
    rcases le_total p q with hpq | hqp
    · exact from_pair n i j p q h1 h2 hp hq hpq hsum
    · exact from_pair n i j q p h1 h2 hq hp hqp (by omega)

theorem conjecture.variants.prime_half (n i j : ℕ) (hn : 1 ≤ n)
    (hi : a i = 2 * n + 1) (hj : a j = 2 * n + 3)
    (he : j = i + n + 1) (hp : (n + 1).Prime) :
    i < j - 1 ∧ j - 1 < j ∧ (a (j - 1)).IsSemiprime :=
  prime_last n i j hn hi hj he hp

theorem conjecture.variants.iff_goldbach :
    (∀ (n i j : ℕ), 1 ≤ n →
      a i = 2 * n + 1 →
      a j = 2 * n + 3 →
      j = i + n + 1 →
      ∃ (k : ℕ),
        i < k ∧
        k < j ∧
        (a k).IsSemiprime) ↔
    (∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) :=
  equivalence

end OeisA105020
