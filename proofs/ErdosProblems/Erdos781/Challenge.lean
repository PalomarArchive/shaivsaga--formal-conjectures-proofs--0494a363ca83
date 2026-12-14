/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Original proofs under the MIT license.
Adapted from Formal Conjectures for standalone verification.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Mathlib

/-!
# Two-colour descending waves

We prove the bounds of Brown, Erdős and Freedman, *Quasi-progressions
and descending waves* (1990). For the upper bound we prepend a point
to a wave in a translated interval. This gives the stronger bound
`6 * f k ≤ k ^ 3 + 5 * k` for positive `k`. For the lower bound we use alternating
pairs of blocks of decreasing sizes.
-/

public section

namespace Erdos781

@[expose] def IsDescendingWave {k : ℕ} (x : Fin k → ℕ) : Prop :=
  StrictMono x ∧
    ∀ i j l : Fin k, (i : ℕ) + 1 = j → (j : ℕ) + 1 = l → x i + x l ≤ 2 * x j

@[expose] noncomputable def f (k : ℕ) : ℕ :=
  sInf {n | ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
    IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ}

/-- Only the first `k` entries matter. Using natural indices lets us translate
and shorten a wave without transporting its indices between finite types. -/
private def Falling (k : ℕ) (x : ℕ → ℕ) : Prop :=
  (∀ i : ℕ, i + 1 < k → x i < x (i + 1)) ∧
  (∀ i : ℕ, i + 2 < k → x i + x (i + 2) ≤ 2 * x (i + 1))

private def Forces (k n : ℕ) : Prop :=
  ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
    IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ

/-! ## An upper bound by prepending a point -/

/-- Maximum first gap in the wave we construct. -/
private def gap : ℕ → ℕ
  | 0 => 1
  | k + 1 => gap k + k

/-- Length of the interval needed for the construction. -/
private def width : ℕ → ℕ
  | 0 => 0
  | k + 1 => width k + gap (k + 1)

private theorem gap_pos (k : ℕ) : 0 < gap k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [gap]
    omega

private theorem gap_eq (k : ℕ) : 2 * gap k + k = k ^ 2 + 2 := by
  induction k with
  | zero => norm_num [gap]
  | succ k ih =>
    calc
      2 * gap (k + 1) + (k + 1) = (2 * gap k + k) + (2 * k + 1) := by
        rw [gap]
        ring
      _ = (k + 1) ^ 2 + 2 := by rw [ih]; ring

private theorem width_eq (k : ℕ) : 6 * width k = k ^ 3 + 5 * k := by
  induction k with
  | zero => norm_num [width]
  | succ k ih =>
    calc
      6 * width (k + 1) = 6 * (width k + (gap k + k)) := by rw [width, gap]
      _ = 6 * width k + 3 * (2 * gap k + k) + 3 * k := by ring
      _ = (k + 1) ^ 3 + 5 * (k + 1) := by rw [ih, gap_eq]; ring

private theorem other_colour (a b γ : Fin 2) (ha : a ≠ γ) (hb : b ≠ γ) : a = b := by
  have h₁ : a.val ≠ γ.val := fun h => ha (Fin.ext h)
  have h₂ : b.val ≠ γ.val := fun h => hb (Fin.ext h)
  apply Fin.ext
  omega

/-- Translate the old wave by `s`, then prepend a point `s - j` places
before the translated first point. -/
private def prepend (x : ℕ → ℕ) (s j : ℕ) : ℕ → ℕ
  | 0 => x 0 + j
  | i + 1 => x i + s

private theorem falling_prepend (k : ℕ) (x : ℕ → ℕ) (s j : ℕ)
    (hw : Falling (k + 1) x) (hg : 1 < k + 1 → x 1 ≤ x 0 + gap (k + 1))
    (hj : j + gap (k + 1) ≤ s) :
    Falling (k + 2) (prepend x s j) := by
  constructor
  · intro i hi
    cases i with
    | zero =>
      change x 0 + j < x 0 + s
      have := gap_pos (k + 1)
      omega
    | succ i =>
      change x i + s < x (i + 1) + s
      have := hw.1 i (by omega)
      omega
  · intro i hi
    cases i with
    | zero =>
      change x 0 + j + (x 1 + s) ≤ 2 * (x 0 + s)
      have := hg (by omega)
      omega
    | succ i =>
      change x i + s + (x (i + 2) + s) ≤ 2 * (x (i + 1) + s)
      have := hw.2 i (by omega)
      omega

set_option maxHeartbeats 600000 in
/-- In the rightmost `width (k + 1)` places, find a wave. Inspect `k + 2`
consecutive places before its first point. Either one extends the wave,
or the whole inspected interval has the other colour. -/
private theorem build_wave (k : ℕ) (c : ℕ → Fin 2) :
    ∃ x : ℕ → ℕ, Falling (k + 1) x ∧
      (∀ i : ℕ, i < k + 1 → x i < width (k + 1)) ∧
      (1 < k + 1 → x 1 ≤ x 0 + gap (k + 1)) ∧
      ∃ γ, ∀ i : ℕ, i < k + 1 → c (x i) = γ := by
  induction k generalizing c with
  | zero =>
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_, ?_, c 0, ?_⟩
    · intro i hi
      omega
    · intro i hi
      omega
    · intro i hi
      exact Nat.zero_lt_one
    · intro h
      omega
    · intro i hi
      rfl
  | succ k ih =>
    let s := gap (k + 2)
    have hs : s = gap (k + 1) + (k + 1) := by
      change gap (k + 1 + 1) = _
      rw [gap]
    have hsize : width (k + 2) = width (k + 1) + s := by
      change width (k + 1 + 1) = _
      rw [width]
    have hp := gap_pos (k + 1)
    obtain ⟨x, hw, hx, hg, γ, hc⟩ := ih (fun u => c (u + s))
    have h₀ := hx 0 (by omega)
    by_cases he : ∃ j : ℕ, j < k + 2 ∧ c (x 0 + j) = γ
    · obtain ⟨j, hj, heq⟩ := he
      refine ⟨prepend x s j, falling_prepend k x s j hw hg (by omega), ?_, ?_, γ, ?_⟩
      · intro i hi
        change prepend x s j i < width (k + 2)
        rw [hsize]
        cases i with
        | zero =>
          change x 0 + j < width (k + 1) + s
          omega
        | succ i =>
          change x i + s < width (k + 1) + s
          have := hx i (by omega)
          omega
      · intro _
        change x 0 + s ≤ x 0 + j + s
        omega
      · intro i hi
        cases i with
        | zero => exact heq
        | succ i => exact hc i (by omega)
    · refine ⟨fun i => x 0 + i, ⟨?_, ?_⟩, ?_, ?_, c (x 0 + 0), ?_⟩
      · intro i hi
        change x 0 + i < x 0 + (i + 1)
        omega
      · intro i hi
        change x 0 + i + (x 0 + (i + 2)) ≤ 2 * (x 0 + (i + 1))
        omega
      · intro i hi
        change x 0 + i < width (k + 2)
        rw [hsize]
        omega
      · intro _
        change x 0 + 1 ≤ x 0 + 0 + s
        omega
      · intro i hi
        exact other_colour _ _ γ (fun h => he ⟨i, hi, h⟩) (fun h => he ⟨0, by omega, h⟩)

private theorem upper_forces (k : ℕ) : Forces (k + 1) (width (k + 1)) := by
  intro c
  let colour : ℕ → Fin 2 := fun j => if hj : j < width (k + 1) then c ⟨j, hj⟩ else 0
  have agree (j : ℕ) (hj : j < width (k + 1)) : colour j = c ⟨j, hj⟩ := by
    simp only [colour, dif_pos hj]
  obtain ⟨x, hw, hx, _, γ, hc⟩ := build_wave k colour
  let y : Fin (k + 1) → Fin (width (k + 1)) := fun i => ⟨x i.val, hx i.val i.isLt⟩
  refine ⟨y, ⟨?_, ?_⟩, γ, ?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact hw.1 i.val (Nat.succ_lt_succ i.isLt)
  · intro i j l hij hjl
    change x i.val + x l.val ≤ 2 * x j.val
    have hil : i.val + 2 = l.val := by omega
    have h := hw.2 i.val (by rw [hil]; exact l.isLt)
    rw [hil, hij] at h
    exact h
  · intro i
    have h := hc i.val i.isLt
    rw [agree _ (hx i.val i.isLt)] at h
    exact h

/-! ## A lower bound by alternating blocks -/

/-- `paint k` begins with `k` zeros and `k` ones, then `paint (k - 1)`.
The first `k * (k + 1)` positions comprise all the nonempty blocks. -/
private def paint : ℕ → ℕ → Fin 2
  | 0, _ => 0
  | k + 1, z =>
    if z < k + 1 then 0
    else if z < k + 1 + (k + 1) then 1
    else paint k (z - (k + 1 + (k + 1)))

private theorem paint_first (k z : ℕ) (hz : z < k) : paint k z = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [paint, if_pos hz]

private theorem paint_second (k z : ℕ) (hl : k + 1 ≤ z) (hu : z < k + 1 + (k + 1)) :
    paint (k + 1) z = 1 := by
  rw [paint, if_neg (not_lt.mpr hl), if_pos hu]

private theorem paint_tail (k z : ℕ) (hz : k + 1 + (k + 1) ≤ z) :
    paint (k + 1) z = paint k (z - (k + 1 + (k + 1))) := by
  have hl : ¬ z < k + 1 := by omega
  rw [paint, if_neg hl, if_neg (not_lt.mpr hz)]

/-- Once two points are in a block of length `k`, all subsequent gaps are
strictly less than `k`. They cannot cross even `k - 1` forbidden places. -/
private theorem trapped (k b : ℕ) (x : ℕ → ℕ) (hk : 0 < k) (hw : Falling (k + 1) x)
    (hl : b ≤ x 0) (hu : x 1 < b + k)
    (hskip : ∀ i : ℕ, i ≤ k → x i < b + k + k - 1 → x i < b + k) : False := by
  have h₀ : x 0 < x 1 := hw.1 0 (by omega)
  have h : ∀ i : ℕ, i ≤ k →
      b + i ≤ x i ∧ x i < b + k ∧ (i + 1 ≤ k → x (i + 1) < x i + k) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨by omega, by omega, ?_⟩
      intro _
      change x 1 < x 0 + k
      omega
    | succ i ih =>
      intro hi
      obtain ⟨hlo, hhi, hgap⟩ := ih (by omega)
      have hg := hgap hi
      have hinc := hw.1 i (by omega)
      refine ⟨by omega, hskip _ hi (by omega), ?_⟩
      intro hj
      change x (i + 2) < x (i + 1) + k
      have hfall := hw.2 i (by omega)
      omega
  obtain ⟨hlo, hhi, _⟩ := h k le_rfl
  omega

/-- At most one point of a monochromatic wave of length `k + 2` can
lie in the first pair of blocks. -/
private theorem past_pair (k : ℕ) (x : ℕ → ℕ) (γ : Fin 2) (hw : Falling (k + 2) x)
    (hc : ∀ i : ℕ, i ≤ k + 1 → paint (k + 1) (x i) = γ) :
    k + 1 + (k + 1) ≤ x 1 := by
  by_contra! h
  by_cases hγ : γ = 0
  · have hz (i : ℕ) (hi : i ≤ k + 1) (hu : x i < k + 1 + (k + 1)) : x i < k + 1 := by
      by_contra! hl
      have ht := hc i hi
      rw [paint_second k _ hl hu, hγ] at ht
      exact (by decide : (1 : Fin 2) ≠ 0) ht
    refine trapped (k + 1) 0 x (by omega) hw (by omega) ?_ ?_
    · have := hz 1 (by omega) h
      omega
    · intro i hi hi'
      have := hz i hi (by omega)
      omega
  · have hl : k + 1 ≤ x 0 := by
      by_contra! hx
      exact hγ ((hc 0 (by omega)).symm.trans (paint_first _ _ hx))
    refine trapped (k + 1) (k + 1) x (by omega) hw hl h ?_
    intro i hi hu
    by_contra! hx
    have ht := hc i hi
    have hnear : x i - (k + 1 + (k + 1)) < k := by omega
    rw [paint_tail k _ hx, paint_first k _ hnear] at ht
    exact hγ ht.symm

set_option maxHeartbeats 600000 in
/-- Delete the first point and translate back past the first pair of blocks.
The remaining wave would contradict the same assertion for `k - 1`. -/
private theorem no_wave (k : ℕ) (x : ℕ → ℕ) (γ : Fin 2) (hw : Falling (k + 1) x)
    (hb : ∀ i : ℕ, i ≤ k → x i < k * (k + 1))
    (hc : ∀ i : ℕ, i ≤ k → paint k (x i) = γ) : False := by
  induction k generalizing x with
  | zero =>
    have := hb 0 le_rfl
    omega
  | succ k ih =>
    let b := k + 1 + (k + 1)
    have hlo : ∀ i : ℕ, i ≤ k → b ≤ x (i + 1) := by
      intro i
      induction i with
      | zero =>
        intro _
        exact past_pair k x γ hw hc
      | succ i ih' =>
        intro hi
        have hinc := hw.1 (i + 1) (by omega)
        exact le_trans (ih' (by omega)) hinc.le
    refine ih (fun i => x (i + 1) - b) ⟨?_, ?_⟩ ?_ ?_
    · intro i hi
      change x (i + 1) - b < x (i + 2) - b
      have h : x (i + 1) < x (i + 2) := hw.1 (i + 1) (by omega)
      have h₁ := hlo i (by omega)
      omega
    · intro i hi
      change x (i + 1) - b + (x (i + 3) - b) ≤ 2 * (x (i + 2) - b)
      have h : x (i + 1) + x (i + 3) ≤ 2 * x (i + 2) := hw.2 (i + 1) (by omega)
      have h₁ := hlo i (by omega)
      have h₂ : b ≤ x (i + 2) := hlo (i + 1) (by omega)
      have h₃ : b ≤ x (i + 3) := hlo (i + 2) (by omega)
      omega
    · intro i hi
      change x (i + 1) - b < k * (k + 1)
      have h := hb (i + 1) (by omega)
      have h₁ := hlo i hi
      have he : (k + 1) * (k + 1 + 1) = k * (k + 1) + b := by
        dsimp [b]
        ring
      omega
    · intro i hi
      have h := hc (i + 1) (by omega)
      rw [paint_tail k _ (hlo i hi)] at h
      exact h

private theorem lower_forces (k n : ℕ) (hn : Forces (k + 1) n) : k * (k + 1) + 1 ≤ n := by
  by_contra! h
  obtain ⟨x, hw, γ, hc⟩ := hn (fun j => paint k j.val)
  let y : ℕ → ℕ := fun i => if hi : i < k + 1 then (x ⟨i, hi⟩).val else 0
  have he (i : ℕ) (hi : i < k + 1) : y i = (x ⟨i, hi⟩).val := by
    simp only [y, dif_pos hi]
  refine no_wave k y γ ⟨?_, ?_⟩ ?_ ?_
  · intro i hi
    rw [he i (by omega), he (i + 1) hi]
    exact hw.1 (show (⟨i, by omega⟩ : Fin (k + 1)) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
  · intro i hi
    rw [he i (by omega), he (i + 1) (by omega), he (i + 2) hi]
    exact hw.2 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ rfl rfl
  · intro i hi
    rw [he i (by omega)]
    exact lt_of_lt_of_le (x ⟨i, by omega⟩).isLt (by omega)
  · intro i hi
    rw [he i (by omega)]
    exact hc ⟨i, by omega⟩

/-! ## The claimed constants -/

/-- The two constructions give these integral bounds directly. -/
theorem wave_bounds_strong (k : ℕ) (hk : 1 ≤ k) :
    k ^ 2 - k + 1 ≤ f k ∧ 6 * f k ≤ k ^ 3 + 5 * k := by
  cases k with
  | zero => omega
  | succ k =>
    let S : Set ℕ := {n | Forces (k + 1) n}
    have hN : width (k + 1) ∈ S := upper_forces k
    have hle : f (k + 1) ≤ width (k + 1) := by
      change sInf S ≤ width (k + 1)
      exact Nat.sInf_le hN
    have hmem : Forces (k + 1) (f (k + 1)) := by
      change sInf S ∈ S
      exact Nat.sInf_mem ⟨_, hN⟩
    constructor
    · have he : (k + 1) ^ 2 - (k + 1) = k * (k + 1) := Nat.sub_eq_of_eq_add (by ring)
      rw [he]
      exact lower_forces _ _ hmem
    · calc
        6 * f (k + 1) ≤ 6 * width (k + 1) := Nat.mul_le_mul_left 6 hle
        _ = (k + 1) ^ 3 + 5 * (k + 1) := width_eq (k + 1)

/-- The explicit two-colour bounds for all positive wave lengths. -/
theorem wave_bounds (k : ℕ) (hk : 1 ≤ k) :
    k ^ 2 - k + 1 ≤ f k ∧ (f k : ℚ) ≤ (k ^ 3 - 4 * k + 9) / 3 := by
  obtain ⟨hlo, hhi⟩ := wave_bounds_strong k hk
  refine ⟨hlo, ?_⟩
  have hn : 6 * (f k : ℚ) ≤ (k : ℚ) ^ 3 + 5 * (k : ℚ) := by exact_mod_cast hhi
  have h : 0 ≤ (k : ℚ) ^ 3 - 13 * (k : ℚ) + 18 := by
    rcases lt_or_ge k 3 with hsmall | hlarge
    · have hs : k = 1 ∨ k = 2 := by omega
      rcases hs with rfl | rfl <;> norm_num
    · have hq : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hlarge
      calc
        0 ≤ ((k : ℚ) - 2) * ((k : ℚ) ^ 2 + 2 * (k : ℚ) - 9) := by
          apply mul_nonneg
          · linarith only [hq]
          · nlinarith only [hq, sq_nonneg ((k : ℚ) - 3)]
        _ = (k : ℚ) ^ 3 - 13 * (k : ℚ) + 18 := by ring
  linarith only [hn, h]

theorem erdos_781.variants.brown_erdos_freedman (k : ℕ) (hk : 1 ≤ k) :
    k ^ 2 - k + 1 ≤ f k ∧ (f k : ℚ) ≤ (k ^ 3 - 4 * k + 9) / 3 :=
  wave_bounds k hk

end Erdos781
