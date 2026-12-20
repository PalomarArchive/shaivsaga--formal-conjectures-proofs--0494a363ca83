module

public import Mathlib

@[expose] public section

namespace Erdos635

open Finset

/-- No difference of size at least `t` between elements of `A` divides its larger endpoint. -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

/-!
### Upper bound

For a finite set of primes at least `t`, count how many divide each integer. On an admissible
set each prime contributes at most half its usual count, up to rounding. The second moment
over the full interval controls the error in replacing the count by its expected value.
-/

/-- The sum of the reciprocal primes remains unbounded after removing any initial interval. -/
private lemma large_primes (t : ℕ) (x : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ t ≤ p) ∧ x ≤ ∑ p ∈ P, (1 : ℝ) / p := by
  classical
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := x + ∑ p ∈ range t, (1 : ℝ) / p) ?_ ?_
  · intro p
    simp only [Pi.zero_apply, Set.indicator_apply]
    split <;> positivity
  intro s
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← sum_filter]
  rw [← sum_filter_add_sum_filter_not (s.filter Nat.Prime) (fun p => t ≤ p)]
  refine add_le_add (h _ ?_).le (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))
  · intro p hp
    exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  · intro p hp
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)

private lemma count_multiples (N p : ℕ) :
    ((Icc 1 N).filter (p ∣ ·)).card = N / p := by
  rw [← Nat.card_multiples]
  refine card_bij' (fun x _ => x - 1) (fun y _ => y + 1) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hl]⟩
  · intro y hy
    obtain ⟨hy, hd⟩ := mem_filter.mp hy
    have := mem_range.mp hy
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hd⟩
  · intro x hx
    exact Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hx).1).1
  · intro y _
    omega

/-- Translating the selected multiples by one step gives a disjoint set of multiples. -/
private lemma sparse_multiples {t N p : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (had : IsAdmissible t A) (hp : 0 < p) (ht : t ≤ p) :
    (((A.filter (p ∣ ·)).card : ℕ) : ℝ) ≤ (1 / (p : ℝ)) * N / 2 + 1 := by
  let S := A.filter (p ∣ ·)
  have hd : Disjoint S (S.image (· + p)) := by
    refine disjoint_left.mpr ?_
    intro y hy hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨hyA, hyD⟩ := mem_filter.mp hy
    exact had x (mem_filter.mp hx).1 (x + p) hyA (by omega)
      (by rwa [show x + p - x = p by omega])
  have hsub : S ∪ S.image (· + p) ⊆ (Icc 1 (N + p)).filter (p ∣ ·) := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨ha, hdv⟩ := mem_filter.mp h
      have := mem_Icc.mp (hA ha)
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hdv⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hdv⟩ := mem_filter.mp hx
      have := mem_Icc.mp (hA ha)
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), dvd_add hdv dvd_rfl⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd, card_image_of_injective _ (by intro a b h; dsimp at h; omega),
    count_multiples, Nat.add_div_right _ hp] at hcard
  have hr : (S.card : ℝ) + S.card ≤ ((N / p : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  change (S.card : ℝ) ≤ _
  rw [one_div, inv_mul_eq_div]
  linarith [Nat.cast_div_le (m := N) (n := p) (α := ℝ)]

private noncomputable def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

/-- Number of distinct prime divisors from `P`, viewed as a real number. -/
private noncomputable def weight (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, hit p n

/-- Mean of `weight P` over one full period. -/
private noncomputable def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p

private lemma sum_hit (N p : ℕ) :
    ∑ n ∈ Icc 1 N, hit p n = ((N / p : ℕ) : ℝ) := by
  rw [← count_multiples]
  exact sum_boole (p ∣ ·) _

private lemma hit_upper (N p : ℕ) :
    ∑ n ∈ Icc 1 N, hit p n ≤ (1 / (p : ℝ)) * N := by
  rw [sum_hit, one_div, inv_mul_eq_div]
  exact Nat.cast_div_le

private lemma first_moment {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    mass P * N - P.card ≤ ∑ n ∈ Icc 1 N, weight P n := by
  unfold weight
  rw [sum_comm]
  calc
    mass P * N - P.card = ∑ p ∈ P, ((1 / (p : ℝ)) * N - 1) := by
      simp [mass, sum_sub_distrib, sum_mul]
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      have hpos := (hP p hp).pos
      rw [sum_hit, one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      exact_mod_cast ((Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self (N / p))).le

private lemma sparse_sum {t N : ℕ} {P A : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ t ≤ p) (hA : A ⊆ Icc 1 N) (had : IsAdmissible t A) :
    ∑ n ∈ A, weight P n ≤ mass P * N / 2 + P.card := by
  unfold weight
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, ((1 / (p : ℝ)) * N / 2 + 1) := by
      refine sum_le_sum fun p hp => ?_
      unfold hit
      rw [sum_boole]
      exact sparse_multiples hA had (hP p hp).1.pos (hP p hp).2
    _ = _ := by simp [mass, sum_add_distrib, sum_mul, sum_div]

/-- For distinct primes the simultaneous divisibility condition has modulus their product. -/
private lemma pair_bound {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (N : ℕ) :
    ∑ n ∈ Icc 1 N, hit p n * hit q n ≤
      (1 / (p : ℝ)) * (1 / (q : ℝ)) * N + if p = q then (1 / (p : ℝ)) * N else 0 := by
  by_cases he : p = q
  · subst q
    have hh (n : ℕ) : hit p n * hit p n = hit p n := by
      unfold hit
      split <;> norm_num
    simp only [hh, ite_true]
    exact le_add_of_nonneg_of_le (by positivity) (hit_upper N p)
  · have hc := (Nat.coprime_primes hp hq).mpr he
    have hh (n : ℕ) : hit p n * hit q n = hit (p * q) n := by
      have hiff : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      unfold hit
      by_cases h : p ∣ n <;> simp [hiff, h]
    simp only [hh, ite_eq_right he, add_zero, one_div_mul_one_div, ← Nat.cast_mul]
    exact hit_upper N (p * q)

private lemma second_moment {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (weight P n) ^ 2 ≤ mass P ^ 2 * N + mass P * N := by
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Icc 1 N, hit p n * hit q n := by
      simp only [weight, sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((1 / (p : ℝ)) * (1 / (q : ℝ)) * N +
        if p = q then (1 / (p : ℝ)) * N else 0) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => pair_bound (hP p hp) (hP q hq) N
    _ = ∑ p ∈ P, ((1 / (p : ℝ)) * mass P * N + (1 / (p : ℝ)) * N) := by
      refine sum_congr rfl fun p hp => ?_
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left hp, ← sum_mul, ← mul_sum]
      rfl
    _ = _ := by
      simp only [mass, sq, sum_add_distrib, ← sum_mul]

private lemma variance {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (weight P n - mass P) ^ 2 ≤ mass P * N + 2 * mass P * P.card := by
  have hpos : 0 ≤ mass P := by unfold mass; positivity
  have h1 := mul_le_mul_of_nonneg_left (first_moment hP N)
    (show 0 ≤ 2 * mass P by positivity)
  have h2 := second_moment hP N
  have hex (n : ℕ) : (weight P n - mass P) ^ 2 =
      (weight P n) ^ 2 - 2 * mass P * weight P n + mass P ^ 2 := by ring
  simp only [hex, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel]
  linarith

/-- Completing the square bounds the deficit on any subset by the total variance. -/
private lemma deficit {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (P : Finset ℕ) (K : ℝ) :
    2 * K * (mass P * A.card - ∑ n ∈ A, weight P n) ≤
      (∑ n ∈ Icc 1 N, (weight P n - mass P) ^ 2) + K ^ 2 * N := by
  calc
    _ = ∑ n ∈ A, 2 * K * (mass P - weight P n) := by
      rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (mass P)]
    _ ≤ ∑ n ∈ A, ((weight P n - mass P) ^ 2 + K ^ 2) := by
      refine sum_le_sum fun n _ => ?_
      linarith only [sq_nonneg (weight P n - mass P + K)]
    _ ≤ ∑ n ∈ Icc 1 N, ((weight P n - mass P) ^ 2 + K ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hA (by intros; positivity)
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
        mul_comm _ (K ^ 2)]

/-- For `K = 2 / ε`, each of the four error terms is at most `H * n`. -/
private lemma density_estimate {H K ε a w v n m : ℝ}
    (hK : 0 < K) (hε : K * ε = 2) (hH : K ^ 2 + K ≤ H) (hm : 0 ≤ m) (hn : 2 * m ≤ n)
    (hs : w ≤ H * n / 2 + m) (hv : v ≤ H * n + 2 * H * m)
    (hd : 2 * K * (H * a - w) ≤ v + K ^ 2 * n) :
    a ≤ (1 / 2 + ε) * n := by
  have hKH : K ≤ H := by linarith [sq_nonneg K]
  have hHpos := hK.trans_le hKH
  have hnpos : 0 ≤ n := by linarith
  have h1 : 2 * K * m ≤ H * n := by
    linarith only [mul_le_mul_of_nonneg_right hKH hm, mul_le_mul_of_nonneg_left hn hHpos.le]
  have h2 : 2 * H * m ≤ H * n := by linarith only [mul_le_mul_of_nonneg_left hn hHpos.le]
  have h3 : K ^ 2 * n ≤ H * n :=
    mul_le_mul_of_nonneg_right (by linarith) hnpos
  apply le_of_mul_le_mul_left _ (show 0 < 2 * K * H by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs hK.le, hv, hd, h1, h2, h3,
    congrArg (fun x => x * H * n) hε]

theorem erdos_635.parts.ii : ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsAdmissible t A →
        (A.card : ℝ) ≤ (1 / 2 + ε) * N := by
  intro t _ ε hε
  let K := 2 / ε
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨P, hP, hH⟩ := large_primes t (K ^ 2 + K)
  refine ⟨2 * P.card, ?_⟩
  intro N hN A hA had
  exact density_estimate hK (div_mul_cancel₀ _ hε.ne') (show K ^ 2 + K ≤ mass P from hH)
    (Nat.cast_nonneg P.card) (by exact_mod_cast hN) (sparse_sum hP hA had)
    (variance (fun p hp => (hP p hp).1) N) (deficit hA P K)

/-!
### Logarithmic lower bound

Use all odd numbers together with the powers of two having odd exponent. A forbidden
difference would divide both endpoints. If either endpoint is a power of two, the difference
must be even, and two distinct chosen powers are too far apart for this to happen.
-/

private lemma even_divisor {d k : ℕ} (hd : 2 ≤ d) (h : d ∣ 2 ^ k) : 2 ∣ d := by
  obtain ⟨r, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases r with
  | zero => simp at hd
  | succ r => exact dvd_pow_self 2 (by omega)

private def extra (i : ℕ) : ℕ := 2 ^ (2 * i + 1)

private lemma extra_even (i : ℕ) : 2 ∣ extra i := by
  exact dvd_pow_self 2 (by omega : 2 * i + 1 ≠ 0)

private lemma extra_mono : StrictMono extra := by
  intro i j hij
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 2 * i + 1 < 2 * j + 1)

private lemma construction_admissible (m k : ℕ) :
    IsAdmissible 2 ((range m).image (fun i => 2 * i + 1) ∪ (range k).image extra) := by
  intro a ha b hb hd hdb
  have hda : b - a ∣ a := (Nat.dvd_sub_iff_right (by omega : a ≤ b) hdb).mp dvd_rfl
  simp only [mem_union, mem_image] at ha hb
  rcases ha with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rcases hb with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
  · have h := dvd_trans (by omega : 2 ∣ 2 * j + 1 - (2 * i + 1)) hdb
    omega
  · have h := dvd_trans (even_divisor hd (show _ ∣ 2 ^ (2 * j + 1) from hdb)) hda
    omega
  · have h := dvd_trans (even_divisor hd (show _ ∣ 2 ^ (2 * i + 1) from hda)) hdb
    omega
  · have hij : i < j := extra_mono.lt_iff_lt.mp (by omega)
    have hgap : extra i * 2 < extra j := by
      unfold extra
      rw [← pow_succ]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hle := Nat.le_of_dvd (show 0 < extra i by unfold extra; positivity) hda
    omega

private lemma log_count {N : ℕ} (hN : 2 ≤ N) :
    (1 / 4 : ℝ) * Real.log N ≤ (((Nat.log 2 N + 1) / 2 : ℕ) : ℝ) := by
  have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hpos : 1 ≤ Nat.log 2 N := by
    by_contra! h
    rw [show Nat.log 2 N = 0 by omega] at hpow
    norm_num at hpow
    omega
  have hl := Real.log_le_log (show (0 : ℝ) < N by positivity)
    (show (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) by exact_mod_cast hpow.le)
  rw [Real.log_pow] at hl
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcount : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * (((Nat.log 2 N + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Nat.log 2 N + 1 ≤ 4 * ((Nat.log 2 N + 1) / 2))
  linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N + 1))]

theorem erdos_635.variants.logarithmic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
        (N : ℝ) / 2 + c * Real.log N ≤ A.card := by
  refine ⟨1 / 4, by norm_num, 2, ?_⟩
  intro N hN
  let m := (N + 1) / 2
  let k := (Nat.log 2 N + 1) / 2
  let O := (range m).image (fun i => 2 * i + 1)
  let E := (range k).image extra
  refine ⟨O ∪ E, ?_, construction_admissible m k, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with ho | he
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ho
      have := mem_range.mp hi
      exact mem_Icc.mpr (by dsimp [m] at *; omega)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have := mem_range.mp hi
      refine mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by decide), ?_⟩
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold k at this; omega :
        2 * i + 1 ≤ Nat.log 2 N)).trans (Nat.pow_log_le_self 2 (by omega))
  · have hd : Disjoint O E := by
      refine disjoint_left.mpr ?_
      intro x ho he
      obtain ⟨i, -, rfl⟩ := mem_image.mp ho
      obtain ⟨j, -, hj⟩ := mem_image.mp he
      have := extra_even j
      omega
    have ho : O.card = m := by
      unfold O
      rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega), card_range]
    have he : E.card = k := by
      unfold E
      rw [card_image_of_injective _ extra_mono.injective, card_range]
    rw [card_union_of_disjoint hd, ho, he, Nat.cast_add]
    refine add_le_add ?_ (log_count hN)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by unfold m; omega : N ≤ m * 2)

end Erdos635
