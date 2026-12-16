module
/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/

public import Mathlib

@[expose] public section

namespace TightClosure

/-- Frobenius bracket power $I^{[p^e]}$, spanned inside `R` by `{a ^ (p ^ e) | a ∈ I}`. -/
def frobeniusBracketPower {R : Type*} [CommRing R] (p : ℕ) (I : Ideal R) (e : ℕ) : Ideal R :=
  Ideal.span ((fun a : R => a ^ (p ^ e)) '' (I : Set R))

/-- Complement $R^\circ$ of the union of all minimal prime ideals of `R`. -/
def nonMinimalPrimeMultipliers (R : Type*) [CommRing R] : Set R :=
  {c : R | ∀ P ∈ minimalPrimes R, c ∉ P}

/-- Tight-closure membership $x \in I^*$ for an ideal `I` in characteristic `p`: there exists
$c \in R^\circ$ such that $c x^{p^e} \in I^{[p^e]}$ for all sufficiently large $e$. -/
def InTightClosure {R : Type*} [CommRing R] (p : ℕ) (I : Ideal R) (x : R) : Prop :=
  ∃ c ∈ nonMinimalPrimeMultipliers R,
    ∀ᶠ e : ℕ in Filter.atTop, c * x ^ (p ^ e) ∈ frobeniusBracketPower p I e

section
variable {R : Type*} [CommRing R] {p : ℕ}

private lemma multiplier_iff [IsDomain R] {c : R} :
    c ∈ nonMinimalPrimeMultipliers R ↔ c ≠ 0 := by
  simp [nonMinimalPrimeMultipliers, IsDomain.minimalPrimes_eq_singleton_bot]

private def tightIdeal [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : Ideal R) :
    Ideal R where
  carrier := {x | InTightClosure p I x}
  zero_mem' := by
    refine ⟨1, multiplier_iff.mpr one_ne_zero, Filter.Eventually.of_forall fun e => ?_⟩
    rw [zero_pow (expChar_pow_pos R p e).ne', mul_zero]
    exact Ideal.zero_mem _
  add_mem' := by
    rintro x y ⟨c, hc, hcx⟩ ⟨d, hd, hdy⟩
    refine ⟨c * d, multiplier_iff.mpr (mul_ne_zero (multiplier_iff.mp hc)
      (multiplier_iff.mp hd)), ?_⟩
    filter_upwards [hcx, hdy] with e hx hy
    rw [add_pow_char_pow, mul_add, mul_assoc, mul_left_comm c d, mul_assoc]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hy)
  smul_mem' := by
    rintro a x ⟨c, hc, hcx⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hcx] with e hx
    rw [smul_eq_mul, mul_pow, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

private lemma clear_denominator [IsDomain R] [Fact p.Prime] [CharP R p]
    (I : Ideal R) (S : Submonoid R) (x : R) :
    algebraMap R (Localization S) x ∈
      Ideal.span (algebraMap R (Localization S) '' {a : R | InTightClosure p I a}) ↔
    ∃ s ∈ S, InTightClosure p I (s * x) :=
  IsLocalization.algebraMap_mem_map_algebraMap_iff S (Localization S) (tightIdeal p I) x

private lemma map_bracket_le {A : Type*} [CommRing A] (f : R →+* A)
    (p : ℕ) (I : Ideal R) (e : ℕ) :
    (frobeniusBracketPower p I e).map f ≤ frobeniusBracketPower p (I.map f) e := by
  refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact Ideal.subset_span ⟨f a, Ideal.mem_map_of_mem f ha, (map_pow f a _).symm⟩

private lemma generic_of_denominators [IsDomain R] (I : Ideal R) (S : Submonoid R)
    (hS : (0 : R) ∉ S) (x c : R) (hc : c ≠ 0)
    (h : ∀ᶠ e : ℕ in Filter.atTop, ∃ s ∈ S,
      s * (c * x ^ (p ^ e)) ∈ frobeniusBracketPower p I e) :
    InTightClosure p (I.map (algebraMap R (Localization S))) (algebraMap R (Localization S) x) := by
  have hs := le_nonZeroDivisors_of_noZeroDivisors hS
  let := IsLocalization.isDomain_localization hs
  let f := algebraMap R (Localization S)
  refine ⟨f c, multiplier_iff.mpr ((map_ne_zero_iff f
    (IsLocalization.injective (Localization S) hs)).mpr hc), ?_⟩
  filter_upwards [h] with e he
  change f c * (f x) ^ (p ^ e) ∈ _
  rw [← map_pow, ← map_mul]
  exact map_bracket_le f p I e
    ((IsLocalization.algebraMap_mem_map_algebraMap_iff S (Localization S) _ _).mpr he)

private lemma bracket_triple [Fact p.Prime] [CharP R p] (x y z : R) (n e : ℕ) :
    frobeniusBracketPower p (Ideal.span {x ^ n, y ^ n, z ^ n}) e =
      Ideal.span {x ^ (n * p ^ e), y ^ (n * p ^ e), z ^ (n * p ^ e)} := by
  change Ideal.map (iterateFrobenius R p e) (Ideal.span _) = _
  simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, iterateFrobenius_def, pow_mul]

end

section Quartic

variable {A : Type*} [CommRing A] [CharP A 2]

-- Give t weight three and z weight one. The two directions of the quartic
-- relation decrease this weight when used at the indicated exponents.
private lemma reduce_monomial [Algebra (ZMod 2) A] (V : Submodule (ZMod 2) A)
    (x y z t : A) (e : ℕ) (q : ℕ) (hq : q = 2 ^ e)
    (hx : x ^ (4 * q) = 0) (hy : y ^ (4 * q) = 0) (hz : z ^ (4 * q) = 0)
    (hg : t * x ^ 2 * y ^ 2 = z ^ 4 + x * y * z ^ 2 + x ^ 3 * z + y ^ 3 * z)
    (hb : ∀ i j k n : ℕ, i < 4 * q → j < 4 * q → k < 4 → n < q →
      x ^ i * y ^ j * z ^ k * t ^ n ∈ V)
    (i j k n : ℕ) (hd : 6 * q + 2 ≤ i + j + k) :
    x ^ i * y ^ j * z ^ k * t ^ n ∈ V := by
  induction w : 3 * n + k using Nat.strong_induction_on generalizing i j k n with
  | h w ih =>
    by_cases hi : 4 * q ≤ i
    · rw [pow_eq_zero_of_le hi hx, zero_mul, zero_mul, zero_mul]
      exact V.zero_mem
    by_cases hj : 4 * q ≤ j
    · rw [pow_eq_zero_of_le hj hy, mul_zero, zero_mul, zero_mul]
      exact V.zero_mem
    by_cases hk : 4 ≤ k
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      have eq : x ^ i * y ^ j * z ^ (4 + r) * t ^ n =
          x ^ (i+2) * y ^ (j+2) * z ^ r * t ^ (n+1) -
          x ^ (i+1) * y ^ (j+1) * z ^ (r+2) * t ^ n -
          x ^ (i+3) * y ^ j * z ^ (r+1) * t ^ n -
          x ^ i * y ^ (j+3) * z ^ (r+1) * t ^ n := by
        rw [pow_add]
        linear_combination -(x ^ i * y ^ j * z ^ r * t ^ n) * hg
      rw [eq]
      exact V.sub_mem (V.sub_mem (V.sub_mem
        (ih _ (by omega) (i+2) (j+2) r (n+1) (by omega) rfl)
        (ih _ (by omega) (i+1) (j+1) (r+2) n (by omega) rfl))
        (ih _ (by omega) (i+3) j (r+1) n (by omega) rfl))
        (ih _ (by omega) i (j+3) (r+1) n (by omega) rfl)
    by_cases hn : n < q
    · exact hb i j k n (by omega) (by omega) (by omega) hn
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * q ≤ i by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * q ≤ j by omega)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ n by omega)
    have hq' := congrArg (fun u => u ^ q) hg
    simp only [hq, add_pow_char_pow, mul_pow, ← pow_mul] at hq'
    rw [← hq, hz, zero_add] at hq'
    have eq : x ^ (2*q+a) * y ^ (2*q+b) * z ^ k * t ^ (q+m) =
        x ^ (a+q) * y ^ (b+q) * z ^ (k+2*q) * t ^ m +
        x ^ (a+3*q) * y ^ b * z ^ (k+q) * t ^ m +
        x ^ a * y ^ (b+3*q) * z ^ (k+q) * t ^ m := by
      linear_combination (x ^ a * y ^ b * z ^ k * t ^ m) * hq'
    rw [eq]
    exact V.add_mem (V.add_mem
      (ih _ (by omega) (a+q) (b+q) (k+2*q) m (by omega) rfl)
      (ih _ (by omega) (a+3*q) b (k+q) m (by omega) rfl))
      (ih _ (by omega) a (b+3*q) (k+q) m (by omega) rfl)

end Quartic

private lemma parameter_collision {A : Type*} [CommRing A] [CharP A 2]
    (x y z t : A) (e : ℕ) (q : ℕ) (hq : q = 2 ^ e)
    (hx : x ^ (4 * q) = 0) (hy : y ^ (4 * q) = 0) (hz : z ^ (4 * q) = 0)
    (hg : t * x ^ 2 * y ^ 2 = z ^ 4 + x * y * z ^ 2 + x ^ 3 * z + y ^ 3 * z) :
    ∃ m n : ℕ, m ≠ n ∧ (t ^ m - t ^ n) * (x * y * (y ^ 3 * z ^ 3) ^ q) = 0 := by
  let := ZMod.algebra A 2
  let mon : Fin (4*q) × Fin (4*q) × Fin 4 × Fin q → A :=
    fun ⟨i,j,k,n⟩ => x ^ (i : ℕ) * y ^ (j : ℕ) * z ^ (k : ℕ) * t ^ (n : ℕ)
  let V := Submodule.span (ZMod 2) (Set.range mon)
  have hV : Module.Finite (ZMod 2) V :=
    Module.Finite.span_of_finite _ (Set.finite_range mon)
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have hmem (n : ℕ) : t ^ n * (x * y * (y ^ 3 * z ^ 3) ^ q) ∈ V := by
    rw [show t ^ n * (x * y * (y ^ 3 * z ^ 3) ^ q) =
        x ^ 1 * y ^ (1+3*q) * z ^ (3*q) * t ^ n by ring]
    refine reduce_monomial V x y z t e q hq hx hy hz hg ?_ _ _ _ _ (by omega)
    intro i j k l hi hj hk hl
    exact Submodule.subset_span ⟨(⟨i,hi⟩, ⟨j,hj⟩, ⟨k,hk⟩, ⟨l,hl⟩), rfl⟩
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨_, hmem n⟩ : V))
  exact ⟨m, n, hne, by rw [sub_mul, sub_eq_zero]; exact congrArg Subtype.val heq⟩

private lemma quartic_generic {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    (x y z t : R) (S : Submonoid R) (hS : (0 : R) ∉ S)
    (hxy : x * y ≠ 0)
    (ht : ∀ m n : ℕ, m ≠ n → t ^ m - t ^ n ∈ S)
    (hg : t * x ^ 2 * y ^ 2 = z ^ 4 + x * y * z ^ 2 + x ^ 3 * z + y ^ 3 * z) :
    InTightClosure 2 ((Ideal.span {x ^ 4, y ^ 4, z ^ 4}).map (algebraMap R (Localization S)))
      (algebraMap R (Localization S) (y ^ 3 * z ^ 3)) := by
  apply generic_of_denominators _ S hS _ (x * y) hxy
  refine Filter.Eventually.of_forall fun e => ?_
  rw [bracket_triple]
  let q := 2 ^ e
  let J := Ideal.span {x ^ (4*q), y ^ (4*q), z ^ (4*q)}
  change ∃ s ∈ S, s * (x * y * (y ^ 3 * z ^ 3) ^ q) ∈ J
  by_cases hJ : J = ⊤
  · exact ⟨1, S.one_mem, by rw [hJ]; exact Submodule.mem_top⟩
  have := Ideal.Quotient.nontrivial_iff.mpr hJ
  let f := Ideal.Quotient.mk J
  have : CharP (R ⧸ J) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast f, CharP.cast_eq_zero R 2, map_zero])
  obtain ⟨m, n, hne, heq⟩ := parameter_collision (f x) (f y) (f z) (f t) e q rfl
    (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
    (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
    (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
    (by simpa only [map_pow, map_mul, map_add] using congrArg f hg)
  refine ⟨_, ht m n hne, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  simpa only [map_pow, map_mul, map_sub] using heq

noncomputable section

open MvPolynomial
open scoped Polynomial nonZeroDivisors

private abbrev F := ZMod 2
private abbrev P := MvPolynomial (Fin 4) F
local notation "𝕩" => (X (0 : Fin 4) : P)
local notation "𝕪" => (X (1 : Fin 4) : P)
local notation "𝕫" => (X (2 : Fin 4) : P)
local notation "𝕥" => (X (3 : Fin 4) : P)

private def part : P := 𝕫 ^ 4 + 𝕩 * 𝕪 * 𝕫 ^ 2 + 𝕩 ^ 3 * 𝕫 + 𝕪 ^ 3 * 𝕫
private def g : P := 𝕩 ^ 2 * 𝕪 ^ 2 * 𝕥 + part
private abbrev G : Ideal P := Ideal.span {g}
private abbrev B := P ⧸ G
private abbrev π₀ := Ideal.Quotient.mk G

private def freeT (a : P) : Prop := (3 : Fin 4) ∉ a.vars

private lemma free_mul {a b : P} (ha : freeT a) (hb : freeT b) : freeT (a*b) :=
  fun h => (Finset.mem_union.mp (vars_mul a b h)).elim ha hb

private lemma free_add {a b : P} (ha : freeT a) (hb : freeT b) : freeT (a+b) :=
  fun h => (Finset.mem_union.mp (vars_add_subset a b h)).elim ha hb

private lemma free_pow {a : P} (n : ℕ) (ha : freeT a) : freeT (a^n) :=
  fun h => ha (vars_pow a n h)

private lemma no_t_part : freeT part := by
  have hx : freeT 𝕩 := by simp [freeT]
  have hy : freeT 𝕪 := by simp [freeT]
  have hz : freeT 𝕫 := by simp [freeT]
  exact free_add (free_add (free_add (free_pow 4 hz)
    (free_mul (free_mul hx hy) (free_pow 2 hz))) (free_mul (free_pow 3 hx) hz))
    (free_mul (free_pow 3 hy) hz)

private lemma g_prime : Prime g := by
  have aux (i : Fin 4) (hi : i ≠ 2) : IsRelPrime (X i) part := by
    apply (X_prime (i := i)).irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have h' := map_dvd (eval (fun j => if j = (2 : Fin 4) then (1 : F) else 0)) h
    simp [hi, part] at h'
  apply Irreducible.prime
  apply irreducible_mul_X_add
  · exact mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _))
  · exact free_mul (free_pow 2 (by simp [freeT])) (free_pow 2 (by simp [freeT]))
  · exact no_t_part
  · exact (aux 0 (by decide)).pow_left.mul_left (aux 1 (by decide)).pow_left

private instance primeG : G.IsPrime := (Ideal.span_singleton_prime g_prime.ne_zero).mpr g_prime

private instance charB : CharP B 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
  rw [← map_natCast π₀, CharP.cast_eq_zero P 2, map_zero])

private lemma g_zero : π₀ g = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private lemma xy_ne : π₀ 𝕩 * π₀ 𝕪 ≠ 0 := by
  rw [← map_mul]
  intro h
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h' := map_dvd (eval (fun j : Fin 4 => if j.val < 2 then (1 : F) else 0)) hd
  norm_num [g, part] at h'

private def params : Submonoid B :=
  (F[X])⁰.map (Polynomial.aeval (π₀ 𝕥)).toMonoidHom

private lemma params_nonzero : (0 : B) ∉ params := by
  let f : P →ₐ[F] F[X] := aeval fun j => if j = 3 then Polynomial.X else 0
  have hker : G ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [g, part, f]
  let ψ := Ideal.Quotient.liftₐ G f (fun _ ha => hker ha)
  have ht : ψ (π₀ 𝕥) = Polynomial.X := by
    change f 𝕥 = _
    simp [f]
  rintro ⟨u, hu, h⟩
  change Polynomial.aeval (π₀ 𝕥) u = 0 at h
  have he := congrArg ψ h
  rw [← Polynomial.aeval_algHom_apply, ht, Polynomial.aeval_X_left_apply, map_zero] at he
  exact nonZeroDivisors.ne_zero hu he

private def testIdeal : Ideal B := Ideal.span {π₀ 𝕩 ^ 4, π₀ 𝕪 ^ 4, π₀ 𝕫 ^ 4}
private def w : P := 𝕪 ^ 3 * 𝕫 ^ 3

private lemma generic_mem :
    InTightClosure 2 (testIdeal.map (algebraMap B (Localization params)))
      (algebraMap B (Localization params) (π₀ w)) := by
  unfold w
  rw [map_mul, map_pow, map_pow]
  refine quartic_generic _ _ _ (π₀ 𝕥) params params_nonzero xy_ne ?_ ?_
  · intro m n h
    refine ⟨Polynomial.X ^ m - Polynomial.X ^ n, mem_nonZeroDivisors_of_ne_zero ?_, ?_⟩
    · intro he
      exact h (by simpa using congrArg Polynomial.natDegree (sub_eq_zero.mp he))
    · change Polynomial.aeval (π₀ 𝕥) (_ - _ : F[X]) = _
      simp
  · have hg := g_zero
    simp only [g, part, map_add, map_mul, map_pow, CharTwo.add_eq_zero] at hg
    rw [← hg]
    ring

private abbrev E := Fin 4 →₀ ℕ

-- Take the coefficient of each monomial of the form X^(v + 2d).
private def extract (v : E) (a : P) : P :=
  .ofCoeff (Finsupp.comapDomain (fun d : E => v + (d + d)) (AddMonoidAlgebra.coeff a) (by
    intro d _ e _ h
    have he := add_left_cancel h
    ext i
    have hh := DFunLike.congr_fun he i
    simp only [Finsupp.add_apply] at hh
    omega))

private lemma coeff_extract (v d : E) (a : P) :
    (extract v a).coeff d = a.coeff (v + (d+d)) := rfl

private lemma extract_add (v : E) (a b : P) :
    extract v (a+b) = extract v a + extract v b := by
  ext
  simp [coeff_extract]

private lemma extract_sq (v : E) (hv : ∀ i, v i < 2) (a b : P) :
    extract v (a * b ^ 2) = extract v a * b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_pow_char _ _ 2, mul_add, extract_add, hp, hq, mul_add]
  | monomial m r =>
    have hr : r * r = r := by revert r; decide
    rw [sq, monomial_mul_monomial, hr]
    ext d
    rw [coeff_extract, coeff_mul_monomial', coeff_mul_monomial', coeff_extract]
    have iff : m + m ≤ v + (d+d) ↔ m ≤ d := by
      constructor <;> intro h i <;> specialize h i <;>
        simp only [Finsupp.add_apply] at * <;> have := hv i <;> omega
    simp only [iff]
    split_ifs with h
    · have hd : v + (d+d) - (m+m) = v + (d-m + (d-m)) := by
        ext i
        simp only [Finsupp.add_apply, Finsupp.tsub_apply]
        have := h i
        omega
      rw [hd]
    · rfl

private def box (q : ℕ) : Ideal P :=
  Ideal.span {g, 𝕩 ^ (4*q), 𝕪 ^ (4*q), 𝕫 ^ (4*q)}

private lemma box_iff (e : ℕ) (a : P) :
    a ∈ box (2 ^ e) ↔ π₀ a ∈ frobeniusBracketPower 2 testIdeal e := by
  let J := Ideal.span {𝕩 ^ (4 * 2 ^ e), 𝕪 ^ (4 * 2 ^ e), 𝕫 ^ (4 * 2 ^ e)}
  have hm : frobeniusBracketPower 2 testIdeal e = J.map π₀ := by
    simp only [testIdeal, bracket_triple, J, Ideal.map_span, Set.image_insert_eq,
      Set.image_singleton, map_pow]
  rw [hm, ← Ideal.mem_comap, Ideal.comap_map_of_surjective π₀ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm, box, Ideal.span_insert]

private def good (a c : P) : Prop :=
  ∀ᶠ e : ℕ in Filter.atTop, c * a ^ (2 ^ e) ∈ box (2 ^ e)

private lemma good_mul {a c : P} (hc : good a c) (b : P) : good a (b*c) := by
  filter_upwards [hc] with e he
  rw [mul_assoc]
  exact Ideal.mul_mem_left _ _ he

-- After multiplication by g the old g-term is divisible by g².
-- Extracting a parity class therefore preserves the containment one step down.
private lemma good_extract {a c : P} (hc : good a c) (v : E)
    (hv : ∀ i, v i < 2) : good a (extract v (g*c)) := by
  filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hc] with e he
  change c * a ^ (2 ^ (e+1)) ∈ box (2 ^ (e+1)) at he
  rw [box, pow_succ, ← mul_assoc, pow_mul a, pow_mul 𝕩, pow_mul 𝕪, pow_mul 𝕫] at he
  obtain ⟨r, b, hb, heq⟩ := Ideal.mem_span_insert.mp he
  obtain ⟨u, d, hd, rfl⟩ := Ideal.mem_span_insert.mp hb
  obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp hd
  rw [← extract_sq v hv, mul_assoc, heq, mul_add, mul_add, mul_add,
    show g * (r * g) = r * g ^ 2 by ring, ← mul_assoc g u, ← mul_assoc g s, ← mul_assoc g t]
  simp only [extract_add, extract_sq v hv]
  refine Ideal.mem_span_insert.mpr ⟨_, _, ?_, rfl⟩
  exact Ideal.mem_span_insert.mpr ⟨_, _, Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩, rfl⟩

private lemma clear_t (c : P) : ∃ n : ℕ, ∃ d : P, freeT d ∧
    π₀ d = (π₀ 𝕩 * π₀ 𝕪) ^ (2*n) * π₀ c := by
  have hf : freeT (𝕩 * 𝕪) := free_mul (by simp [freeT]) (by simp [freeT])
  induction c using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp [freeT], by simp⟩
  | add p q hp hq =>
    obtain ⟨i, u, hu, hi⟩ := hp
    obtain ⟨j, v, hv, hj⟩ := hq
    exact ⟨i+j, (𝕩 * 𝕪)^(2*j)*u + (𝕩 * 𝕪)^(2*i)*v,
      free_add (free_mul (free_pow _ hf) hu) (free_mul (free_pow _ hf) hv),
      by rw [map_add, map_add, map_mul, map_mul, hi, hj, map_pow, map_pow, map_mul]; ring⟩
  | mul_X p i hp =>
    obtain ⟨n, d, hd, he⟩ := hp
    by_cases hi : i = 3
    · subst i
      have hg : (π₀ 𝕩 * π₀ 𝕪) ^ 2 * π₀ 𝕥 = π₀ part := by
        simpa only [g, map_add, map_mul, map_pow, CharTwo.add_eq_zero, mul_pow] using g_zero
      exact ⟨n+1, d * part, free_mul hd no_t_part,
        by rw [map_mul, he, ← hg, map_mul]; ring⟩
    · exact ⟨n, d * X i, free_mul hd (by simp [freeT, Ne.symm hi]),
        by rw [map_mul, he, map_mul, mul_assoc]⟩

-- With no t in d, selecting odd t exponents isolates the t*x²*y² term.
private lemma extract_free {a d : P} (hd : freeT d) (hc : good a ((𝕩*𝕪)^2 * d))
    (v : E) (hv : ∀ i, v i < 2) (ht : v 3 = 0) :
    good a ((𝕩*𝕪)^2 * extract v d) := by
  let u : E := Finsupp.single 3 1 + v
  have hu (i) : u i < 2 := by
    by_cases hi : i = 3
    · simp [u, hi, ht]
    · simpa [u, Finsupp.single_eq_of_ne hi] using hv i
  have h := good_extract hc u hu
  have h₁ : extract u (𝕥 * d) = extract v d := by
    ext m
    rw [coeff_extract, coeff_extract, show u = _ from rfl, add_assoc, coeff_X_mul]
  have h₂ : extract u (part * ((𝕩*𝕪)^2 * d)) = 0 := by
    have hf := free_mul no_t_part (free_mul (free_pow 2
      (show freeT (𝕩 * 𝕪) from free_mul (by simp [freeT]) (by simp [freeT]))) hd)
    apply MvPolynomial.eq_zero_iff.mpr
    intro m
    rw [coeff_extract]
    by_contra hm
    have hh := mem_support_notMem_vars_zero (mem_support_iff.mpr hm) hf
    simp [u] at hh
  rw [g, add_mul, extract_add, h₂, add_zero, show 𝕩 ^ 2 * 𝕪 ^ 2 * 𝕥 * ((𝕩*𝕪)^2 * d) =
    (𝕥*d) * ((𝕩*𝕪)^2)^2 by ring, extract_sq u hu, h₁, mul_comm] at h
  exact h

private lemma reduce_multiplier {a d : P} (hd : freeT d) (hne : d ≠ 0)
    (hc : good a ((𝕩*𝕪)^2 * d)) (N : ℕ) (hN : ∀ i, degreeOf i d ≤ N) :
    good a ((𝕩*𝕪)^2) := by
  induction N generalizing d with
  | zero =>
    have hh : d.vars = ∅ := by
      ext i
      simp only [mem_vars_iff_degreeOf_ne_zero, Nat.eq_zero_of_le_zero (hN i)]
      simp
    have he := vars_eq_empty_iff_eq_C.mp hh
    have hr : d.coeff 0 = 1 := by
      have ho : d.coeff 0 ≠ 0 := fun h => hne (by rw [he, h, map_zero])
      exact (show ∀ r : F, r ≠ 0 → r = 1 by decide) _ ho
    rw [hr, map_one] at he
    rwa [he, mul_one] at hc
  | succ N ih =>
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hne
    let v := m.mapRange (· % 2) rfl
    let b := m.mapRange (· / 2) rfl
    have hv (i) : v i < 2 := Nat.mod_lt _ (by decide)
    have hb : v + (b + b) = m := by
      ext i
      simp only [v, b, Finsupp.add_apply, Finsupp.mapRange_apply]
      omega
    have ht : v 3 = 0 := by
      simp [v, mem_support_notMem_vars_zero (mem_support_iff.mpr hm) hd]
    have hsub (r : E) (hr : r ∈ (extract v d).support) : v + (r+r) ∈ d.support :=
      by rw [mem_support_iff, ← coeff_extract]; exact mem_support_iff.mp hr
    refine ih ?_ ?_ (extract_free hd hc v hv ht) ?_
    · intro h
      obtain ⟨r, hr, hh⟩ := (mem_vars_iff_mem_support _).mp h
      have h₁ := mem_support_notMem_vars_zero (hsub r hr) hd
      simp only [Finsupp.add_apply] at h₁
      exact Finsupp.mem_support_iff.mp hh (by omega)
    · intro h
      have h₁ := coeff_extract v b d
      simp [hb, h] at h₁
      exact hm h₁.symm
    · intro i
      apply degreeOf_le_iff.mpr
      intro r hr
      have h₁ := degreeOf_le_iff.mp (hN i) _ (hsub r hr)
      simp only [Finsupp.add_apply] at h₁
      omega

private def parity (i j k : ℕ) : E :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

private lemma descend_xy {a : P} (hc : good a ((𝕩 * 𝕪) ^ 2)) : good a (𝕩 * 𝕪) := by
  have H : extract (parity 1 0 1) (g * (𝕩 * 𝕪) ^ 2) = 𝕩 ^ 2 * 𝕪 ∧
      extract (parity 1 1 1) (g * (𝕩 ^ 2 * 𝕪)) = 𝕩 ^ 2 ∧
      extract (parity 0 1 1) (g * 𝕩 ^ 2) = 𝕩 * 𝕪 := by
    refine ⟨?_, ?_, ?_⟩ <;> ext d <;>
      simp only [g, part, add_mul, coeff_extract, X,
        monomial_mul_monomial, monomial_pow, coeff_monomial, one_pow, one_mul] <;>
      simp [Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply, parity] <;>
      split_ifs <;> first | rfl | omega
  obtain ⟨h₁, h₂, h₃⟩ := H
  rw [← h₃]
  apply good_extract _ _ (by simp [Fin.forall_fin_succ, parity, Finsupp.single_apply])
  rw [← h₂]
  apply good_extract _ _ (by simp [Fin.forall_fin_succ, parity, Finsupp.single_apply])
  rw [← h₁]
  exact good_extract hc _ (by simp [Fin.forall_fin_succ, parity, Finsupp.single_apply])

private lemma test_xy {a : P} (ha : InTightClosure 2 testIdeal (π₀ a)) :
    good a (𝕩*𝕪) := by
  obtain ⟨c, hc, he⟩ := ha
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨n, d, hd, hd'⟩ := clear_t u
  have hne : d ≠ 0 := by
    intro h
    exact (mul_ne_zero (pow_ne_zero _ xy_ne) (multiplier_iff.mp hc))
      (hd'.symm.trans (by rw [h, map_zero]))
  have hg : good a d := by
    filter_upwards [he] with e h
    rw [box_iff, map_mul, hd', map_pow, mul_assoc]
    exact Ideal.mul_mem_left _ _ h
  exact descend_xy (reduce_multiplier hd hne (good_mul hg _) d.totalDegree
    (degreeOf_le_totalDegree d))

-- Localization would force one fixed denominator to work for all large powers.
private lemma forced_denominator
    (h : {z : Localization params |
          InTightClosure 2 (Ideal.map (algebraMap B (Localization params)) testIdeal) z} =
        (Ideal.span (algebraMap B (Localization params) ''
          {x : B | InTightClosure 2 testIdeal x}) : Set (Localization params))) :
    ∃ s : F[X], s ≠ 0 ∧ good (Polynomial.aeval 𝕥 s * w) (𝕩 * 𝕪) := by
  have hm := (Set.ext_iff.mp h (algebraMap B (Localization params) (π₀ w))).mp generic_mem
  obtain ⟨_, ⟨s, hs, rfl⟩, hmem⟩ := (clear_denominator testIdeal params (π₀ w)).mp hm
  refine ⟨s, nonZeroDivisors.ne_zero hs, test_xy ?_⟩
  rw [map_mul]
  have he : π₀ (Polynomial.aeval 𝕥 s) = Polynomial.aeval (π₀ 𝕥) s :=
    (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ F G) 𝕥 s).symm
  rw [he]
  exact hmem

private abbrev K := AlgebraicClosure F

private lemma periodic (b : K) : ∃ e : ℕ, b ^ (2 ^ (e+1)) = b := by
  let L := Algebra.adjoin F ({b} : Set K)
  have : Module.Finite F L := Algebra.finite_adjoin_simple_of_isIntegral
    (Algebra.IsIntegral.isIntegral b)
  have : Finite L := Module.finite_of_finite F
  let u : L := ⟨b, Algebra.subset_adjoin (Set.mem_singleton b)⟩
  have step (m n : ℕ) (hlt : m < n) (he : u ^ (2^m) = u ^ (2^n)) :
      ∃ e : ℕ, b ^ (2 ^ (e+1)) = b := by
    refine ⟨n-m-1, (iterateFrobenius_inj K 2 m) ?_⟩
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add,
      show n-m-1+1+m = n by omega]
    have hx := congrArg L.val he.symm
    rw [map_pow, map_pow] at hx
    exact hx
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => u ^ (2^i))
  exact (lt_or_gt_of_ne hij).elim (fun hlt => step i j hlt h) (fun hlt => step j i hlt h.symm)

private def firstPeriod (b : K) (e : ℕ) : Prop :=
  b ^ (2 ^ (e+1)) = b ∧ ∀ j < e, b ^ (2 ^ (j+1)) ≠ b

-- Avoid both the denominator roots and every short Frobenius orbit.
private lemma choose_parameter (s : F[X]) (hs : s ≠ 0) (n : ℕ) :
    ∃ (b : K) (e : ℕ), n ≤ e ∧ firstPeriod b e ∧ Polynomial.aeval (b^2+b) s ≠ 0 := by
  classical
  let p : F[X] := Polynomial.X ^ 2 + Polynomial.X
  have hsp : s.comp p ≠ 0 := by
    rw [Ne, Polynomial.comp_eq_zero_iff]
    rintro (h | ⟨_, h⟩)
    · exact hs h
    · have hh := congrArg (fun a : F[X] => a.coeff 2) h
      norm_num [p, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hh
  let r (j : ℕ) : F[X] := Polynomial.X ^ (2 ^ (j+1)) - Polynomial.X
  have hr (j : ℕ) : r j ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero F (Nat.succ_ne_zero j) (by decide)
  obtain ⟨b, hb⟩ := ((s.comp p).rootSet_finite K |>.union
    ((Finset.range n).finite_toSet.biUnion fun j _ => (r j).rootSet_finite K)).exists_notMem
  let e := Nat.find (periodic b)
  have he : b ^ (2 ^ (e+1)) = b := Nat.find_spec (periodic b)
  refine ⟨b, e, ?_, ⟨he, fun j hj => Nat.find_min (periodic b) hj⟩, ?_⟩
  · by_contra! h
    apply hb
    exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr h)
      ((Polynomial.mem_rootSet_of_ne (hr e)).mpr (by simp [r, he])))
  · intro h
    exact hb (Or.inl ((Polynomial.mem_rootSet_of_ne hsp).mpr
      (by simpa [p, Polynomial.aeval_comp] using h)))

private abbrev Weight := ℕ → ℕ → ℕ → K

private def boundary (q : ℕ) (u : Weight) : Prop :=
  ∀ i j k, 4*q ≤ i ∨ 4*q ≤ j ∨ 4*q ≤ k → u i j k = 0

private def recurrence (α : K) (u : Weight) : Prop :=
  ∀ i j k, α * u (i+2) (j+2) k + (u i j (k+4) + u (i+1) (j+1) (k+2) +
    u (i+3) j (k+1) + u i (j+3) (k+1)) = 0

-- Pair a polynomial with the array after evaluating t at α.
private def pair (α : K) (u : Weight) : P →+ K :=
  AddMonoidAlgebra.liftNC (algebraMap F K).toAddMonoidHom
    (fun d => α ^ (d.toAdd 3) * u (d.toAdd 0) (d.toAdd 1) (d.toAdd 2))

private lemma pair_mono (α : K) (u : Weight) (m : E) (c : F) :
    pair α u (monomial m c) =
      algebraMap F K c * (α ^ (m 3) * u (m 0) (m 1) (m 2)) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

private lemma pair_g (α : K) (u : Weight) (hr : recurrence α u)
    (p : P) : pair α u (p*g) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb => rw [add_mul, map_add, ha, hb, zero_add]
  | monomial m c =>
    simp only [g, part, mul_add, map_add, X, monomial_mul_monomial, monomial_pow, one_pow,
      mul_one, pair_mono]
    simp [pow_succ]
    linear_combination (algebraMap F K c * α ^ (m 3)) * hr (m 0) (m 1) (m 2)

private lemma pair_boundary (α : K) (u : Weight) (q : ℕ) (hb : boundary q u)
    (p : P) : pair α u (p * 𝕩^(4*q)) = 0 ∧ pair α u (p * 𝕪^(4*q)) = 0 ∧
      pair α u (p * 𝕫^(4*q)) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb => simp [add_mul, map_add, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  | monomial m c =>
    simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one, pair_mono]
    simp [hb _ _ _ (Or.inl (Nat.le_add_left _ _)),
      hb _ _ _ (Or.inr (Or.inl (Nat.le_add_left _ _))),
      hb _ _ _ (Or.inr (Or.inr (Nat.le_add_left _ _)))]

private lemma pair_box {α : K} {u : Weight} {q : ℕ} (hb : boundary q u)
    (hr : recurrence α u) {p : P} (hp : p ∈ box q) : pair α u p = 0 := by
  obtain ⟨r, b, hb', rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨s, d, hd, rfl⟩ := Ideal.mem_span_insert.mp hb'
  obtain ⟨v, w, rfl⟩ := Ideal.mem_span_pair.mp hd
  simp only [map_add, pair_g α u hr, (pair_boundary α u q hb s).1,
    (pair_boundary α u q hb v).2.1, (pair_boundary α u q hb w).2.2, zero_add]

private lemma pair_param (α : K) (u : Weight) (s : F[X]) (q : ℕ) :
    pair α u (Polynomial.aeval 𝕥 s * (𝕩 * 𝕪 * w ^ q)) =
      Polynomial.aeval α s * u 1 (1+3*q) (3*q) := by
  induction s using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, add_mul, map_add, hp, hr, map_add, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (Polynomial.aeval 𝕥), map_mul (Polynomial.aeval α),
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X_pow, Polynomial.aeval_X_pow]
    simp only [w, algebraMap_eq, C_apply, X, monomial_mul_monomial, monomial_pow, one_pow,
      mul_one, pair_mono]
    simp [mul_assoc, mul_comm q]

private lemma obstruction {α : K} {u : Weight} {q : ℕ} (hb : boundary q u)
    (hr : recurrence α u) (hu : u 1 (1+3*q) (3*q) ≠ 0)
    (s : F[X]) (hs : Polynomial.aeval α s ≠ 0) :
    𝕩 * 𝕪 * (Polynomial.aeval 𝕥 s * w) ^ q ∉ box q := by
  intro h
  have hh := pair_box hb hr h
  rw [mul_pow, mul_left_comm, ← map_pow, pair_param, map_pow] at hh
  exact mul_ne_zero (pow_ne_zero _ hs) hu hh

private def hasCertificate (α : K) (q : ℕ) : Prop :=
  ∃ u : Weight, boundary q u ∧ recurrence α u ∧ u 1 (1+3*q) (3*q) ≠ 0

-- On total degree 6q+2 the y exponent is determined by the other two.
-- The third z layer is the only initial layer needed for Monsky's witness.
private def row (α : K) (q : ℕ) (v : ℕ → K) (i : ℕ) : ℕ → K
  | 0 | 1 | 2 => 0
  | 3 => if 2*q ≤ i ∧ i < 4*q then v i else 0
  | k+4 => α * row α q v (i+2) k + row α q v (i+1) (k+2) +
    row α q v (i+3) (k+1) + row α q v i (k+1)

private def closes (α : K) (q : ℕ) (v : ℕ → K) : Prop :=
  ∀ r < 4, ∀ i : ℕ, i + r ≤ 2*q+2 → row α q v i (4*q+r) = 0

private lemma row_outside (α : K) (q : ℕ) (v : ℕ → K) (hc : closes α q v)
    (i k : ℕ) (hle : i+k ≤ 6*q+2)
    (hout : 4*q ≤ i ∨ i+k ≤ 2*q+2 ∨ 4*q ≤ k) :
    row α q v i k = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases hk : 4*q ≤ k ∧ k < 4*q+4
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk.1
      exact hc r (by omega) i (by omega)
    match k with
    | 0 | 1 | 2 => rfl
    | 3 => rw [row, ite_eq_right (by omega)]
    | k+4 =>
      rw [row, ih k (by omega) (i+2) (by omega) (by omega),
        ih (k+2) (by omega) (i+1) (by omega) (by omega),
        ih (k+1) (by omega) (i+3) (by omega) (by omega),
        ih (k+1) (by omega) i (by omega) (by omega)]
      simp

private lemma certificate_of_rows (α : K) (q : ℕ) (v : ℕ → K)
    (hc : closes α q v) (hn : row α q v 1 (3*q) ≠ 0) : hasCertificate α q := by
  let u : Weight := fun i j k => if i+j+k = 6*q+2 then row α q v i k else 0
  refine ⟨u, ?_, ?_, by simpa [u, show 1+(1+3*q)+3*q = 6*q+2 by omega] using hn⟩
  · intro i j k h
    dsimp [u]
    split
    · exact row_outside α q v hc i k (by omega) (by omega)
    · rfl
  · intro i j k
    dsimp [u]
    by_cases he : i+j+k+4 = 6*q+2
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega), row]
      rw [CharTwo.add_eq_zero]
      linear_combination - (CharTwo.add_self_eq_zero (row α q v (i+1) (k+2))) -
        (CharTwo.add_self_eq_zero (row α q v (i+3) (k+1))) -
        (CharTwo.add_self_eq_zero (row α q v i (k+1)))
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      simp

-- Coefficient of X^d Z³ in the remainder of Z^k after putting Y = 1.
private def rho (a : K) (d : ℤ) : ℕ → K
  | 0 | 1 | 2 => 0
  | 3 => if d = 0 then 1 else 0
  | k+4 => a * rho a (d-2) k + rho a (d-1) (k+2) +
    rho a (d-3) (k+1) + rho a d (k+1)

set_option maxHeartbeats 1000000 in
private lemma doubling (a : K) (n : ℕ) (d : ℤ) :
    rho a (2*d) (2*n) = rho a d n ^ 2 ∧
    rho a (2*d+1) (2*n) = rho a (d-1) n ^ 2 ∧
    rho a (2*d) (2*n+1) = rho a d (n+2) ^ 2 + a * rho a (d-1) n ^ 2 ∧
    rho a (2*d+1) (2*n+1) = rho a d (n+1) ^ 2 := by
  induction n using Nat.twoStepInduction generalizing d with
  | zero => simp [rho]
  | one => simp [rho]; omega
  | more n h g =>
    rw [show 2*(n+2) = 2*n+4 by omega]
    have h₀ := h d
    have h₁ := h (d-1)
    have h₂ := h (d-2)
    have g₀ := g d
    have g₁ := g (d-1)
    have g₂ := g (d-2)
    simp only [rho]
    grind

private def tau (a : K) : ℕ → ℤ → K
  | 0, t => if t % 2 = 0 then a else 0
  | e+1, t => if t % 2 = 0 then a + tau a e (t/2) ^ 2 else 0

private lemma detect (a : K) (e : ℕ) (d : ℤ) :
    rho a d (3*2^e) = if 0 ≤ d ∧ d < 3*(2:ℤ)^e ∧ d%3=0 then 1 else 0 := by
  induction e generalizing d with
  | zero => simp [rho]; split_ifs <;> first | rfl | omega
  | succ e ih =>
    rw [pow_succ, pow_succ, show 3*(2^e*2) = 2*(3*2^e) by ring]
    obtain ⟨m, rfl | rfl⟩ : ∃ m : ℤ, d = 2*m ∨ d = 2*m+1 := ⟨d/2, by omega⟩
    all_goals simp only [doubling, ih]; split_ifs <;> simp <;> omega

set_option maxHeartbeats 1000000 in
private lemma layers (a : K) (e : ℕ) (d : ℤ) :
    rho a d (4*2^e) = 0 ∧
    (-1 ≤ d → d < 4*(2:ℤ)^e → rho a d (4*2^e+1) =
      if (d-2*2^e+1)%3=0 then 1 else 0) ∧
    (0 ≤ d → d < 4*(2:ℤ)^e → rho a d (4*2^e+2) =
      if (d-2*2^e-1)%3=0 then 1 else 0) ∧
    (1 ≤ d → d < 4*(2:ℤ)^e → rho a d (4*2^e+3) =
      if (d-2*2^e)%3=0 then 1 + tau a e (d-2*2^e) else 0) := by
  induction e generalizing d with
  | zero =>
    refine ⟨by simp [rho], ?_, ?_, ?_⟩ <;> intro h l <;> norm_num at l <;>
      interval_cases d <;> norm_num [rho, tau, add_comm]
  | succ e ih =>
    rw [pow_succ, pow_succ, show 4*(2^e*2) = 2*(4*2^e) by ring,
      show 2*(4*2^e)+2 = 2*(4*2^e+1) by ring, show 2*(4*2^e)+3 = 2*(4*2^e+1)+1 by ring]
    obtain ⟨m, rfl | rfl⟩ : ∃ m : ℤ, d = 2*m ∨ d = 2*m+1 := ⟨d/2, by omega⟩
    all_goals
      simp only [doubling, (ih _).1, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, true_and]
      refine ⟨?_, ?_, ?_⟩ <;> intro h l <;>
        simp (disch := omega) only [ih, tau] <;>
        split_ifs <;> first | omega | (simp [add_pow_char _ _ 2]; done) | (simp [add_pow_char _ _ 2]; grind)

private lemma odd_tau (a : K) (e : ℕ) (d : ℤ) (h : d%2 ≠ 0) : tau a e d = 0 := by
  cases e <;> simp [tau, h]

private def edge (b : K) (k : ℕ) := b ^ (2^(k+1)) + b

private lemma edge_step (b : K) (k : ℕ) : edge b (k+1) = b^2+b + edge b k ^ 2 := by
  unfold edge
  rw [pow_succ 2 (k+1), pow_mul, add_pow_char _ _ 2]
  grind

-- Translation by a binary place preserves all entries between paired positions
-- except at their common diagonal.
private lemma shifts (b : K) (e : ℕ) :
    tau (b^2+b) e 0 = edge b e ∧ ∀ k < e, ∀ x y : ℤ,
      -2^k < x → x < 2^k → y = x+2^k ∨ y = x-2^k →
      tau (b^2+b) e (6*y) = if x = 0 then edge b k else tau (b^2+b) e (6*x) := by
  induction e with
  | zero => simp [tau, edge]
  | succ e ih =>
    refine ⟨by simp [tau, ih.1, edge_step], ?_⟩
    intro k hk x y hx hx' hy
    have step (z : ℤ) : tau (b^2+b) (e+1) (6*z) = b^2+b + tau (b^2+b) e (3*z)^2 := by
      rw [tau, ite_eq_left (by omega), show 6*z/2 = 3*z by omega]
    rw [step, step]
    cases k with
    | zero =>
      rw [pow_zero] at hx hx' hy
      rw [ite_eq_left (by omega), odd_tau _ _ _ (by omega)]
      simp [edge]
    | succ k =>
      rw [pow_succ] at hx hx' hy
      by_cases h : x%2 = 0
      · have H := ih.2 k (by omega) (x/2) (y/2) (by omega) (by omega) (by omega)
        rw [show 6*(x/2) = 3*x by omega, show 6*(y/2) = 3*y by omega] at H
        rw [H, edge_step]
        split_ifs <;> first | rfl | omega
      · rw [ite_eq_right (by omega), odd_tau _ _ (3*y) (by omega), odd_tau _ _ (3*x) (by omega)]

private abbrev DualRow := (ℤ → K) →ₗ[K] K
private def pin (i : ℤ) : K := if i = 0 then 1 else 0

-- Fold the two outer intervals onto one another. The new coefficients
-- correct the outer equations without changing any of the middle ones.
private lemma kernel (f : ℤ → K) (hf : f 0 = 0) (n : ℕ)
    (h : ∀ k < n, ∃ c : K, c ≠ 0 ∧ ∀ x y : ℤ, -2^k < x → x < 2^k →
      y = x+2^k ∨ y = x-2^k → f y = if x = 0 then c else f x)
    (r : ℤ) (hr : 0 ≤ r) (hsize : 2*r < 2^n) :
    ∃ L : DualRow, (∀ v w : ℤ → K, (∀ j, -r ≤ j → j ≤ r → v j = w j) → L v = L w) ∧
      L pin = 1 ∧ ∀ s : ℤ, -r ≤ s → s ≤ r → L (fun j => f (j-s)) = 0 := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero] at hsize
    exact ⟨LinearMap.proj 0, fun _ _ h => h 0 (by omega) hr, by simp [pin],
      fun s l u => by simp [show s = 0 by omega, hf]⟩
  | succ n ih =>
    let D := (2:ℤ)^n
    rw [pow_succ] at hsize
    specialize ih (fun k hk => h k (by omega))
    by_cases hl : 2*r < D
    · exact ih r hr hl
    obtain ⟨L, hs, hp, hz⟩ := ih (D-r-1) (by omega) (by omega)
    obtain ⟨c, hc, ht⟩ := h n (by omega)
    let I := Finset.Icc (-r) (r-D)
    let g (s j : ℤ) := f (j-s)
    let M : DualRow := L + ∑ j ∈ I, (L (g j) / c) •
      ((LinearMap.proj j : DualRow) + LinearMap.proj (j+D))
    have ev (v) : M v = L v + ∑ j ∈ I, L (g j) / c * (v j + v (j+D)) := by
      simp [M, LinearMap.sum_apply, mul_add]
    refine ⟨M, ?_, ?_, ?_⟩
    · intro v w hv
      rw [ev, ev, hs v w (fun j l u => hv j (by omega) (by omega))]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj
      rw [hv j l (by omega), hv (j+D) (by omega) (by omega)]
    · rw [ev, hp, Finset.sum_eq_zero, add_zero]
      intro j hj
      obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj
      simp [pin, show j ≠ 0 by omega, show j+D ≠ 0 by omega]
    intro s l u
    let t := if s ≤ D-r-1 then s else s-D
    have ht' : -r ≤ t ∧ t ≤ D-r-1 ∧ (s = t ∨ (s = t+D ∧ t ≤ r-D)) := by
      unfold t; split <;> omega
    have eq : L (g s) = L (g t) := by
      refine hs _ _ fun j hj hj' => ?_
      rcases ht'.2.2 with H|H
      · rw [H]
      exact (ht (j-t) (j-s) (by omega) (by omega) (by omega)).trans (ite_eq_right (by omega))
    have pair (j : ℤ) (hj : j ∈ I) :
        L (g j) / c * (g s j + g s (j+D)) = if j = t then L (g j) else 0 := by
      obtain ⟨lj,uj⟩ := Finset.mem_Icc.mp hj
      have E : g s j + g s (j+D) = f (j-t) + (if j-t = 0 then c else f (j-t)) := by
        unfold g
        rcases ht'.2.2 with H|H
        · rw [H, ht (j-t) (j+D-t) (by omega) (by omega) (by omega)]
        · rw [show j+D-s=j-t by omega, add_comm, ht (j-t) (j-s) (by omega) (by omega) (by omega)]
      rw [E]
      by_cases he : j = t <;> simp [he, sub_eq_zero, hf, CharTwo.add_self_eq_zero, hc]
    change M (g s) = 0
    rw [ev, eq, Finset.sum_congr rfl pair, Finset.sum_ite_eq']
    split
    · exact CharTwo.add_self_eq_zero _
    · rename_i hmem
      simp only [I, Finset.mem_Icc] at hmem
      rw [add_zero]
      exact hz t (by omega) (by omega)

-- Use two spikes three places apart for each column of the kernel.
private def twins (a : K) (q : ℤ) (i k : ℕ) (j : ℤ) :=
  rho a (3*q-2+6*j-i) k + rho a (3*q+1+6*j-i) k

private lemma row_formula (a : K) (q : ℕ) (r : ℤ) (hr : 6*r+2 ≤ q) (L : DualRow)
    (hs : ∀ v w : ℤ → K, (∀ j, -r ≤ j → j ≤ r → v j = w j) → L v = L w) (i k : ℕ) :
    row a q (fun i => L (twins a q i 3)) i k = L (twins a q i k) := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 | 1 | 2 =>
      rw [row, ← map_zero L]
      congr 1; ext; simp [twins, rho]
    | 3 =>
      rw [row]
      split
      · rfl
      rw [← map_zero L]
      refine hs _ _ fun j l u => ?_
      simp only [twins, rho, Pi.zero_apply, ite_eq_right (by omega : 3*(q:ℤ)-2+6*j-i ≠ 0),
        ite_eq_right (by omega : 3*(q:ℤ)+1+6*j-i ≠ 0), add_zero]
    | k+4 =>
      rw [row, ih k (by omega), ih (k+2) (by omega), ih (k+1) (by omega), ih (k+1) (by omega),
        ← smul_eq_mul, ← map_smul, ← map_add, ← map_add, ← map_add]
      congr 1; ext; simp [twins, rho]; grind

set_option maxHeartbeats 1000000 in
private lemma special_rows (b : K) (e : ℕ) (he : 2 ≤ e) (hp : firstPeriod b e) :
    ∃ v : ℕ → K, closes (b^2+b) (2^e) v ∧ row (b^2+b) (2^e) v 1 (3*2^e) ≠ 0 := by
  let a := b^2+b
  let q := (2:ℤ)^e
  let r := q/6
  have hq : ((2^e : ℕ) : ℤ) = q := by simp [q]
  have hsize : 0 ≤ r ∧ 6*r+2 ≤ q ∧ q ≤ 6*r+4 := by
    have h₂ : 2 ∣ (2:ℕ)^e := dvd_pow_self _ (by omega)
    have h₃ : ¬3 ∣ (2:ℕ)^e := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    have hpos : 0 < q := by unfold q; positivity
    unfold r; omega
  obtain ⟨L, hs, hd, hz⟩ := kernel (fun j => tau a e (6*j))
    (by simp [a, (shifts b e).1, edge, CharTwo.add_eq_zero, hp.1])
    e (fun k hk => ⟨edge b k, fun h => hp.2 k hk (CharTwo.add_eq_zero.mp h),
      (shifts b e).2 k hk⟩) r hsize.1 (by omega)
  have E := row_formula a (2^e) r (by omega) L hs
  refine ⟨fun i => L (twins a (2^e : ℕ) i 3), ?_, ?_⟩
  · intro n hn i hi
    rw [E, hq]
    let s := ((i:ℤ)-q+2)/6
    by_cases h : n = 3 ∧ ((i:ℤ)-q+2)%3 = 0
    · rw [h.1, ← hz s (by unfold s; omega) (by unfold s; omega)]
      refine hs _ _ fun j l u => ?_
      unfold s
      by_cases hi' : ((i:ℤ)-q+2)%2 = 0
      all_goals
        simp (disch := omega) only [twins, layers, ite_eq_left, odd_tau, add_zero]
        grind
    · rw [← map_zero L]
      refine hs _ _ fun j l u => ?_
      interval_cases n <;> simp (disch := omega) only [twins, layers, Pi.zero_apply,
        Nat.add_zero, CharTwo.add_eq_zero] <;> split_ifs <;> first | rfl | omega
  · rw [E, hq, hs _ pin, hd]
    · exact one_ne_zero
    intro j l u
    simp only [twins, detect, pin]
    split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]

/-- The characteristic-two quartic of Brenner and Monsky gives a counterexample. -/
theorem brenner_monsky_tight_closure_localization :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
        [CharP R p] (I : Ideal R) (S : Submonoid R), (0 : R) ∉ S →
        {z : Localization S |
          InTightClosure p (Ideal.map (algebraMap R (Localization S)) I) z} =
        (Ideal.span (algebraMap R (Localization S) '' {x : R | InTightClosure p I x}) :
          Set (Localization S)) := by
  intro h
  obtain ⟨s, hs, hgood⟩ := forced_denominator (h 2 B testIdeal params params_nonzero)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hgood
  obtain ⟨b, e, hle, hp, hne⟩ := choose_parameter s hs (n+2)
  obtain ⟨v, hc, hv⟩ := special_rows b e (by omega) hp
  obtain ⟨u, hb, hr, hu⟩ := certificate_of_rows _ _ v hc hv
  exact obstruction hb hr hu s hne (hn e (by omega))

end

end TightClosure
