module
/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/

public import Mathlib

@[expose] public section

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ if finite, else $S = \{a, a + d, a + 2d, ...\}.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

open Filter Set Topology

namespace Green14

/--
The set of natural numbers $N$ such that any 2-coloring of ${1, ..., N}$ contains a monochromatic
arithmetic progression of length $k$ (color 0) or length $r$ (color 1).
-/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/--
We define the 2-colour van der Waerden numbers $W(k, r)$ to be the least quantities such that if
$\{1, ... , W(k, r)\}$ is coloured red and blue then there is either a red $k$-term progression
or a blue $r$-term progression.
-/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

open Finset Function
open scoped Classical

/-
We prove the stronger bound with exponent exactly 2 by a finite version of
the rotation construction of Green and Hunter. The grid has a fixed number
of cells per coordinate, as in the fixed-width boxes of Cao.

Write z = 2^k and N = z^k. We need a 3-AP-free set meeting every progression
of length z^300 in [1,N]. For a large prime p choose a vector θ over ZMod p
and label n by the grid cell of nθ. There are at most z^100 labels.

* For every possible difference d, few indices j have jdθ close to zero.
  To prove this simultaneously for all d, count k-tuples of such indices
  with distinct bounded digit sums. Character orthogonality bounds the
  number of rotations for each tuple. Subtracting the first visit to a
  cell then shows that a long progression visits at least z^89 cells.
* Greedily choose at most z^30 cells, each with its own translate of a
  Behrend set of integers. Require that no three chosen cells form an
  arithmetic progression even allowing for carries, unless all three
  choices coincide. At each stage at most z^64 labels are forbidden.
  Thus every long progression still has many choices that hit it.
* Colour an integer red if it lies in a chosen cell and in that cell's
  translate. Any red three-term progression would lie in one translate.
  The covering property rules out a long progression of the other colour.
-/
section Rotation
variable {p k q : ℕ} [Fact p.Prime]

private def near (q : ℕ) (x : ZMod p) : Prop :=
  ∀ b : Fin q, 1 / 2 ≤ (ZMod.stdAddChar ((b.val : ZMod p) * x)).re

private def digits (q : ℕ) (n : Fin k → ZMod p) (b : Fin k → Fin q) : ZMod p :=
  ∑ j, (b j).val * n j

private lemma energy {X : Type} [Fintype X] (f : X → ZMod p) (hf : Injective f) :
    ∑ x : ZMod p, ‖∑ b, ZMod.stdAddChar (x * f b)‖ ^ 2 = (Fintype.card X : ℝ) * p := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', map_sum,
    sum_mul_sum, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  rw [sum_comm]
  have h (b c : X) : -f b + f c = 0 ↔ c = b := by rw [neg_add_eq_zero, eq_comm, hf.eq_iff]
  simp_rw [show ∀ b : X, ∑ x : ZMod p, ∑ c, ZMod.stdAddChar (x * (-f b + f c)) =
    ∑ c, ∑ x : ZMod p, ZMod.stdAddChar (x * (-f b + f c)) from fun _ => sum_comm,
    fun v => AddChar.sum_mulShift v (ZMod.isPrimitive_stdAddChar p), h]
  simp [ZMod.card]

/-- On the simultaneous return set each of the k factors has real part
    at least q/2. The second moment over the whole group is p times q^k. -/
private lemma near_count (hq : 0 < q) (n : Fin k → ZMod p) (hn : Injective (digits q n)) :
    #{x : ZMod p | ∀ j, near q (n j * x)} * q ^ k ≤ p * 4 ^ k := by
  let s : Finset (ZMod p) := {x : ZMod p | ∀ j, near q (n j * x)}
  have hχ (f : Fin k → ZMod p) (t : Finset (Fin k)) :
      ZMod.stdAddChar (∑ j ∈ t, f j) = ∏ j ∈ t, ZMod.stdAddChar (f j) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]
  have he : (s.card : ℝ) * (((q : ℝ) / 2) ^ k) ^ 2 ≤ (q : ℝ) ^ k * p := by
    calc
      _ = ∑ _x ∈ s, (((q : ℝ) / 2) ^ k) ^ 2 := by simp
      _ ≤ ∑ x : ZMod p, ‖∑ b, ZMod.stdAddChar (x * digits q n b)‖ ^ 2 := by
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ => sq_nonneg _))
        refine sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) ?_ _
        simp_rw [digits, mul_sum, hχ]
        rw [← Fintype.prod_sum (fun j : Fin k => fun b : Fin q =>
          ZMod.stdAddChar (x * ((b.val : ZMod p) * n j))), norm_prod]
        rw [show ((q : ℝ) / 2) ^ k = ∏ _ : Fin k, ((q : ℝ) / 2) by simp [div_pow]]
        have hstep : ∀ j : Fin k, (q : ℝ) / 2 ≤
            ‖∑ b : Fin q, ZMod.stdAddChar (x * ((b.val : ZMod p) * n j))‖ := fun j => by
          refine le_trans ?_ (Complex.re_le_norm _)
          rw [Complex.re_sum]
          calc
            _ = ∑ _b : Fin q, (1 / 2 : ℝ) := by simp; ring
            _ ≤ _ := sum_le_sum fun b _ => by
              rw [show x * ((b.val : ZMod p) * n j) = (b.val : ZMod p) * (n j * x) by ring]
              exact (mem_filter.mp hx).2 j b
        have hprod : ∀ t : Finset (Fin k),
            ∏ _ ∈ t, ((q : ℝ) / 2) ≤
              ∏ j ∈ t, ‖∑ b : Fin q, ZMod.stdAddChar (x * ((b.val : ZMod p) * n j))‖ := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [prod_insert ha, prod_insert ha]
            exact mul_le_mul (hstep a) ih (by positivity) (norm_nonneg _)
        exact hprod Finset.univ
      _ = _ := by rw [energy _ hn]; simp
  suffices (s.card : ℝ) * q ^ k ≤ p * (4 : ℝ) ^ k by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show 0 < (q : ℝ) ^ k by positivity)
  convert mul_le_mul_of_nonneg_right he (show 0 ≤ (4 : ℝ) ^ k by positivity) using 1
  · rw [div_pow, div_pow, ← pow_mul (2 : ℝ), mul_comm k, pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    field_simp
  · ring

/-- At most one choice of the next term is excluded by each pair of digit strings. -/
private lemma many_tuples (hp : q ≤ p) (hq : 0 < q) (s : Finset (ZMod p)) {T : ℕ}
    (hs : T + (q ^ k) ^ 2 ≤ #s) :
    T ^ k ≤ #{n ∈ Fintype.piFinset (fun _ : Fin k => s) | Injective (digits q n)} := by
  let G (m : ℕ) := (Fintype.piFinset fun _ : Fin m => s).filter fun n => Injective (digits q n)
  change T ^ k ≤ #(G k)
  induction k with
  | zero =>
    rw [pow_zero]
    apply Finset.card_pos.mpr
    exact ⟨fun _ => 0, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fin.elim0 i,
      injective_of_subsingleton _⟩⟩
  | succ k ih =>
    have ih' := ih (le_trans (by gcongr; omega) hs)
    rw [pow_succ]
    refine (Nat.mul_le_mul_right T ih').trans ?_
    let rel := fun (n : Fin k → ZMod p) (v : Fin (k + 1) → ZMod p) => Fin.tail v = n
    suffices #(G k) * T ≤ #(G (k+1)) * 1 by simpa using this
    refine card_mul_le_card_mul rel (fun n hn => ?_) (fun v _ => card_le_one.mpr ?_)
    · let B := Fin (k+1) → Fin q
      let E := Finset.univ.image fun bc : B × B =>
        (digits q n (Fin.tail bc.2) - digits q n (Fin.tail bc.1)) /
          ((bc.1 0).val - (bc.2 0).val : ZMod p)
      have hE : #E ≤ (q ^ (k+1)) ^ 2 := card_image_le.trans (by simp [B, sq])
      refine le_trans (show T ≤ #(s \ E) from le_trans (by omega) (le_card_sdiff E s))
        (card_le_card_of_injOn (fun x => Fin.cons x n) ?_ fun _ _ _ _ h => (Fin.cons_inj.mp h).1)
      intro x hx
      obtain ⟨hxs, hxE⟩ := mem_sdiff.mp hx
      obtain ⟨hsn, hin⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩,
        funext fun i => by simp [Fin.tail]⟩
      · exact Fin.cases (by simpa) fun i => by simpa using Fintype.mem_piFinset.mp hsn i
      intro b c hbc
      have e : ((b 0).val - (c 0).val : ZMod p) * x =
          digits q n (Fin.tail c) - digits q n (Fin.tail b) := by
        simp only [digits, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hbc
        unfold digits Fin.tail
        linear_combination hbc
      by_cases h : ((b 0).val : ZMod p) = (c 0).val
      · have e' : b 0 = c 0 := Fin.ext (by
          simpa [ZMod.val_natCast_of_lt (lt_of_lt_of_le (b 0).isLt hp),
            ZMod.val_natCast_of_lt (lt_of_lt_of_le (c 0).isLt hp)] using congrArg ZMod.val h)
        rw [h, sub_self, zero_mul, eq_comm, sub_eq_zero] at e
        exact funext (Fin.cases e' fun i => congrFun (hin e).symm i)
      · exact (hxE (mem_image.mpr ⟨(b,c), mem_univ _, (div_eq_iff (sub_ne_zero.mpr h)).mpr
          (by rw [mul_comm]; exact e.symm)⟩)).elim
    · exact fun _ ha _ hb => (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2

/-- Count (rotation, digit string) incidences in two ways. The moment order is the
    dimension. This gives enough saving to take a union over all common differences. -/
private lemma rotation {z : ℕ} (hz : z = 2^k) (hk : 0 < k) (hp : z^k < p)
    (hq : 2^96 ≤ p) (s : Finset (ZMod p)) (hs : #s ≤ z^300) :
    ∃ θ : Fin k → ZMod p, ∀ d ∈ Finset.Icc 1 (z^k),
      #{x ∈ s | ∀ i, near (2^96) (x * ((d : ZMod p) * θ i))} < 2 * z^210 := by
  have hz' : 1 < z := hz ▸ one_lt_pow₀ (by decide) hk.ne'
  by_contra! h
  choose d hd hd' using h
  let R (θ : Fin k → ZMod p) (n : Fin k → ZMod p) :=
    Injective (digits (2^96) n) ∧ ∀ j i, near (2^96) (n j * ((d θ : ZMod p) * θ i))
  let F := Fintype.piFinset fun _ : Fin k => s
  let b := p / z^94
  have count : #(Finset.univ : Finset (Fin k → ZMod p)) * (z^210)^k ≤ #F * (z^k * b^k) := by
    refine card_mul_le_card_mul R (fun θ _ => ?_) (fun n _ => ?_)
    · let A := s.filter fun x => ∀ i, near (2^96) (x * ((d θ : ZMod p) * θ i))
      have ha : z^210 + ((2^96)^k)^2 ≤ #A := by
        have hl : ((2^96)^k)^2 ≤ z^210 := by
          rw [pow_right_comm 2, ← hz, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by decide)
        exact (show z^210 + ((2^96)^k)^2 ≤ 2 * z^210 by omega).trans (hd' θ)
      refine (many_tuples hq (by positivity) A ha).trans (card_le_card ?_)
      intro n hn
      obtain ⟨hm, hi⟩ := mem_filter.mp hn
      have hmem (j) := mem_filter.mp (Fintype.mem_piFinset.mp hm j)
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => (hmem j).1, hi, fun j => (hmem j).2⟩
    · by_cases hn : Injective (digits (2^96) n)
      · let B : Finset (ZMod p) := {x | ∀ j, near (2^96) (n j * x)}
        have hb : #B ≤ b := by
          apply (Nat.le_div_iff_mul_le (by positivity)).mpr
          apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^k by positivity)
          rw [mul_assoc, show z^94 * 4^k = (2^96)^k by
            rw [hz, pow_right_comm, ← mul_pow]; norm_num]
          exact near_count (by positivity) n hn
        let U := Finset.Icc 1 (z^k) ×ˢ Fintype.piFinset (fun _ : Fin k => B)
        have hU : #U ≤ z^k * b^k := by
          simp [U, Fintype.card_piFinset]; gcongr
        refine le_trans (card_le_card_of_injOn (fun θ => (d θ, fun i => (d θ : ZMod p) * θ i)) ?_ ?_) hU
        · exact fun θ hθ => mem_product.mpr ⟨hd θ, Fintype.mem_piFinset.mpr fun i =>
            mem_filter.mpr ⟨mem_univ _, fun j => (mem_filter.mp hθ).2.2 j i⟩⟩
        · intro θ _ φ _ h'
          obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
          obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp (hd θ)
          have hnz : (d θ : ZMod p) ≠ 0 := fun he => by
            have := congrArg ZMod.val he
            rw [ZMod.val_natCast_of_lt (hd₂.trans_lt hp), ZMod.val_zero] at this
            omega
          exact funext fun i => mul_left_cancel₀ hnz (by simpa [h₁] using congrFun h₂ i)
      · simp only [bipartiteBelow, R, hn, false_and, filter_false, Finset.card_empty, Nat.zero_le]
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, F,
    Fintype.card_piFinset, prod_const] at count
  rw [← mul_pow, ← mul_pow, ← mul_pow] at count
  have hc := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hk.ne').mp count
  apply (not_lt_of_ge hc)
  calc
    _ ≤ z^300 * (z * b) := Nat.mul_le_mul_right _ hs
    _ = z^207 * (b * z^94) := by ring
    _ ≤ z^207 * p := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ < p * z^210 := by rw [mul_comm]; gcongr; omega

private def cell (Q : ℕ) (x : ZMod p) : ZMod Q := ((Q * x.val / p : ℕ) : ZMod Q)

private lemma cell_add (Q : ℕ) (x y : ZMod p) :
    ∃ e ∈ ({0, 1} : Finset (ZMod Q)), cell Q (x+y) = cell Q x + cell Q y + e := by
  have hp := NeZero.pos p
  have h : ((Q * (x.val + y.val) / p : ℕ) : ZMod Q) = cell Q (x+y) := by
    rw [show Q * (x.val + y.val) = Q * (x+y).val + p * (Q * ((x.val + y.val) / p)) by
      rw [ZMod.val_add, mul_left_comm p Q, ← mul_add, Nat.mod_add_div],
      Nat.add_mul_div_left _ _ hp]
    simp [cell]
  rw [← h, Nat.mul_add, Nat.add_div hp]
  split <;> simp [cell]

private lemma cell_near {Q : ℕ} [NeZero Q] (hq : 6 * q ≤ Q) {x y : ZMod p}
    (he : cell Q x = cell Q y) : near q (x - y) := by
  have hp := NeZero.pos p
  have hv (w : ZMod p) : (cell Q w).val = Q * w.val / p :=
    ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr
      (Nat.mul_lt_mul_of_pos_left w.val_lt (NeZero.pos Q)))
  have close (u v : ZMod p) (h : cell Q u = cell Q v) :
      (Q : ℝ) * u.val ≤ Q * (v.val : ℝ) + p := by
    have h' := Nat.mod_add_div (Q * u.val) p
    rw [← hv, h, hv] at h'
    exact_mod_cast (show Q * u.val ≤ Q * v.val + p by
      have := Nat.mod_lt (Q * u.val) hp
      have := Nat.mul_div_le (Q * v.val) p
      omega)
  intro b
  let j : ℤ := b.val * ((x.val : ℤ) - y.val)
  have hj : |(j : ℝ)| * 6 ≤ p := by
    simp only [j, Int.cast_mul, Int.cast_natCast, Int.cast_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg b.val : (0 : ℝ) ≤ b.val)]
    rw [mul_right_comm]
    have hb : (b.val : ℝ) * 6 ≤ Q := by exact_mod_cast (show b.val * 6 ≤ Q by omega)
    refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q), ← abs_mul, mul_sub, abs_le]
    constructor <;> linarith [close x y he, close y x he.symm]
  rw [show (b.val : ZMod p) * (x-y) = (j : ZMod p) by simp [j], ZMod.stdAddChar_coe,
    show 2 * (Real.pi : ℂ) * Complex.I * j / p =
      ((2 * Real.pi * j / p : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * j / p)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_pos (by positivity : (0 : ℝ) < p), div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hj Real.pi_pos.le]

end Rotation

private abbrev width : ℕ := 2^100 - 1
private instance width_ne : NeZero width := ⟨by decide⟩
private abbrev Grid (k : ℕ) := Fin k → ZMod width
private noncomputable def errors (k : ℕ) : Finset (Grid k) :=
  Fintype.piFinset fun _ => ({0, 1, -1} : Finset (ZMod width))

/-- Every long progression occupies many cells. A three-term progression gives
    a three-term progression of cell labels up to a carry in each coordinate. -/
private lemma spread {k z : ℕ} (hz : z = 2^k) (hk : 0 < k) :
    ∃ C : ℕ → Grid k, (∀ x y w, x + w = y + y → C x + C w - 2 * C y ∈ errors k) ∧
      ∀ a : ℕ, ∀ d ∈ Finset.Icc 1 (z^k), z^89 ≤
        #((Finset.range (z^300)).image fun j => C (a + j*d)) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (z^k + z^300 + 2^96 + 1)
  let _ : Fact p.Prime := ⟨hprime⟩
  have hz' : 1 < z := hz ▸ one_lt_pow₀ (by decide) hk.ne'
  let I := Finset.range (z^300)
  let s := I.image fun j : ℕ => (j : ZMod p)
  obtain ⟨θ, hθ⟩ := rotation hz hk (show z^k < p by omega) (by omega) s
    (card_image_le.trans (card_range _).le)
  let C (n : ℕ) : Grid k := fun i => cell width ((n : ZMod p) * θ i)
  refine ⟨C, ?_, ?_⟩
  · intro x y w h
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨b, hb, h₁⟩ := cell_add width ((x : ZMod p) * θ i) ((w : ZMod p) * θ i)
    obtain ⟨c, hc, h₂⟩ := cell_add width ((y : ZMod p) * θ i) ((y : ZMod p) * θ i)
    rw [← add_mul, ← Nat.cast_add, h, Nat.cast_add, add_mul, h₂] at h₁
    have e : (C x + C w - 2 * C y) i = c - b := by
      simp only [C, Pi.sub_apply, Pi.add_apply, two_mul]
      linear_combination -h₁
    rw [e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
  intro a d hd
  let f (j : ℕ) := C (a + j*d)
  have hsize : 2 * z^210 * z^89 ≤ #I := by
    rw [show #I = z^300 from card_range _]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz')).trans_eq (by ring)
  refine Nat.le_of_mul_le_mul_left (hsize.trans
    (I.card_le_mul_card_image (f := f) _ fun u hu => ?_)) (by positivity)
  let A := I.filter fun j => f j = u
  obtain ⟨t, ht, htu⟩ := mem_image.mp hu
  have hA : A.Nonempty := ⟨t, mem_filter.mpr ⟨ht, htu⟩⟩
  let m := A.min' hA
  have hm := mem_filter.mp (A.min'_mem hA)
  have hv (j) (hj : j ∈ A) : ((↑(j-m) : ZMod p)).val = j-m := by
    have := mem_range.mp (mem_filter.mp hj).1
    exact ZMod.val_natCast_of_lt (by omega)
  refine le_trans (card_le_card_of_injOn (fun j => (↑(j-m) : ZMod p)) ?_ ?_) (hθ d hd).le
  · intro j hj
    have h := mem_filter.mp hj
    have hmj : m ≤ j := A.min'_le j hj
    refine mem_filter.mpr ⟨mem_image.mpr ⟨j-m, mem_range.mpr
      (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp h.1)), rfl⟩, fun i => ?_⟩
    have he := cell_near (q := 2^96) (by decide) (congrFun (h.2.trans hm.2.symm) i)
    convert he using 1
    simp only [Nat.cast_sub hmj, Nat.cast_add, Nat.cast_mul, m]; ring
  · intro j hj l hl he
    have e := congrArg ZMod.val he
    rw [hv j hj, hv l hl] at e
    have := A.min'_le j hj
    have := A.min'_le l hl
    unfold m at e
    omega

/-- Greedy covering with constraints on the set of choices. Each uncovered
    object still admits at least a fraction 1/B of the available choices. -/
private lemma cover {X Y : Type} [DecidableEq Y] (P : Finset X) (U : Finset Y)
    (valid : Finset Y → Prop) (hit : X → Y → Prop) {B L M : ℕ}
    (he : valid ∅) (hU : U.Nonempty) (hb : 0 < B) (hl : 0 < L)
    (hu : #U ≤ B * L) (hp : (#P : ℝ) < Real.exp (M / (B : ℝ)))
    (hs : ∀ S, valid S → #S < M → ∀ x ∈ P,
      L ≤ #{y ∈ U | valid (insert y S) ∧ hit x y}) :
    ∃ S, valid S ∧ ∀ x ∈ P, ∃ y ∈ S, hit x y := by
  let A (S : Finset Y) := P.filter fun x => ¬ ∃ y ∈ S, hit x y
  have loop (n : ℕ) (hn : n ≤ M) :
      ∃ S, valid S ∧ #S ≤ n ∧ (#(A S) : ℝ) ≤ #P * Real.exp (-(n : ℝ) / B) := by
    induction n with
    | zero => exact ⟨∅, he, by simp [A]⟩
    | succ n ih =>
      obtain ⟨S, hv, hS, ha⟩ := ih (by omega)
      by_cases h0 : #(A S) = 0
      · exact ⟨S, hv, by omega, by rw [h0]; simp; positivity⟩
      let r := fun x y => valid (insert y S) ∧ hit x y
      obtain ⟨y, _, hy⟩ := U.exists_max_image (fun y => #((A S).bipartiteBelow r y)) hU
      let W := (A S).bipartiteBelow r y
      have hc : #(A S) * L ≤ #U * #W :=
        card_mul_le_card_mul r (fun x hx => hs S hv (by omega) x (mem_filter.mp hx).1) hy
      have hw : #(A S) ≤ B * #W :=
        Nat.le_of_mul_le_mul_right (hc.trans ((Nat.mul_le_mul_right _ hu).trans_eq (by ring))) hl
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #W from Nat.pos_of_ne_zero fun h => by
        rw [h, mul_zero] at hw; omega)
      let T := insert y S
      have ht : A T ⊆ A S \ W := by
        intro a h
        obtain ⟨ha₁, ha₂⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha₁, fun ⟨v,hv,h⟩ =>
          ha₂ ⟨v, mem_insert_of_mem hv, h⟩⟩, fun h => ha₂ ⟨y, mem_insert_self _ _, (mem_filter.mp h).2.2⟩⟩
      have hd : #(A T) + #W ≤ #(A S) :=
        (Nat.add_le_add_right (Finset.card_le_card ht) _).trans_eq
          (card_sdiff_add_card_eq_card (filter_subset _ _))
      refine ⟨T, (mem_filter.mp hx).2.1, (card_insert_le _ _).trans (by omega), ?_⟩
      have hw' : (#(A S) : ℝ) ≤ B * (#W : ℝ) := by exact_mod_cast hw
      have hd' : (#(A T) : ℝ) + #W ≤ #(A S) := by exact_mod_cast hd
      calc
        _ ≤ (#(A S) : ℝ) * (-1 / B + 1) := by field_simp; nlinarith
        _ ≤ (#P : ℝ) * Real.exp (-(n : ℝ) / B) * Real.exp (-1 / B) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity) |>.trans
            (mul_le_mul_of_nonneg_right ha (by positivity))
        _ = _ := by rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]; congr 2; ring
  obtain ⟨S, hS, _, ha⟩ := loop M le_rfl
  have hf : (#(A S) : ℝ) < 1 := ha.trans_lt (by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (by positivity)]; exact hp)
  refine ⟨S, hS, fun x hx => Classical.byContradiction fun h => ?_⟩
  exact (not_le.mpr hf) (by exact_mod_cast (show 1 ≤ #(A S) from
    Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩⟩))

private def separated {k : ℕ} (S : Finset (Grid k × ℕ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 + c.1 - 2 * b.1 ∈ errors k → a = b

/-- Avoid every mixed triple, including those using the new cell twice. -/
private lemma exclude {k : ℕ} (S : Finset (Grid k × ℕ)) (hs : separated S) :
    ∃ F : Finset (Grid k), #F ≤ #S ^ 2 * 3^k * 4 ∧
      ∀ v ∉ F, ∀ t, separated (insert (v,t) S) := by
  let u : Grid k := fun _ => 2^99
  have hu : 2 * u = 1 := by
    funext i
    simp only [Pi.mul_apply, Pi.ofNat_apply, u]
    have h := congrArg (Nat.cast : ℕ → ZMod width) (show 2 * 2^99 = width + 1 by decide)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_self, zero_add] using h
  let g (a b : Grid k) (e : Grid k) :=
    ({2*b-a+e, u*(a+b-e), a-e, a+u*e} : Finset (Grid k))
  let U := (S ×ˢ S) ×ˢ errors k
  let f := fun w : ((Grid k × ℕ) × (Grid k × ℕ)) × Grid k => g w.1.1.1 w.1.2.1 w.2
  have pair {X : Type} [DecidableEq X] (a b : X) : #({a,b} : Finset X) ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  refine ⟨U.biUnion f, ?_, ?_⟩
  · have h3 : #(errors k) ≤ 3^k := by
      simp only [errors, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      gcongr
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (pair _ _) _)
    refine (card_biUnion_le_card_mul U f 4 ?_).trans ?_
    · intro w _
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right (pair _ _) _)) _)
    · simp only [U, card_product, sq]; gcongr
  intro v hv t
  have bad (a) (ha : a ∈ S) (b) (hb : b ∈ S) (e) (he : e ∈ errors k)
      (h : v = 2*b.1-a.1+e ∨ v = u*(a.1+b.1-e) ∨ v = a.1-e ∨ v = a.1+u*e) : False :=
    hv (mem_biUnion.mpr ⟨((a,b),e), mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩, he⟩, by
      simpa only [f, g, Finset.mem_insert, Finset.mem_singleton] using h⟩)
  intro a ha b hb c hc he
  simp only [Finset.mem_insert] at ha hb hc
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with rfl | hc
  · rfl
  · rfl
  · exact (bad b hb b hb _ he (Or.inr (Or.inr (Or.inr (by
      dsimp; linear_combination (b.1-v)*hu))))).elim
  · exact (bad c hc b hb _ he (Or.inl (by dsimp; ring))).elim
  · exact (bad a ha a ha _ he (Or.inr (Or.inr (Or.inl (by dsimp; ring))))).elim
  · exact (bad a ha c hc _ he (Or.inr (Or.inl (by dsimp; linear_combination -v*hu)))).elim
  · exact (bad a ha b hb _ he (Or.inl (by dsimp; ring))).elim
  · exact hs a ha b hb c hc he

/-- A cell and shift mark x when the translated copy of A contains x in that cell.
    Writing the translation as N minus the shift lets us use natural numbers. -/
private def mark {k : ℕ} (C : ℕ → Grid k) (N : ℕ) (A : Finset ℕ) (x : ℕ)
    (y : Grid k × ℕ) : Prop := C x = y.1 ∧ ∃ b ∈ A, x + y.2 = N + b

/-- Each available label visited by P gives one distinct shift for every member of A. -/
private lemma supply {k z N : ℕ} (hz : z = 2^k) (hz' : 1 < z) (C : ℕ → Grid k)
    {A : Finset ℕ} (ha : A ⊆ Finset.range N) (S : Finset (Grid k × ℕ))
    (hs : separated S) (hn : #S < z^30) (P : Finset ℕ)
    (hp : ∀ x ∈ P, x ≤ N) (hc : z^89 ≤ #(P.image C)) :
    z^88 * #A ≤ #{y ∈ Finset.univ ×ˢ Finset.range (2*N) |
      separated (insert y S) ∧ ∃ x ∈ P, mark C N A x y} := by
  obtain ⟨F, hf, hF⟩ := exclude S hs
  have hsmall : #F ≤ z^88 := by
    calc
      _ ≤ (z^30)^2 * z^2 * z^2 := by
        refine hf.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hn.le _) ?_) ?_)
        · rw [hz, pow_right_comm 2]; gcongr; decide
        · exact Nat.pow_le_pow_left hz' 2
      _ = z^64 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  let D := P.image C \ F
  have hD : z^88 ≤ #D := by
    have := Nat.mul_le_mul_left (z^88) hz'
    rw [← pow_succ] at this
    change z^88 * 2 ≤ z^89 at this
    exact le_trans (by omega) (le_card_sdiff F (P.image C))
  have ex (v) (hv : v ∈ D) : ∃ x ∈ P, C x = v := mem_image.mp (mem_sdiff.mp hv).1
  choose! x hx hv using ex
  refine (Nat.mul_le_mul_right _ hD).trans ?_
  rw [← card_product]
  refine card_le_card_of_injOn (fun w : Grid k × ℕ => (w.1, N+w.2-x w.1)) ?_ ?_
  · rintro ⟨v,b⟩ hw
    obtain ⟨h, hb⟩ := mem_product.mp hw
    have hx' := hp _ (hx v h)
    have hb' := mem_range.mp (ha hb)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_range.mpr (by dsimp; omega)⟩,
      hF v (mem_sdiff.mp h).2 _, x v, hx v h, hv v h, b, hb, by dsimp; omega⟩
  · rintro ⟨v,b⟩ hw ⟨w,c⟩ _ he
    obtain ⟨rfl, he'⟩ := Prod.mk.inj he
    have := hp _ (hx v (mem_product.mp hw).1)
    congr 1
    dsimp at he'
    omega

private lemma behrend_size {k z : ℕ} (hz : z = 2^k) :
    z^k ≤ rothNumberNat (z^k) * z^8 := by
  have hl : Real.log ((z^k : ℕ) : ℝ) = (k:ℝ)^2 * Real.log 2 := by
    rw [hz]; push_cast; rw [Real.log_pow, Real.log_pow]; ring
  have hr : Real.sqrt (Real.log ((z^k : ℕ) : ℝ)) ≤ (k : ℝ) := by
    rw [Real.sqrt_le_iff, hl]
    exact ⟨by positivity, mul_le_of_le_one_right (sq_nonneg _) (by linarith [Real.log_two_lt_d9])⟩
  have h := Behrend.roth_lower_bound (N := z^k)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  suffices Real.exp (4 * Real.sqrt (Real.log ((z^k : ℕ) : ℝ))) ≤ (z : ℝ)^8 by
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_left this (by positivity))
  have hz' : 0 < z := hz ▸ by positivity
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow,
    show Real.log z = (k:ℝ) * Real.log 2 by rw [hz, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]]
  norm_num only [Nat.cast_ofNat]
  nlinarith [Real.log_two_gt_d9]

private lemma budget {k z : ℕ} (hz : z = 2^k) (hz' : 1 < z) :
    ((z^k * z^k : ℕ) : ℝ) < Real.exp ((z^30 : ℕ) / ((z^21 : ℕ) : ℝ)) := by
  have hk : (k : ℝ) < z := by exact_mod_cast (hz ▸ Nat.lt_pow_self (n := k) (by decide : 1 < 2) : k < z)
  have h2 : (2 : ℝ) ≤ z := by exact_mod_cast hz'
  push_cast
  rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, show Real.log z = (k:ℝ) * Real.log 2 by
      rw [hz, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]]
  calc
    _ = 2 * (k:ℝ)^2 * Real.log 2 := by ring
    _ ≤ 2 * (k:ℝ)^2 := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
    _ < (z:ℝ) * (z:ℝ)^2 := by
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h2 (by gcongr) (by positivity) (by positivity)
    _ ≤ (z:ℝ)^30 / (z:ℝ)^21 := by
      rw [le_div_iff₀ (by positivity), show (z:ℝ) * z^2 * z^21 = z^24 by ring]
      exact pow_le_pow_right₀ (by linarith) (by decide)

private lemma colouring {k z : ℕ} (hz : z = 2^k) (hk : 0 < k) :
    ∃ red : Set ℕ, ThreeAPFree red ∧ ∀ a ∈ Finset.Icc 1 (z^k), ∀ d ∈ Finset.Icc 1 (z^k),
      (∀ i < z^300, a + i*d ≤ z^k) → ∃ i < z^300, a + i*d ∈ red := by
  have hz' : 1 < z := hz ▸ one_lt_pow₀ (by decide) hk.ne'
  let N := z^k
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨C, hC, hmany⟩ := spread hz hk
  obtain ⟨A, ha, hsize, hfree⟩ := rothNumberNat_spec N
  have hA : N ≤ #A * z^8 := hsize.symm ▸ behrend_size hz
  have hpos : 0 < #A := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hA; omega
  let I := Finset.Icc 1 N
  let line (w : ℕ × ℕ) := (Finset.range (z^300)).image fun i => w.1 + i*w.2
  let P := ((I ×ˢ I).image line).filter fun p => ∀ x ∈ p, x ≤ N
  let U := (Finset.univ : Finset (Grid k)) ×ˢ Finset.range (2*N)
  have hu : #U ≤ z^21 * (z^88 * #A) := by
    simp only [U, card_product, card_univ, Grid, Fintype.card_fun, ZMod.card, Fintype.card_fin, card_range]
    have hw : width ^ k ≤ z^100 := by rw [hz, pow_right_comm]; gcongr; decide
    exact (Nat.mul_le_mul hw (Nat.mul_le_mul hz' hA)).trans_eq (by ring)
  have hp : (#P : ℝ) < Real.exp ((z^30 : ℕ) / ((z^21 : ℕ) : ℝ)) := by
    have h : #P ≤ N * N := (card_filter_le _ _).trans (card_image_le.trans (by simp [I]))
    exact lt_of_le_of_lt (Nat.cast_le.mpr h) (budget hz hz')
  let H (p : Finset ℕ) (y : Grid k × ℕ) := ∃ x ∈ p, mark C N A x y
  have hs (S) (hS : separated S) (hn : #S < z^30) (p) (h : p ∈ P) :
      z^88 * #A ≤ #{y ∈ U | separated (insert y S) ∧ H p y} := by
    obtain ⟨hm, hb⟩ := mem_filter.mp h
    obtain ⟨⟨a,d⟩, hw, rfl⟩ := mem_image.mp hm
    refine supply hz hz' C ha S hS hn _ hb ?_
    rw [show line (a,d) = (Finset.range (z^300)).image (fun j => a+j*d) by rfl, Finset.image_image]
    exact hmany a d (mem_product.mp hw).2
  obtain ⟨S, hS, hhit⟩ := cover P U separated H (by simp [separated])
    (by simp [U, hN.ne']) (by positivity) (by positivity) hu hp (by
      intro S hS hn p h
      convert! hs S hS hn p h using 1
      congr 1; ext; simp)
  refine ⟨{x | ∃ y ∈ S, mark C N A x y}, ?_, ?_⟩
  · rintro x ⟨a, ha', hxa, x', hx', ex⟩ y ⟨b, hb, hyb, y', hy', ey⟩
      w ⟨c, hc, hwc, w', hw', ew⟩ e
    have h := hC x y w e
    rw [hxa, hyb, hwc] at h
    have hab := hS a ha' b hb c hc h
    have hcb := hS c hc b hb a ha' (by rwa [add_comm c.1])
    subst a c
    have := hfree hx' hy' hw' (by omega)
    omega
  · intro a ha' d hd hl
    have hm : line (a,d) ∈ P := mem_filter.mpr ⟨mem_image.mpr
      ⟨(a,d), mem_product.mpr ⟨ha',hd⟩, rfl⟩, by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact hl i (mem_range.mp hi)⟩
    obtain ⟨y, hy, x, hx, hyx⟩ := hhit _ hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨i, mem_range.mp hi, y, hy, hyx⟩

/- Convert between the public definition and progressions given by their terms. -/
private lemma mono_iff {N l : ℕ} (hl : 2 ≤ l) (c : Set.Icc 1 N → Fin 2) (b : Fin 2) :
    (∃ s : Finset (Set.Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧ ∀ x ∈ s, c x = b) ↔
    ∃ a d : ℕ, 0 < d ∧ ∀ i < l, ∃ x : Set.Icc 1 N, (x : ℕ) = a + i*d ∧ c x = b := by
  constructor
  · rintro ⟨s, ⟨a,d,hc,he⟩, h⟩
    refine ⟨a,d, ?_, fun i hi => ?_⟩
    · by_contra! hd
      have : d = 0 := by omega
      subst d
      rw [he] at hc
      have hh : ENat.card {x | ∃ i : ℕ, ∃ _ : (i : ℕ∞) < l, a + i • (0 : ℕ) = x} ≤ 1 := by
        rw [ENat.card_le_one_iff_subsingleton]
        exact ⟨by rintro ⟨_, i, _, rfl⟩ ⟨_, j, _, rfl⟩; simp⟩
      rw [hc] at hh
      have : l ≤ 1 := by exact_mod_cast hh
      omega
    · have hm : a + i*d ∈ {(s' : ℕ) | s' ∈ s} := by
        rw [he]
        exact ⟨i, by exact_mod_cast hi, by simp⟩
      obtain ⟨x,hx,e⟩ := hm
      exact ⟨x,e,h x hx⟩
  · rintro ⟨a,d,hd,h⟩
    choose f hf hcol using fun i : Fin l => h i i.isLt
    have hi : Injective f := by
      intro i j he
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel
        ((hf i).symm.trans ((congrArg Subtype.val he).trans (hf j))))
    let s := Finset.univ.image f
    refine ⟨s, ⟨a,d,?_,?_⟩, ?_⟩
    · change ENat.card (Subtype.val '' (s : Set (Set.Icc 1 N))) = l
      rw [ENat.card_image_of_injective _ _ Subtype.val_injective, ← Set.encard,
        Set.encard_coe_eq_coe_finsetCard]
      simp [s, card_image_of_injective _ hi]
    · ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact ⟨i.val, by exact_mod_cast i.isLt, by simp [hf]⟩
      · rintro ⟨i,hi,rfl⟩
        let j : Fin l := ⟨i, by exact_mod_cast hi⟩
        exact ⟨f j, mem_image_of_mem _ (mem_univ _), by simp [hf, j]⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hcol i

/-- Finitary van der Waerden via a Hales-Jewett line in a finite cube. -/
private lemma finite_vdw {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    (mixedMonoAPGuaranteeSet k r).Nonempty := by
  let m := max k r
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin m) (Fin 2)
  let N := 1 + ∑ _i : ι, m
  let pt (v : ι → Fin m) : Set.Icc 1 N :=
    ⟨1 + ∑ i, (v i).val, Nat.le_add_right _ _, Nat.add_le_add_left
      (Finset.sum_le_sum fun i _ => (v i).isLt.le) _⟩
  refine ⟨N, fun c => ?_⟩
  obtain ⟨l,b,hb⟩ := hι (fun v => c (pt v))
  let S := Finset.univ.filter fun i => l.idxFun i = none
  have hd : 0 < #S := Finset.card_pos.mpr ⟨l.proper.choose,
    mem_filter.mpr ⟨mem_univ _, l.proper.choose_spec⟩⟩
  let a := 1 + ∑ i, ((l.idxFun i).map Fin.val).getD 0
  have term (i : ℕ) (hi : i < m) :
      ∃ x : Set.Icc 1 N, (x : ℕ) = a + i * #S ∧ c x = b := by
    let j : Fin m := ⟨i,hi⟩
    refine ⟨pt (l j), ?_, hb j⟩
    have e (t : ι) : (l j t).val = ((l.idxFun t).map Fin.val).getD 0 +
        if l.idxFun t = none then i else 0 := by
      rw [Combinatorics.Line.coe_apply]
      cases l.idxFun t <;> simp [j]
    change 1 + ∑ t, (l j t).val = _
    simp_rw [e]
    rw [sum_add_distrib, ← Finset.sum_filter, sum_const, smul_eq_mul, ← add_assoc, mul_comm]
  fin_cases b
  · exact Or.inl ((mono_iff hk c 0).mpr ⟨a,#S,hd,fun i hi => term i (hi.trans_le (le_max_left _ _))⟩)
  · exact Or.inr ((mono_iff hr c 1).mpr ⟨a,#S,hd,fun i hi => term i (hi.trans_le (le_max_right _ _))⟩)

/-- Restrict the colouring directly to the least guaranteed interval. Nonemptiness
    of the guarantee set is needed here since the infimum is taken in ℕ. -/
private lemma discrete {m k r z : ℕ} (hm : 3 ≤ m) (hk : 0 < k)
    (hz : z = 2^k) (hr : z^300 ≤ r) : z^k < W m r := by
  have hz' : 1 < z := hz ▸ one_lt_pow₀ (by decide) hk.ne'
  have hr' : 2 ≤ r := (show 1 < z^300 from one_lt_pow₀ hz' (by decide)).trans_le hr
  have hw : W m r ∈ mixedMonoAPGuaranteeSet m r :=
    Nat.sInf_mem (finite_vdw (by omega) hr')
  obtain ⟨red, hfree, hhit⟩ := colouring hz hk
  by_contra! h
  let c : Set.Icc 1 (W m r) → Fin 2 := fun x => if (x : ℕ) ∈ red then 0 else 1
  rcases hw c with h₀ | h₁
  · obtain ⟨a,d,hd,hp⟩ := (mono_iff (by omega : 2 ≤ m) c 0).mp h₀
    have hx (i) (hi : i < m) : a + i*d ∈ red := by
      obtain ⟨x,hx,hc⟩ := hp i hi
      simpa [c, hx] using hc
    have := hfree (hx 0 (by omega)) (hx 1 (by omega)) (hx 2 (by omega)) (by ring)
    omega
  · obtain ⟨a,d,hd,hp⟩ := (mono_iff hr' c 1).mp h₁
    have hx (i) (hi : i < r) : (1 ≤ a+i*d ∧ a+i*d ≤ z^k) ∧ a+i*d ∉ red := by
      obtain ⟨x,he,hc⟩ := hp i hi
      rw [← he]
      exact ⟨⟨x.property.1, x.property.2.trans h⟩, by simpa [c] using hc⟩
    have ha := (hx 0 (by omega)).1
    have hd' := (hx 1 (by omega)).1
    obtain ⟨i,hi,hrd⟩ := hhit a (Finset.mem_Icc.mpr (by simpa using ha)) d
      (Finset.mem_Icc.mpr (by omega)) (fun i hi => (hx i (hi.trans_le hr)).1.2)
    exact (hx i (hi.trans_le hr)).2 hrd

/-- Interpolate the integer parameters. The construction gives a constant
    multiple of the square of the logarithm in the exponent. -/
private lemma lower {m : ℕ} (hm : 3 ≤ m) :
    ∀ᶠ r : ℕ in atTop, Real.exp (1/1000000 * (Real.log r)^2) ≤ (W m r : ℝ) := by
  filter_upwards [eventually_ge_atTop (2^300 : ℕ)] with r hr
  have hb : 1 < (2:ℕ)^300 := one_lt_pow₀ (by decide) (by decide)
  have hr' : 1 < r := hb.trans_le hr
  let k := Nat.log (2^300) r
  have hk : 0 < k := Nat.log_pos hb hr
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hrp : (1:ℝ) < r := by exact_mod_cast hr'
  have hu : Real.log r ≤ 600 * (k : ℝ) := by
    have h : (r:ℝ) ≤ ((2:ℝ)^300)^(k+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self hb r).le
    have ht := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at ht
    push_cast at ht
    nlinarith [Real.log_two_lt_d9]
  have hh : (2^k)^300 ≤ r := by rw [pow_right_comm]; exact Nat.pow_log_le_self _ (by omega)
  refine le_trans ?_ (Nat.cast_le (α := ℝ) |>.mpr (discrete hm hk rfl hh).le)
  push_cast
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow, Real.log_pow]
  have hsq := pow_le_pow_left₀ (Real.log_nonneg hrp.le) hu 2
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (sq_nonneg (k:ℝ))]

private lemma log_large (t : ℝ) : ∀ᶠ r : ℕ in atTop, t ≤ Real.log r :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop t)

private lemma dominates {m : ℕ} (hm : 3 ≤ m) (d : ℕ) :
    ∀ᶠ r : ℕ in atTop, (r : ℝ)^d ≤ W m r := by
  filter_upwards [lower hm, log_large (1000000 * d), eventually_gt_atTop 1] with r h hl hr
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  apply le_trans _ h
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_right hl (Real.log_nonneg hr'.le)]

private lemma no_polynomial {m : ℕ} (hm : 3 ≤ m) (d : ℕ) :
    ¬ (fun r => (W m r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ d := by
  intro h
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨r,hr,hc',hd,hpos⟩ := (hc.and ((tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop c)).and ((dominates hm (d+1)).and (eventually_gt_atTop 0)))).exists
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_pow] at hr
  rw [pow_succ, mul_comm] at hd
  exact (not_lt_of_ge (hd.trans hr)) (mul_lt_mul_of_pos_right hc' (by positivity))

theorem green_14_lower_bound_hunter :
    ∃ c : ℝ, 0 < c ∧ ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
    (fun (r : ℕ) => Real.exp (c * (Real.log r)^(2 - o r))) =O[atTop] (fun r => (W 3 r : ℝ)) := by
  refine ⟨1/1000000, by norm_num, fun _ => 0, tendsto_const_nhds, Asymptotics.IsBigO.of_bound 1 ?_⟩
  filter_upwards [lower le_rfl] with r h
  simpa [Real.norm_eq_abs, Real.rpow_two, abs_of_pos (Real.exp_pos _)] using h

theorem green_14_lower_bound_green :
    ∃ c : ℝ, 0 < c ∧ ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
    (fun (r : ℕ) => Real.exp (c * (Real.log r)^(4/3 - o r))) =O[atTop] fun r => (W 3 r : ℝ) := by
  refine ⟨1/1000000, by norm_num, fun _ => 0, tendsto_const_nhds, Asymptotics.IsBigO.of_bound 1 ?_⟩
  filter_upwards [lower le_rfl, log_large 1] with r h hr
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Nat.abs_cast, one_mul, sub_zero]
  refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))) h
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)

theorem green_14_lower_bound_brown_landman_robertson :
    (fun (r : ℕ) => (r : ℝ)^(2 - 1 / Real.log (Real.log r))) =O[atTop] (fun r => (W 3 r : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [dominates le_rfl 2, log_large 1, eventually_ge_atTop 1] with r h hl hr
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Nat.abs_cast, one_mul]
  apply le_trans _ h
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
    (sub_le_self _ (one_div_nonneg.mpr (Real.log_nonneg hl)))

theorem green_14_lower_bound_li_shu :
    (fun (r : ℕ) => ((r : ℝ) / Real.log r)^2) =O[atTop] (fun r => (W 3 r : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [dominates le_rfl 2, log_large 1] with r h hl
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ((r : ℝ) / Real.log r)), Nat.abs_cast, one_mul]
  exact (pow_le_pow_left₀ (by positivity) (div_le_self (Nat.cast_nonneg _) hl) 2).trans h

theorem green_14_quadratic :
    ¬ (fun r => (W 3 r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ 2 := by
  exact no_polynomial le_rfl 2

theorem green_14_polynomial_k_eq_3 :
    ¬ ∃ d : ℕ, (fun r => (W 3 r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ d := by
  exact fun ⟨d,h⟩ => no_polynomial le_rfl d h

theorem green_14_polynomial :
    ¬ ∀ k ≥ 4, ∃ d : ℕ, (fun r => (W k r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ d := by
  intro h
  obtain ⟨d,hd⟩ := h 4 le_rfl
  exact no_polynomial (by decide : 3 ≤ 4) d hd

end Green14
