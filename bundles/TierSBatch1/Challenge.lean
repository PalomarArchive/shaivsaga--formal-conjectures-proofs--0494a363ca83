module
public import Mathlib
@[expose] public section
section Green14HunterVDW
variable {α : Type*} [AddCommMonoid α]
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d
open Filter Set Topology
namespace Green14
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)
theorem green_14_lower_bound_hunter :
    ∃ c : ℝ, 0 < c ∧ ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
    (fun (r : ℕ) => Real.exp (c * (Real.log r)^(2 - o r))) =O[atTop] (fun r => (W 3 r : ℝ)) := by
  sorry
theorem green_14_lower_bound_green :
    ∃ c : ℝ, 0 < c ∧ ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
    (fun (r : ℕ) => Real.exp (c * (Real.log r)^(4/3 - o r))) =O[atTop] fun r => (W 3 r : ℝ) := by
  sorry
theorem green_14_lower_bound_brown_landman_robertson :
    (fun (r : ℕ) => (r : ℝ)^(2 - 1 / Real.log (Real.log r))) =O[atTop] (fun r => (W 3 r : ℝ)) := by
  sorry
theorem green_14_lower_bound_li_shu :
    (fun (r : ℕ) => ((r : ℝ) / Real.log r)^2) =O[atTop] (fun r => (W 3 r : ℝ)) := by
  sorry
theorem green_14_quadratic :
    ¬ (fun r => (W 3 r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ 2 := by
  sorry
theorem green_14_polynomial_k_eq_3 :
    ¬ ∃ d : ℕ, (fun r => (W 3 r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ d := by
  sorry
theorem green_14_polynomial :
    ¬ ∀ k ≥ 4, ∃ d : ℕ, (fun r => (W k r : ℝ)) =O[atTop] fun r => (r : ℝ) ^ d := by
  sorry
end Green14
end Green14HunterVDW
section Kourovka16_22
namespace Kourovka.Problem16_22
def E (n : ℕ) (A : Type*) [CommRing A] : Subgroup (Matrix.SpecialLinearGroup (Fin n) A) :=
  Subgroup.closure
    {M | ∃ i j : Fin n, i ≠ j ∧ ∃ c : A,
      (M : Matrix (Fin n) (Fin n) A) = Matrix.transvection i j c}
theorem kourovka_16_22.variants.suslin :
    ∀ n : ℕ, 3 ≤ n → E n (LaurentPolynomial ℤ) = ⊤ := by
  sorry
end Kourovka.Problem16_22
end Kourovka16_22
section GraphConjecture184
namespace SimpleGraph
def graphSquare {α : Type*} (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm.symm _ _ := fun ⟨hne, hd⟩ => ⟨hne.symm, by rwa [edist_comm]⟩
  loopless.irrefl v := by simp
variable {α : Type*} [Fintype α] [DecidableEq α]
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)
end SimpleGraph
namespace WrittenOnTheWallII.GraphConjecture184
open SimpleGraph
open scoped Classical in
theorem conjecture184 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let H := graphSquare G
      let B := Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices
      (H.maxDegree : ℝ) +
          2 * ((∑ u ∈ B, ∑ v, (H.dist u v : ℝ)) / (B.card * (Fintype.card α - 1))) ≤
        Ls G + b G := by
  sorry
end WrittenOnTheWallII.GraphConjecture184
end GraphConjecture184
section MargulisHuangShi
open Matrix
open scoped MatrixGroups
section DiagonalSubgroups
variable (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R]
def Matrix.GeneralLinearGroup.diagonalHom : (n → Rˣ) →* GeneralLinearGroup n R where
  toFun := fun d ↦ ⟨Matrix.diagonal (fun i ↦ d i), Matrix.diagonal (fun i ↦ (d i).inv), by simp, by simp⟩
  map_mul' x y := by ext; simp [-mul_diagonal, -diagonal_mul]
  map_one' := by ext; simp
def Matrix.GeneralLinearGroup.diagonalSubgroup : Subgroup (GeneralLinearGroup n R) :=
  Subgroup.map (Matrix.GeneralLinearGroup.diagonalHom n R) ⊤
def Matrix.SpecialLinearGroup.diagonalSubgroup : Subgroup (SpecialLinearGroup n R) :=
  (Matrix.GeneralLinearGroup.diagonalSubgroup n R).comap Matrix.SpecialLinearGroup.toGL
end DiagonalSubgroups
namespace Margulis
open Matrix SpecialLinearGroup
open scoped MatrixGroups Polynomial LaurentSeries
universe u
section FunctionFieldDiagonalOrbit
variable (F : Type u) [Field F] [Fintype F]
noncomputable def polyToLaurent : F[X] →+* F⸨X⸩ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) 1)
theorem huang_shi_theorem_1_2
    (hchar : ringChar F ∈ ({3, 5, 7, 11} : Finset ℕ)) :
    ∃ z : SL(4, F⸨X⸩) ⧸ (  Matrix.SpecialLinearGroup.map
    (polyToLaurent F)).range,
      IsCompact (closure (MulAction.orbit (diagonalSubgroup (Fin 4) (F⸨X⸩)) z)) ∧
      ¬ IsClosed (MulAction.orbit (diagonalSubgroup (Fin 4) (F⸨X⸩)) z) := by
  sorry
end FunctionFieldDiagonalOrbit
end Margulis
end MargulisHuangShi
section EisenbudGreenHarris
namespace MvPolynomial
variable {n : ℕ} {k : Type*} [Field k]
noncomputable def hilbertFunction (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) : ℕ :=
  Module.finrank k ↥(Submodule.restrictScalars k I ⊓ homogeneousSubmodule (Fin n) k d)
def IsMonomialIdeal (I : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  ∃ s : Set (Fin n →₀ ℕ), I = Ideal.span ((fun u => monomial u (1 : k)) '' s)
def IsLexIdeal (L : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  IsMonomialIdeal L ∧ ∀ u v : Fin n →₀ ℕ, u.degree = v.degree → toLex v < toLex u →
    monomial v (1 : k) ∈ L → monomial u (1 : k) ∈ L
noncomputable def purePowersIdeal {c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ) :
    Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun i : Fin c => (X (Fin.castLE hc i) : MvPolynomial (Fin n) k) ^ d i)
end MvPolynomial
open MvPolynomial
namespace EisenbudGreenHarris
attribute [local instance] MvPolynomial.gradedAlgebra
variable {n : ℕ} {k : Type*} [Field k]
theorem eisenbud_green_harris.variants.macaulay (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k)) :
    ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction L e := by
  sorry
theorem eisenbud_green_harris.variants.clements_lindstrom {c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ)
    (hd : Monotone d) (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k)) (hIp : purePowersIdeal hc d ≤ I) :
    ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e := by
  sorry
end EisenbudGreenHarris
end EisenbudGreenHarris
section Green56U3CharTwo
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p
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
theorem green_56.variants.s_two_char_two :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (f : 𝔽 2 n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ 3 ≤ gowersNormPow 3 f →
          ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
            c * δ ^ C ≤ phaseCorrelation 2 n f P := by
  sorry
end Green56
end Green56U3CharTwo
section TightClosureBrennerMonsky
namespace TightClosure
def frobeniusBracketPower {R : Type*} [CommRing R] (p : ℕ) (I : Ideal R) (e : ℕ) : Ideal R :=
  Ideal.span ((fun a : R => a ^ (p ^ e)) '' (I : Set R))
def nonMinimalPrimeMultipliers (R : Type*) [CommRing R] : Set R :=
  {c : R | ∀ P ∈ minimalPrimes R, c ∉ P}
def InTightClosure {R : Type*} [CommRing R] (p : ℕ) (I : Ideal R) (x : R) : Prop :=
  ∃ c ∈ nonMinimalPrimeMultipliers R,
    ∀ᶠ e : ℕ in Filter.atTop, c * x ^ (p ^ e) ∈ frobeniusBracketPower p I e
theorem brenner_monsky_tight_closure_localization :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
        [CharP R p] (I : Ideal R) (S : Submonoid R), (0 : R) ∉ S →
        {z : Localization S |
          InTightClosure p (Ideal.map (algebraMap R (Localization S)) I) z} =
        (Ideal.span (algebraMap R (Localization S) '' {x : R | InTightClosure p I x}) :
          Set (Localization S)) := by
  sorry
end TightClosure
end TightClosureBrennerMonsky
