module
public import Mathlib
@[expose] public section
namespace MvPolynomial
variable {n : ℕ} {k : Type*} [Field k]
noncomputable def hilbertFunction (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) : ℕ :=
  Module.finrank k ↥(Submodule.restrictScalars k I ⊓ homogeneousSubmodule (Fin n) k d)
end MvPolynomial
namespace FrobergConjecture
def frobergRawCoeff (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (t : ℕ) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
    if ∑ j ∈ S, d j ≤ t then
      (-1 : ℤ) ^ S.card *
        (Nat.choose (n + (t - ∑ j ∈ S, d j) - 1) (t - ∑ j ∈ S, d j) : ℤ)
    else 0
def frobergTruncatedCoeff (n : ℕ) {r : ℕ} (d : Fin r → ℕ) (t : ℕ) : ℕ :=
  if ∀ u ≤ t, 0 < frobergRawCoeff n d u then (frobergRawCoeff n d t).toNat else 0
noncomputable def quotientHilbertFunction {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (t : ℕ) : ℕ :=
  Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K t) -
    MvPolynomial.hilbertFunction I t
theorem anick_three_variables
    (K : Type*) [Field K] [Infinite K]
    (n r : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j) :
    ∃ f : Fin r → MvPolynomial (Fin n) K,
      (∀ j, (f j).IsHomogeneous (d j)) ∧
      ∀ t : ℕ,
        quotientHilbertFunction (Ideal.span (Set.range f)) t =
          frobergTruncatedCoeff n d t := by sorry
end FrobergConjecture
