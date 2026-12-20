module

public import PalomarShot3.DenseHalfK4Free_Below0671
public import PalomarShot3.W5Extremal
public import PalomarShot3.FrobergConjecture_AnickThreeVars

public section

namespace Arxiv.«2611.07082»

theorem C_cert_lt_0671 : (Game7.FinalClosure.C_cert : ℝ) < 671 / 10000 :=
  C_cert_lt_0671_proof

theorem k4_free_balanced_bipartition_below_0671 (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (Game7.FinalClosure.C_cert + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (Game7.FinalClosure.C_cert + ε) * n ^ 2 :=
  k4_free_balanced_bipartition_below_0671_proof ε hε

theorem k4_free_balanced_bipartition_0671 :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (671 / 10000 : ℝ) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (671 / 10000 : ℝ) * n ^ 2 :=
  k4_free_balanced_bipartition_0671_proof

end Arxiv.«2611.07082»

namespace Game7.Round3

open Arxiv.«2611.07082»
open scoped Classical

theorem w5_exact_upper :
    ∀ m : ℕ, ∃ A : Finset (Fin (114 * m)),
      A = w5Cut m ∧ A.card = 57 * m ∧ Aᶜ.card = 57 * m ∧
      |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      innerEdges (w5BlowUp m) A = 0 ∧ innerEdges (w5BlowUp m) Aᶜ = 850 * m ^ 2 ∧
      (innerEdges (w5BlowUp m) Aᶜ : ℝ) = (425 / 6498 : ℝ) * ((114 * m : ℕ) : ℝ) ^ 2 :=
  w5_exact_upper_proof

theorem w5_exact_lower :
    ∀ (m : ℕ) (A : Finset (Fin (114 * m))), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 →
      850 * m ^ 2 ≤ max (innerEdges (w5BlowUp m) A) (innerEdges (w5BlowUp m) Aᶜ) :=
  w5_exact_lower_proof

theorem w5_asymptotic_sharp :
    ∀ b : ℝ, b < 425 / 6498 →
      ¬ (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
          (innerEdges G A : ℝ) ≤ (b + ε) * n ^ 2 ∧
          (innerEdges G Aᶜ : ℝ) ≤ (b + ε) * n ^ 2) :=
  w5_asymptotic_sharp_proof

end Game7.Round3

namespace FrobergConjecture

theorem anick_three_variables
    (K : Type*) [Field K] [Infinite K]
    (n r : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j) :
    ∃ f : Fin r → MvPolynomial (Fin n) K,
      (∀ j, (f j).IsHomogeneous (d j)) ∧
      ∀ t : ℕ,
        quotientHilbertFunction (Ideal.span (Set.range f)) t =
          frobergTruncatedCoeff n d t :=
  anick_three_variables_proof K n r hn1 hn3 d hd

end FrobergConjecture
