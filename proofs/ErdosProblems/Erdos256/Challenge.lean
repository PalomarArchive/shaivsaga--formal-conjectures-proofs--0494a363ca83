module
public import Mathlib
@[expose] public section
open Polynomial Metric Filter Real
open scoped Asymptotics
namespace Erdos256
local notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)
noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1)
noncomputable def fStar (n : ℕ) : ℝ :=
  sInf {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ StrictMono a ∧ M = supNorm a}
theorem log_fStar_isBigO_sqrt :
    (fun n ↦ log (fStar n)) ≪ (fun n ↦ ((n : ℝ) * log n) ^ (1 / 2 : ℝ)) := by sorry
end Erdos256
