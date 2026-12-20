module
public import Mathlib
@[expose] public section
open Filter Real
namespace Erdos961
noncomputable def Erdos961Prop (k n : ℕ) : Prop :=
  ∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ i ∈ Nat.smoothNumbers (k + 1)
noncomputable def f (k : ℕ) : ℕ :=
  if 0 < k then sInf {n | Erdos961Prop k n} else 0
theorem erdos_961.variants.erdos_upper_bound :
    ∀ᶠ k in atTop, f k < 3 * k / log k := by sorry
end Erdos961
