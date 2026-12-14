/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib
meta import Lean

@[expose] public section

set_option linter.unusedVariables false
namespace Kourovka.Problem16_22

def E (n : ℕ) (A : Type*) [CommRing A] : Subgroup (Matrix.SpecialLinearGroup (Fin n) A) :=
  Subgroup.closure
    {M | ∃ i j : Fin n, i ≠ j ∧ ∃ c : A,
      (M : Matrix (Fin n) (Fin n) A) = Matrix.transvection i j c}

end Kourovka.Problem16_22

namespace ReferenceClaims

def claim1 (_ :
    ∀ n : ℕ, 3 ≤ n → Kourovka.Problem16_22.E n (LaurentPolynomial ℤ) = ⊤
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Kourovka.Problem16_22.E
  Lean.logInfo m!"Kourovka.Problem16_22.E : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"Kourovka.Problem16_22.kourovka_16_22.variants.suslin : {info.type.bindingDomain!}"
