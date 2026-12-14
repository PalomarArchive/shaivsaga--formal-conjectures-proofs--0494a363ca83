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

namespace OeisA5258

open Polynomial

noncomputable def aperyPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (((n.choose k) ^ 2 * ((n + k).choose k) : ℕ) : ℚ) * X ^ k

end OeisA5258

namespace ReferenceClaims

def claim1 (_ :
    ∀ (p r : ℕ) (hp : p.Prime) (hr : 0 < r) (hw : ¬ 2 ^ p ≡ 2 [MOD p ^ 2]), Irreducible (OeisA5258.aperyPoly (p ^ r))
    ) : Unit := ()

def claim2 (_ :
    ∀ (r : ℕ) (hr : 0 < r), Irreducible (OeisA5258.aperyPoly (2 ^ r))
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA5258.aperyPoly
  Lean.logInfo m!"OeisA5258.aperyPoly : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"OeisA5258.conjecture.variants.prime_power : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim2
  Lean.logInfo m!"OeisA5258.conjecture.variants.two_pow : {info.type.bindingDomain!}"
