/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Mathlib
meta import Lean

@[expose] public section

set_option linter.unusedVariables false

/-!
# Independently elaborated reference propositions

The reference imports only Mathlib. Each declaration below is a proposition,
so the statement comparison requires no assumption of its truth.
-/

namespace OeisA2426

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k

def referenceClaim1 : Prop :=
  ∀ (p m : ℕ)
    (hp : p.Prime) (h : 3 < p),
    a (m * p) ≡ a m [MOD p ^ 2]

end OeisA2426

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA2426.a
  Lean.logInfo m!"OeisA2426.a : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA2426.referenceClaim1
  Lean.logInfo m!"OeisA2426.conjecture.variants.prime_dilation : {info.value}"
