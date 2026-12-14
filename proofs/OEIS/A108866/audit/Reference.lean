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

namespace OeisA108866

noncomputable def ratExpression (n : ℕ) : ℚ :=
  if n > 0 then
    (-2 : ℚ) / (n : ℚ) + ∑ i ∈ (Finset.range n), (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)
  else
    0

end OeisA108866

namespace ReferenceClaims

def claim1 (_ :
    ∀ {p : ℕ} (hp : 3 < p) (hprime : p.Prime), (OeisA108866.ratExpression p).num ≡ 0 [ZMOD (p ^ 2 : ℤ)]
    ) : Unit := ()

def claim2 (_ :
    ∀ {n : ℕ} (hn : 0 < n) (he : Even n), Odd (OeisA108866.ratExpression n).num
    ) : Unit := ()

def claim3 (_ :
    ∀ {n : ℕ} (hn : 0 < n) (he : Even n), ¬ (OeisA108866.ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)]
    ) : Unit := ()

def claim4 (_ :
    ∀ {n : ℕ} (hn : 3 < n) (hd : 3 ∣ n), ¬ (3 : ℤ) ∣ (OeisA108866.ratExpression n).num
    ) : Unit := ()

def claim5 (_ :
    ∀ {n : ℕ} (hn : 3 < n) (hd : 3 ∣ n), ¬ (OeisA108866.ratExpression n).num ≡ 0 [ZMOD (n ^ 2 : ℤ)]
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA108866.ratExpression
  Lean.logInfo m!"OeisA108866.ratExpression : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"OeisA108866.conjecture.variants.prime_direction : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim2
  Lean.logInfo m!"OeisA108866.odd_num_of_even : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim3
  Lean.logInfo m!"OeisA108866.conjecture.variants.even_exclusion : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim4
  Lean.logInfo m!"OeisA108866.three_not_dvd_num : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim5
  Lean.logInfo m!"OeisA108866.conjecture.variants.multiple_three_exclusion : {info.type.bindingDomain!}"
