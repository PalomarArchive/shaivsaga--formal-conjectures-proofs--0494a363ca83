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

namespace OeisA259667

open Nat

def a (n : ℕ) : ℕ :=
  _root_.catalan n % 6

end OeisA259667

namespace ReferenceClaims

def claim1 (_ :
    ∀ (k : ℕ), OeisA259667.a (2 ^ k - 1) = if 2 ∈ Nat.digits 3 (2 ^ k - 1) then 3 else if k = 0 ∨ Odd k then 1 else 5
    ) : Unit := ()

def claim2 (_ :
    ((∀ k : ℕ, OeisA259667.a (2 ^ k - 1) = 1 ↔ k = 0 ∨ k = 1 ∨ k = 5) ∧
      (∀ k : ℕ, OeisA259667.a (2 ^ k - 1) = 5 ↔ k = 2 ∨ k = 8)) ↔
      ∀ k : ℕ, 8 < k → 2 ∈ Nat.digits 3 (2 ^ k - 1)
    ) : Unit := ()

def claim3 (_ :
    ∀ (u m : ℕ), ((Finset.range (2 * 3 ^ m)).filter (fun i => OeisA259667.a (2 ^ (u + i) - 1) ≠ 3)).card ≤ 2 ^ (m + 1)
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA259667.a
  Lean.logInfo m!"OeisA259667.a : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"OeisA259667.mersenne_residue : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim2
  Lean.logInfo m!"OeisA259667.conjectures_iff_ternary : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim3
  Lean.logInfo m!"OeisA259667.exceptional_count : {info.type.bindingDomain!}"
