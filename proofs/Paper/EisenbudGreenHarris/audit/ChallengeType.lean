module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MvPolynomial.hilbertFunction
  Lean.logInfo m!"MvPolynomial.hilbertFunction : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MvPolynomial.IsMonomialIdeal
  Lean.logInfo m!"MvPolynomial.IsMonomialIdeal : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MvPolynomial.IsLexIdeal
  Lean.logInfo m!"MvPolynomial.IsLexIdeal : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MvPolynomial.purePowersIdeal
  Lean.logInfo m!"MvPolynomial.purePowersIdeal : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `EisenbudGreenHarris.eisenbud_green_harris.variants.macaulay
  Lean.logInfo m!"EisenbudGreenHarris.eisenbud_green_harris.variants.macaulay : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `EisenbudGreenHarris.eisenbud_green_harris.variants.clements_lindstrom
  Lean.logInfo m!"EisenbudGreenHarris.eisenbud_green_harris.variants.clements_lindstrom : {info.type}"
