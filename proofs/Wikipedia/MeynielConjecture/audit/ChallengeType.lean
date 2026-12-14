module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.Step
  Lean.logInfo m!"MeynielConjecture.Step : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.CopsCatchWithin
  Lean.logInfo m!"MeynielConjecture.CopsCatchWithin : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.CopsWin
  Lean.logInfo m!"MeynielConjecture.CopsWin : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.copNumber
  Lean.logInfo m!"MeynielConjecture.copNumber : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.affineOn
  Lean.logInfo m!"MeynielConjecture.affineOn : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `MeynielConjecture.affineGraph
  Lean.logInfo m!"MeynielConjecture.affineGraph : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `MeynielConjecture.meyniel_conjecture.variants.girth_five_lower_bound
  Lean.logInfo m!"MeynielConjecture.meyniel_conjecture.variants.girth_five_lower_bound : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `MeynielConjecture.meyniel_conjecture.variants.affine_exact
  Lean.logInfo m!"MeynielConjecture.meyniel_conjecture.variants.affine_exact : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `MeynielConjecture.meyniel_conjecture.variants.all_orders
  Lean.logInfo m!"MeynielConjecture.meyniel_conjecture.variants.all_orders : {info.type}"
