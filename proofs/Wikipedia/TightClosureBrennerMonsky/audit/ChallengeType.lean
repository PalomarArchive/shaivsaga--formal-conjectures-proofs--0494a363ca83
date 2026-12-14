module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `TightClosure.frobeniusBracketPower
  Lean.logInfo m!"TightClosure.frobeniusBracketPower : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `TightClosure.nonMinimalPrimeMultipliers
  Lean.logInfo m!"TightClosure.nonMinimalPrimeMultipliers : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `TightClosure.InTightClosure
  Lean.logInfo m!"TightClosure.InTightClosure : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `TightClosure.brenner_monsky_tight_closure_localization
  Lean.logInfo m!"TightClosure.brenner_monsky_tight_closure_localization : {info.type}"
