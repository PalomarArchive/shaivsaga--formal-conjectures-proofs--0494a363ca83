module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA259667.a
  Lean.logInfo m!"OeisA259667.a : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA259667.mersenne_residue
  Lean.logInfo m!"OeisA259667.mersenne_residue : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA259667.conjectures_iff_ternary
  Lean.logInfo m!"OeisA259667.conjectures_iff_ternary : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA259667.exceptional_count
  Lean.logInfo m!"OeisA259667.exceptional_count : {info.type}"
