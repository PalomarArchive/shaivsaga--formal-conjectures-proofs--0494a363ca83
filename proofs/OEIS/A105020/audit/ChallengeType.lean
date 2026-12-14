module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA105020.triangularNumber
  Lean.logInfo m!"OeisA105020.triangularNumber : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA105020.antidiagonalIndex
  Lean.logInfo m!"OeisA105020.antidiagonalIndex : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA105020.a
  Lean.logInfo m!"OeisA105020.a : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA105020.conjecture.variants.prime_half
  Lean.logInfo m!"OeisA105020.conjecture.variants.prime_half : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA105020.conjecture.variants.iff_goldbach
  Lean.logInfo m!"OeisA105020.conjecture.variants.iff_goldbach : {info.type}"
