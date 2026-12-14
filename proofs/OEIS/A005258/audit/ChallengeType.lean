module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA5258.aperyPoly
  Lean.logInfo m!"OeisA5258.aperyPoly : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA5258.conjecture.variants.prime_power
  Lean.logInfo m!"OeisA5258.conjecture.variants.prime_power : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA5258.conjecture.variants.two_pow
  Lean.logInfo m!"OeisA5258.conjecture.variants.two_pow : {info.type}"
