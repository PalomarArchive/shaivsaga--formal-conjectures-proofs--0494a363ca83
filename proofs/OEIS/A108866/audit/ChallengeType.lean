module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA108866.ratExpression
  Lean.logInfo m!"OeisA108866.ratExpression : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA108866.conjecture.variants.prime_direction
  Lean.logInfo m!"OeisA108866.conjecture.variants.prime_direction : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA108866.odd_num_of_even
  Lean.logInfo m!"OeisA108866.odd_num_of_even : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA108866.conjecture.variants.even_exclusion
  Lean.logInfo m!"OeisA108866.conjecture.variants.even_exclusion : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA108866.three_not_dvd_num
  Lean.logInfo m!"OeisA108866.three_not_dvd_num : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA108866.conjecture.variants.multiple_three_exclusion
  Lean.logInfo m!"OeisA108866.conjecture.variants.multiple_three_exclusion : {info.type}"
