module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA2426.a
  Lean.logInfo m!"OeisA2426.a : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA2426.conjecture.variants.prime_dilation
  Lean.logInfo m!"OeisA2426.conjecture.variants.prime_dilation : {info.type}"
