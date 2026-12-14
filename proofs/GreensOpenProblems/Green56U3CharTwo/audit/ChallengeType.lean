module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `𝔽
  Lean.logInfo m!"𝔽 : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `multiplicativeDerivative
  Lean.logInfo m!"multiplicativeDerivative : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green56.iterDeriv
  Lean.logInfo m!"Green56.iterDeriv : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green56.gowersNormPow
  Lean.logInfo m!"Green56.gowersNormPow : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green56.phaseCorrelation
  Lean.logInfo m!"Green56.phaseCorrelation : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Green56.green_56.variants.s_two_char_two
  Lean.logInfo m!"Green56.green_56.variants.s_two_char_two : {info.type}"
