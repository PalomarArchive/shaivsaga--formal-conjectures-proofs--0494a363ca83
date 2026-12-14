module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Set.IsAPOfLengthWith
  Lean.logInfo m!"Set.IsAPOfLengthWith : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Set.IsAPOfLength
  Lean.logInfo m!"Set.IsAPOfLength : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green14.mixedMonoAPGuaranteeSet
  Lean.logInfo m!"Green14.mixedMonoAPGuaranteeSet : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Green14.W
  Lean.logInfo m!"Green14.W : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Green14.green_14_lower_bound_hunter
  Lean.logInfo m!"Green14.green_14_lower_bound_hunter : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Green14.green_14_lower_bound_green
  Lean.logInfo m!"Green14.green_14_lower_bound_green : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Green14.green_14_lower_bound_brown_landman_robertson
  Lean.logInfo m!"Green14.green_14_lower_bound_brown_landman_robertson : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Green14.green_14_lower_bound_li_shu
  Lean.logInfo m!"Green14.green_14_lower_bound_li_shu : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Green14.green_14_quadratic
  Lean.logInfo m!"Green14.green_14_quadratic : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Green14.green_14_polynomial_k_eq_3
  Lean.logInfo m!"Green14.green_14_polynomial_k_eq_3 : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Green14.green_14_polynomial
  Lean.logInfo m!"Green14.green_14_polynomial : {info.type}"
