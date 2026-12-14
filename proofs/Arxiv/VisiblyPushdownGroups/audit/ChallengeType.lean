module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPA.Step
  Lean.logInfo m!"VPA.Step : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPA.Run
  Lean.logInfo m!"VPA.Run : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPA.accepts
  Lean.logInfo m!"VPA.accepts : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Language.IsVPLOver
  Lean.logInfo m!"Language.IsVPLOver : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.letterVal
  Lean.logInfo m!"VPLGroups.letterVal : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.letterInv
  Lean.logInfo m!"VPLGroups.letterInv : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.proj
  Lean.logInfo m!"VPLGroups.proj : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.preimage
  Lean.logInfo m!"VPLGroups.preimage : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `VPLGroups.IsSymmetric
  Lean.logInfo m!"VPLGroups.IsSymmetric : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `VPLGroups.isRegular_preimage_of_isVPLOver_of_not_isSymmetric
  Lean.logInfo m!"VPLGroups.isRegular_preimage_of_isVPLOver_of_not_isSymmetric : {info.type}"
