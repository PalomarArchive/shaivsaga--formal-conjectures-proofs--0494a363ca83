module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `NiemenmaaConjecture.loopMltGroup
  Lean.logInfo m!"NiemenmaaConjecture.loopMltGroup : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `NiemenmaaConjecture.loopInnGroup
  Lean.logInfo m!"NiemenmaaConjecture.loopInnGroup : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `NiemenmaaConjecture.loopCenter
  Lean.logInfo m!"NiemenmaaConjecture.loopCenter : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `NiemenmaaConjecture.IsCentrallyNilpotentLoopLe
  Lean.logInfo m!"NiemenmaaConjecture.IsCentrallyNilpotentLoopLe : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `NiemenmaaConjecture.csorgo_abelian_inner_mapping_class_three
  Lean.logInfo m!"NiemenmaaConjecture.csorgo_abelian_inner_mapping_class_three : {info.type}"
