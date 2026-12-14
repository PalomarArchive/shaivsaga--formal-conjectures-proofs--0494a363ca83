module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Matrix.GeneralLinearGroup.diagonalHom
  Lean.logInfo m!"Matrix.GeneralLinearGroup.diagonalHom : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Matrix.GeneralLinearGroup.diagonalSubgroup
  Lean.logInfo m!"Matrix.GeneralLinearGroup.diagonalSubgroup : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Matrix.SpecialLinearGroup.diagonalSubgroup
  Lean.logInfo m!"Matrix.SpecialLinearGroup.diagonalSubgroup : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Margulis.polyToLaurent
  Lean.logInfo m!"Margulis.polyToLaurent : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Margulis.huang_shi_theorem_1_2
  Lean.logInfo m!"Margulis.huang_shi_theorem_1_2 : {info.type}"
