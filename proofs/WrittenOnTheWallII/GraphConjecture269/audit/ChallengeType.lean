module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.IsTotalDominating
  Lean.logInfo m!"SimpleGraph.IsTotalDominating : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.totalDominationNumber
  Lean.logInfo m!"SimpleGraph.totalDominationNumber : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.distAvgSet
  Lean.logInfo m!"SimpleGraph.distAvgSet : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `WrittenOnTheWallII.GraphConjecture269.conjecture269
  Lean.logInfo m!"WrittenOnTheWallII.GraphConjecture269.conjecture269 : {info.type}"
