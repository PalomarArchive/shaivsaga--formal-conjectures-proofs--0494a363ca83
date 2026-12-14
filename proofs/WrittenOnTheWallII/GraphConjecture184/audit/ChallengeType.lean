module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.graphSquare
  Lean.logInfo m!"SimpleGraph.graphSquare : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.maxEccentricityVertices
  Lean.logInfo m!"SimpleGraph.maxEccentricityVertices : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.Ls
  Lean.logInfo m!"SimpleGraph.Ls : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.largestInducedBipartiteSubgraphSize
  Lean.logInfo m!"SimpleGraph.largestInducedBipartiteSubgraphSize : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.b
  Lean.logInfo m!"SimpleGraph.b : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `WrittenOnTheWallII.GraphConjecture184.conjecture184
  Lean.logInfo m!"WrittenOnTheWallII.GraphConjecture184.conjecture184 : {info.type}"
