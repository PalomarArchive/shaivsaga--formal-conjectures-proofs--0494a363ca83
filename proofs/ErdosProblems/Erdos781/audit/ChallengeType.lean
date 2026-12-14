module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Erdos781.IsDescendingWave
  Lean.logInfo m!"Erdos781.IsDescendingWave : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Erdos781.f
  Lean.logInfo m!"Erdos781.f : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Erdos781.erdos_781.variants.brown_erdos_freedman
  Lean.logInfo m!"Erdos781.erdos_781.variants.brown_erdos_freedman : {info.type}"
