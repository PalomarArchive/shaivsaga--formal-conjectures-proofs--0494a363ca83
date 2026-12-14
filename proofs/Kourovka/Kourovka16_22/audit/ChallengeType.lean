module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Kourovka.Problem16_22.E
  Lean.logInfo m!"Kourovka.Problem16_22.E : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Kourovka.Problem16_22.kourovka_16_22.variants.suslin
  Lean.logInfo m!"Kourovka.Problem16_22.kourovka_16_22.variants.suslin : {info.type}"
