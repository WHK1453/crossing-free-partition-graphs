import PartitionGraphs.ExitFour
import Lean
open Lean
set_option maxHeartbeats 0
run_cmd do
  let e ← getEnv
  let mut seen : NameSet := {}
  let mut q := [`PG.qualitativeConnected]
  repeat
    match q with
    | [] => break
    | n :: t =>
      q := t
      if seen.contains n then continue
      seen := seen.insert n
      if let some v := e.find? n then
        if let some i := e.getModuleIdxFor? n then
          if (`PartitionGraphs).isPrefixOf e.header.moduleNames[i.toNat]! then
            q := v.type.getUsedConstants.toList ++ q
            if let some a := v.value? (allowOpaque := true) then q := a.getUsedConstants.toList ++ q
  for n in [`PG.p33q,`PG.p33,`PG.p12,`PG.w12,`PG.qualitative,`PG.Fa.rankOne,`PG.Fa.impossible] do
    logInfo m!"{n} {seen.contains n}"
  for n in [`PG.p33q,`PG.p33,`PG.p12,`PG.w12] do
    if seen.contains n then throwError "Unexpected dependency {n}"
  for n in [`PG.qualitative,`PG.Fa.rankOne,`PG.Fa.impossible] do
    unless seen.contains n do throwError "Missing dependency {n}"
