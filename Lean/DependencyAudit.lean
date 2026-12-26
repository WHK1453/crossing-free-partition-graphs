import PartitionGraphs.FrameAlgorithm
import PartitionGraphs.Formula11
import Lean
open Lean
set_option maxHeartbeats 0
run_cmd do
  let e ← getEnv
  for root in [`PG.Arith.rho, `PG.Arith.rhoCount, `PG.Arith.frameRho] do
    let mut seen : NameSet := {}
    let mut q := [root]
    let mut flagged : NameSet := {}
    repeat
      match q with
      | [] => break
      | n :: tail =>
        q := tail
        if seen.contains n then continue
        seen := seen.insert n
        if let some v := e.find? n then
          if v.isTheorem then continue
          if (`Real).isPrefixOf n || (`Complex).isPrefixOf n || n == `PG.Al ||
            n == `PG.G || n == `PG.Arith.signature || n == `PG.Arith.val then
            flagged := flagged.insert n
          q := v.type.getUsedConstants.toList ++ q
          if let some a := v.value? then q := a.getUsedConstants.toList ++ q
    logInfo m!"{root} visited {seen.toList.length} entries, excluding theorem bodies. Flagged names {flagged.toList}"
    unless flagged.isEmpty do throwError "Inspect dependencies"
