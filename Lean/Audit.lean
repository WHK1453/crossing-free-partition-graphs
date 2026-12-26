import PartitionGraphs
import Lean
open Lean
set_option maxHeartbeats 0
run_cmd do
  let e ← getEnv
  let mut n : Nat := 0
  let mut l : NameSet := {}
  for (m, v) in e.constants do
    if let some i := e.getModuleIdxFor? m then
      if (`PartitionGraphs).isPrefixOf e.header.moduleNames[i.toNat]! && v.isTheorem then
        n := n + 1
        for a in ← collectAxioms m do
          l := l.insert a
  logInfo m!"{n} theorem entries, axioms {l.toList}"
  for a in l.toList do
    unless a == `propext || a == `Classical.choice || a == `Quot.sound do
      throwError "Unexpected axiom {a}"
