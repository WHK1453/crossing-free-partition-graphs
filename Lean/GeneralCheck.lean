import PartitionGraphs.Formula11
import Lean
import PartitionGraphs.PaperCount
import PartitionGraphs.PaperFilter
import PartitionGraphs.CofactorOrder
import PartitionGraphs.PaperThreshold
import PartitionGraphs.CriticalCard
import PartitionGraphs.Reflection
import PartitionGraphs.Overlap
import PartitionGraphs.TripleLine
import PartitionGraphs.ContactFamily
import PartitionGraphs.Segments
import PartitionGraphs.Face
import PartitionGraphs.Sight
import PartitionGraphs.Touch
import PartitionGraphs.Visible
#print axioms PG.Arith.opposite_iff
#print axioms PG.Arith.allExtensions
#print axioms PG.Arith.realizedScreen
#print axioms PG.Arith.realizedPatterns
#print axioms PG.Arith.accepted_iff
#print axioms PG.Arith.formula10_eq
#print axioms PG.Arith.formula10_nat
#print axioms PG.Arith.formula10_iff
#print axioms PG.Arith.fixedCard
#print axioms PG.Arith.count_eq
#print axioms PG.Arith.sum_eq
#print axioms PG.Arith.threshold_eq
#print axioms PG.Arith.paper101
#print axioms PG.Arith.paperBand
#print axioms PG.Ra.lemma87
#print axioms PG.Contact.lemma61
#print axioms PG.Contact.lemma62
#print axioms PG.Contact.lemma62_full
#print axioms PG.Visible.lemma81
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
