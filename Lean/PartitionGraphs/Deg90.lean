import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert9 : fault [0, 0, 0, 1, 1, 1] = 0 := by decide +kernel
theorem cert19 : fault [0, 0, 1, 0, 1, 1] = 0 := by decide +kernel
theorem cert29 : fault [0, 0, 1, 1, 1, 1] = 0 := by decide +kernel
theorem cert39 : fault [0, 0, 1, 2, 1, 0] = 0 := by decide +kernel
theorem cert49 : fault [0, 0, 1, 2, 3, 2] = 0 := by decide +kernel
end PG.Sv.Seven
