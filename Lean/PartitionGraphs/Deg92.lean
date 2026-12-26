import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert109 : fault [0, 1, 1, 2, 0, 0] = 0 := by decide +kernel
theorem cert119 : fault [0, 1, 1, 2, 2, 2] = 0 := by decide +kernel
theorem cert129 : fault [0, 1, 2, 0, 0, 3] = 0 := by decide +kernel
theorem cert139 : fault [0, 1, 2, 0, 3, 1] = 0 := by decide +kernel
theorem cert149 : fault [0, 1, 2, 1, 1, 2] = 0 := by decide +kernel
end PG.Sv.Seven
