import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert159 : fault [0, 1, 2, 1, 3, 4] = 0 := by decide +kernel
theorem cert169 : fault [0, 1, 2, 2, 2, 1] = 0 := by decide +kernel
theorem cert179 : fault [0, 1, 2, 3, 0, 2] = 0 := by decide +kernel
theorem cert189 : fault [0, 1, 2, 3, 2, 2] = 0 := by decide +kernel
theorem cert199 : fault [0, 1, 2, 3, 4, 2] = 0 := by decide +kernel
end PG.Sv.Seven
