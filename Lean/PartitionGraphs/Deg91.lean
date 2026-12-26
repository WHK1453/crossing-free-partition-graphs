import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert59 : fault [0, 1, 0, 0, 2, 1] = 0 := by decide +kernel
theorem cert69 : fault [0, 1, 0, 1, 2, 1] = 0 := by decide +kernel
theorem cert79 : fault [0, 1, 0, 2, 1, 3] = 0 := by decide +kernel
theorem cert89 : fault [0, 1, 1, 0, 0, 0] = 0 := by decide +kernel
theorem cert99 : fault [0, 1, 1, 1, 0, 0] = 0 := by decide +kernel
end PG.Sv.Seven
