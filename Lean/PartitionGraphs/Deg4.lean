import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert4 : fault [0, 0, 0, 0, 1, 2] = 0 := by decide +kernel
theorem cert14 : fault [0, 0, 0, 1, 2, 3] = 0 := by decide +kernel
theorem cert24 : fault [0, 0, 1, 0, 2, 3] = 0 := by decide +kernel
theorem cert34 : fault [0, 0, 1, 1, 2, 3] = 0 := by decide +kernel
theorem cert44 : fault [0, 0, 1, 2, 2, 1] = 0 := by decide +kernel
theorem cert54 : fault [0, 1, 0, 0, 0, 2] = 0 := by decide +kernel
theorem cert64 : fault [0, 1, 0, 1, 0, 2] = 0 := by decide +kernel
theorem cert74 : fault [0, 1, 0, 2, 0, 2] = 0 := by decide +kernel
theorem cert84 : fault [0, 1, 0, 2, 3, 0] = 0 := by decide +kernel
theorem cert94 : fault [0, 1, 1, 0, 1, 2] = 0 := by decide +kernel
theorem cert104 : fault [0, 1, 1, 1, 1, 2] = 0 := by decide +kernel
theorem cert114 : fault [0, 1, 1, 2, 1, 1] = 0 := by decide +kernel
theorem cert124 : fault [0, 1, 1, 2, 3, 3] = 0 := by decide +kernel
theorem cert134 : fault [0, 1, 2, 0, 2, 0] = 0 := by decide +kernel
theorem cert144 : fault [0, 1, 2, 1, 0, 1] = 0 := by decide +kernel
theorem cert154 : fault [0, 1, 2, 1, 2, 3] = 0 := by decide +kernel
theorem cert164 : fault [0, 1, 2, 2, 1, 0] = 0 := by decide +kernel
theorem cert174 : fault [0, 1, 2, 2, 3, 2] = 0 := by decide +kernel
theorem cert184 : fault [0, 1, 2, 3, 1, 2] = 0 := by decide +kernel
theorem cert194 : fault [0, 1, 2, 3, 3, 2] = 0 := by decide +kernel
end PG.Sv.Seven
