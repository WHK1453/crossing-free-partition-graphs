import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert3 : fault [0, 0, 0, 0, 1, 1] = 0 := by decide +kernel
theorem cert13 : fault [0, 0, 0, 1, 2, 2] = 0 := by decide +kernel
theorem cert23 : fault [0, 0, 1, 0, 2, 2] = 0 := by decide +kernel
theorem cert33 : fault [0, 0, 1, 1, 2, 2] = 0 := by decide +kernel
theorem cert43 : fault [0, 0, 1, 2, 2, 0] = 0 := by decide +kernel
theorem cert53 : fault [0, 1, 0, 0, 0, 1] = 0 := by decide +kernel
theorem cert63 : fault [0, 1, 0, 1, 0, 1] = 0 := by decide +kernel
theorem cert73 : fault [0, 1, 0, 2, 0, 1] = 0 := by decide +kernel
theorem cert83 : fault [0, 1, 0, 2, 2, 3] = 0 := by decide +kernel
theorem cert93 : fault [0, 1, 1, 0, 1, 1] = 0 := by decide +kernel
theorem cert103 : fault [0, 1, 1, 1, 1, 1] = 0 := by decide +kernel
theorem cert113 : fault [0, 1, 1, 2, 1, 0] = 0 := by decide +kernel
theorem cert123 : fault [0, 1, 1, 2, 3, 2] = 0 := by decide +kernel
theorem cert133 : fault [0, 1, 2, 0, 1, 3] = 0 := by decide +kernel
theorem cert143 : fault [0, 1, 2, 1, 0, 0] = 0 := by decide +kernel
theorem cert153 : fault [0, 1, 2, 1, 2, 2] = 0 := by decide +kernel
theorem cert163 : fault [0, 1, 2, 2, 0, 3] = 0 := by decide +kernel
theorem cert173 : fault [0, 1, 2, 2, 3, 1] = 0 := by decide +kernel
theorem cert183 : fault [0, 1, 2, 3, 1, 1] = 0 := by decide +kernel
theorem cert193 : fault [0, 1, 2, 3, 3, 1] = 0 := by decide +kernel
end PG.Sv.Seven
