import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert7 : fault [0, 0, 0, 1, 0, 2] = 0 := by decide +kernel
theorem cert17 : fault [0, 0, 1, 0, 0, 2] = 0 := by decide +kernel
theorem cert27 : fault [0, 0, 1, 1, 0, 2] = 0 := by decide +kernel
theorem cert37 : fault [0, 0, 1, 2, 0, 2] = 0 := by decide +kernel
theorem cert47 : fault [0, 0, 1, 2, 3, 0] = 0 := by decide +kernel
theorem cert57 : fault [0, 1, 0, 0, 1, 2] = 0 := by decide +kernel
theorem cert67 : fault [0, 1, 0, 1, 1, 2] = 0 := by decide +kernel
theorem cert77 : fault [0, 1, 0, 2, 1, 1] = 0 := by decide +kernel
theorem cert87 : fault [0, 1, 0, 2, 3, 3] = 0 := by decide +kernel
theorem cert97 : fault [0, 1, 1, 0, 2, 2] = 0 := by decide +kernel
theorem cert107 : fault [0, 1, 1, 1, 2, 2] = 0 := by decide +kernel
theorem cert117 : fault [0, 1, 1, 2, 2, 0] = 0 := by decide +kernel
theorem cert127 : fault [0, 1, 2, 0, 0, 1] = 0 := by decide +kernel
theorem cert137 : fault [0, 1, 2, 0, 2, 3] = 0 := by decide +kernel
theorem cert147 : fault [0, 1, 2, 1, 1, 0] = 0 := by decide +kernel
theorem cert157 : fault [0, 1, 2, 1, 3, 2] = 0 := by decide +kernel
theorem cert167 : fault [0, 1, 2, 2, 1, 3] = 0 := by decide +kernel
theorem cert177 : fault [0, 1, 2, 3, 0, 0] = 0 := by decide +kernel
theorem cert187 : fault [0, 1, 2, 3, 2, 0] = 0 := by decide +kernel
theorem cert197 : fault [0, 1, 2, 3, 4, 0] = 0 := by decide +kernel
end PG.Sv.Seven
