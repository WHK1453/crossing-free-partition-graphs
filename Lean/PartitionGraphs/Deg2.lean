import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert2 : fault [0, 0, 0, 0, 1, 0] = 0 := by decide +kernel
theorem cert12 : fault [0, 0, 0, 1, 2, 1] = 0 := by decide +kernel
theorem cert22 : fault [0, 0, 1, 0, 2, 1] = 0 := by decide +kernel
theorem cert32 : fault [0, 0, 1, 1, 2, 1] = 0 := by decide +kernel
theorem cert42 : fault [0, 0, 1, 2, 1, 3] = 0 := by decide +kernel
theorem cert52 : fault [0, 1, 0, 0, 0, 0] = 0 := by decide +kernel
theorem cert62 : fault [0, 1, 0, 1, 0, 0] = 0 := by decide +kernel
theorem cert72 : fault [0, 1, 0, 2, 0, 0] = 0 := by decide +kernel
theorem cert82 : fault [0, 1, 0, 2, 2, 2] = 0 := by decide +kernel
theorem cert92 : fault [0, 1, 1, 0, 1, 0] = 0 := by decide +kernel
theorem cert102 : fault [0, 1, 1, 1, 1, 0] = 0 := by decide +kernel
theorem cert112 : fault [0, 1, 1, 2, 0, 3] = 0 := by decide +kernel
theorem cert122 : fault [0, 1, 1, 2, 3, 1] = 0 := by decide +kernel
theorem cert132 : fault [0, 1, 2, 0, 1, 2] = 0 := by decide +kernel
theorem cert142 : fault [0, 1, 2, 0, 3, 4] = 0 := by decide +kernel
theorem cert152 : fault [0, 1, 2, 1, 2, 1] = 0 := by decide +kernel
theorem cert162 : fault [0, 1, 2, 2, 0, 2] = 0 := by decide +kernel
theorem cert172 : fault [0, 1, 2, 2, 3, 0] = 0 := by decide +kernel
theorem cert182 : fault [0, 1, 2, 3, 1, 0] = 0 := by decide +kernel
theorem cert192 : fault [0, 1, 2, 3, 3, 0] = 0 := by decide +kernel
theorem cert202 : fault [0, 1, 2, 3, 4, 5] = 0 := by decide +kernel
end PG.Sv.Seven
