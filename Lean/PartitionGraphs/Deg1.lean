import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert1 : fault [0, 0, 0, 0, 0, 1] = 0 := by decide +kernel
theorem cert11 : fault [0, 0, 0, 1, 2, 0] = 0 := by decide +kernel
theorem cert21 : fault [0, 0, 1, 0, 2, 0] = 0 := by decide +kernel
theorem cert31 : fault [0, 0, 1, 1, 2, 0] = 0 := by decide +kernel
theorem cert41 : fault [0, 0, 1, 2, 1, 2] = 0 := by decide +kernel
theorem cert51 : fault [0, 0, 1, 2, 3, 4] = 0 := by decide +kernel
theorem cert61 : fault [0, 1, 0, 0, 2, 3] = 0 := by decide +kernel
theorem cert71 : fault [0, 1, 0, 1, 2, 3] = 0 := by decide +kernel
theorem cert81 : fault [0, 1, 0, 2, 2, 1] = 0 := by decide +kernel
theorem cert91 : fault [0, 1, 1, 0, 0, 2] = 0 := by decide +kernel
theorem cert101 : fault [0, 1, 1, 1, 0, 2] = 0 := by decide +kernel
theorem cert111 : fault [0, 1, 1, 2, 0, 2] = 0 := by decide +kernel
theorem cert121 : fault [0, 1, 1, 2, 3, 0] = 0 := by decide +kernel
theorem cert131 : fault [0, 1, 2, 0, 1, 1] = 0 := by decide +kernel
theorem cert141 : fault [0, 1, 2, 0, 3, 3] = 0 := by decide +kernel
theorem cert151 : fault [0, 1, 2, 1, 2, 0] = 0 := by decide +kernel
theorem cert161 : fault [0, 1, 2, 2, 0, 1] = 0 := by decide +kernel
theorem cert171 : fault [0, 1, 2, 2, 2, 3] = 0 := by decide +kernel
theorem cert181 : fault [0, 1, 2, 3, 0, 4] = 0 := by decide +kernel
theorem cert191 : fault [0, 1, 2, 3, 2, 4] = 0 := by decide +kernel
theorem cert201 : fault [0, 1, 2, 3, 4, 4] = 0 := by decide +kernel
end PG.Sv.Seven
