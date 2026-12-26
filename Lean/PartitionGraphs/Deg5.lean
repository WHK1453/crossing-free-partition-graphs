import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert5 : fault [0, 0, 0, 1, 0, 0] = 0 := by decide +kernel
theorem cert15 : fault [0, 0, 1, 0, 0, 0] = 0 := by decide +kernel
theorem cert25 : fault [0, 0, 1, 1, 0, 0] = 0 := by decide +kernel
theorem cert35 : fault [0, 0, 1, 2, 0, 0] = 0 := by decide +kernel
theorem cert45 : fault [0, 0, 1, 2, 2, 2] = 0 := by decide +kernel
theorem cert55 : fault [0, 1, 0, 0, 1, 0] = 0 := by decide +kernel
theorem cert65 : fault [0, 1, 0, 1, 1, 0] = 0 := by decide +kernel
theorem cert75 : fault [0, 1, 0, 2, 0, 3] = 0 := by decide +kernel
theorem cert85 : fault [0, 1, 0, 2, 3, 1] = 0 := by decide +kernel
theorem cert95 : fault [0, 1, 1, 0, 2, 0] = 0 := by decide +kernel
theorem cert105 : fault [0, 1, 1, 1, 2, 0] = 0 := by decide +kernel
theorem cert115 : fault [0, 1, 1, 2, 1, 2] = 0 := by decide +kernel
theorem cert125 : fault [0, 1, 1, 2, 3, 4] = 0 := by decide +kernel
theorem cert135 : fault [0, 1, 2, 0, 2, 1] = 0 := by decide +kernel
theorem cert145 : fault [0, 1, 2, 1, 0, 2] = 0 := by decide +kernel
theorem cert155 : fault [0, 1, 2, 1, 3, 0] = 0 := by decide +kernel
theorem cert165 : fault [0, 1, 2, 2, 1, 1] = 0 := by decide +kernel
theorem cert175 : fault [0, 1, 2, 2, 3, 3] = 0 := by decide +kernel
theorem cert185 : fault [0, 1, 2, 3, 1, 3] = 0 := by decide +kernel
theorem cert195 : fault [0, 1, 2, 3, 3, 3] = 0 := by decide +kernel
end PG.Sv.Seven
