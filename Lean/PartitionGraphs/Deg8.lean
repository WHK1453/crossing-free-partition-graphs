import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert8 : fault [0, 0, 0, 1, 1, 0] = 0 := by decide +kernel
theorem cert18 : fault [0, 0, 1, 0, 1, 0] = 0 := by decide +kernel
theorem cert28 : fault [0, 0, 1, 1, 1, 0] = 0 := by decide +kernel
theorem cert38 : fault [0, 0, 1, 2, 0, 3] = 0 := by decide +kernel
theorem cert48 : fault [0, 0, 1, 2, 3, 1] = 0 := by decide +kernel
theorem cert58 : fault [0, 1, 0, 0, 2, 0] = 0 := by decide +kernel
theorem cert68 : fault [0, 1, 0, 1, 2, 0] = 0 := by decide +kernel
theorem cert78 : fault [0, 1, 0, 2, 1, 2] = 0 := by decide +kernel
theorem cert88 : fault [0, 1, 0, 2, 3, 4] = 0 := by decide +kernel
theorem cert98 : fault [0, 1, 1, 0, 2, 3] = 0 := by decide +kernel
theorem cert108 : fault [0, 1, 1, 1, 2, 3] = 0 := by decide +kernel
theorem cert118 : fault [0, 1, 1, 2, 2, 1] = 0 := by decide +kernel
theorem cert128 : fault [0, 1, 2, 0, 0, 2] = 0 := by decide +kernel
theorem cert138 : fault [0, 1, 2, 0, 3, 0] = 0 := by decide +kernel
theorem cert148 : fault [0, 1, 2, 1, 1, 1] = 0 := by decide +kernel
theorem cert158 : fault [0, 1, 2, 1, 3, 3] = 0 := by decide +kernel
theorem cert168 : fault [0, 1, 2, 2, 2, 0] = 0 := by decide +kernel
theorem cert178 : fault [0, 1, 2, 3, 0, 1] = 0 := by decide +kernel
theorem cert188 : fault [0, 1, 2, 3, 2, 1] = 0 := by decide +kernel
theorem cert198 : fault [0, 1, 2, 3, 4, 1] = 0 := by decide +kernel
end PG.Sv.Seven
