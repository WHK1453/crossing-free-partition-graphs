import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert6 : fault [0, 0, 0, 1, 0, 1] = 0 := by decide +kernel
theorem cert16 : fault [0, 0, 1, 0, 0, 1] = 0 := by decide +kernel
theorem cert26 : fault [0, 0, 1, 1, 0, 1] = 0 := by decide +kernel
theorem cert36 : fault [0, 0, 1, 2, 0, 1] = 0 := by decide +kernel
theorem cert46 : fault [0, 0, 1, 2, 2, 3] = 0 := by decide +kernel
theorem cert56 : fault [0, 1, 0, 0, 1, 1] = 0 := by decide +kernel
theorem cert66 : fault [0, 1, 0, 1, 1, 1] = 0 := by decide +kernel
theorem cert76 : fault [0, 1, 0, 2, 1, 0] = 0 := by decide +kernel
theorem cert86 : fault [0, 1, 0, 2, 3, 2] = 0 := by decide +kernel
theorem cert96 : fault [0, 1, 1, 0, 2, 1] = 0 := by decide +kernel
theorem cert106 : fault [0, 1, 1, 1, 2, 1] = 0 := by decide +kernel
theorem cert116 : fault [0, 1, 1, 2, 1, 3] = 0 := by decide +kernel
theorem cert126 : fault [0, 1, 2, 0, 0, 0] = 0 := by decide +kernel
theorem cert136 : fault [0, 1, 2, 0, 2, 2] = 0 := by decide +kernel
theorem cert146 : fault [0, 1, 2, 1, 0, 3] = 0 := by decide +kernel
theorem cert156 : fault [0, 1, 2, 1, 3, 1] = 0 := by decide +kernel
theorem cert166 : fault [0, 1, 2, 2, 1, 2] = 0 := by decide +kernel
theorem cert176 : fault [0, 1, 2, 2, 3, 4] = 0 := by decide +kernel
theorem cert186 : fault [0, 1, 2, 3, 1, 4] = 0 := by decide +kernel
theorem cert196 : fault [0, 1, 2, 3, 3, 4] = 0 := by decide +kernel
end PG.Sv.Seven
