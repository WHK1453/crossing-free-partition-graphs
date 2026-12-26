import PartitionGraphs.Seven
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv.Seven
theorem cert0 : fault [0, 0, 0, 0, 0, 0] = 0 := by decide +kernel
theorem cert10 : fault [0, 0, 0, 1, 1, 2] = 0 := by decide +kernel
theorem cert20 : fault [0, 0, 1, 0, 1, 2] = 0 := by decide +kernel
theorem cert30 : fault [0, 0, 1, 1, 1, 2] = 0 := by decide +kernel
theorem cert40 : fault [0, 0, 1, 2, 1, 1] = 0 := by decide +kernel
theorem cert50 : fault [0, 0, 1, 2, 3, 3] = 0 := by decide +kernel
theorem cert60 : fault [0, 1, 0, 0, 2, 2] = 0 := by decide +kernel
theorem cert70 : fault [0, 1, 0, 1, 2, 2] = 0 := by decide +kernel
theorem cert80 : fault [0, 1, 0, 2, 2, 0] = 0 := by decide +kernel
theorem cert90 : fault [0, 1, 1, 0, 0, 1] = 0 := by decide +kernel
theorem cert100 : fault [0, 1, 1, 1, 0, 1] = 0 := by decide +kernel
theorem cert110 : fault [0, 1, 1, 2, 0, 1] = 0 := by decide +kernel
theorem cert120 : fault [0, 1, 1, 2, 2, 3] = 0 := by decide +kernel
theorem cert130 : fault [0, 1, 2, 0, 1, 0] = 0 := by decide +kernel
theorem cert140 : fault [0, 1, 2, 0, 3, 2] = 0 := by decide +kernel
theorem cert150 : fault [0, 1, 2, 1, 1, 3] = 0 := by decide +kernel
theorem cert160 : fault [0, 1, 2, 2, 0, 0] = 0 := by decide +kernel
theorem cert170 : fault [0, 1, 2, 2, 2, 2] = 0 := by decide +kernel
theorem cert180 : fault [0, 1, 2, 3, 0, 3] = 0 := by decide +kernel
theorem cert190 : fault [0, 1, 2, 3, 2, 3] = 0 := by decide +kernel
theorem cert200 : fault [0, 1, 2, 3, 4, 3] = 0 := by decide +kernel
end PG.Sv.Seven
