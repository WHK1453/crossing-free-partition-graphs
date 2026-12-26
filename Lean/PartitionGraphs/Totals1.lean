import PartitionGraphs.RotBits
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv
theorem numfalse13 : result false [0, 0, 1, 2, 2] = 566070 := by decide +kernel
theorem numtrue13 : result true [0, 0, 1, 2, 2] = 782126 := by decide +kernel
theorem numfalse14 : result false [0, 0, 1, 2, 3] = 2240192 := by decide +kernel
theorem numtrue14 : result true [0, 0, 1, 2, 3] = 2431016 := by decide +kernel
theorem numfalse15 : result false [0, 1, 0, 0, 0] = 236132 := by decide +kernel
theorem numtrue15 : result true [0, 1, 0, 0, 0] = 57864 := by decide +kernel
theorem numfalse16 : result false [0, 1, 0, 0, 1] = 254714 := by decide +kernel
theorem numtrue16 : result true [0, 1, 0, 0, 1] = 53480 := by decide +kernel
theorem numfalse17 : result false [0, 1, 0, 0, 2] = 1456280 := by decide +kernel
theorem numtrue17 : result true [0, 1, 0, 0, 2] = 406806 := by decide +kernel
theorem numfalse18 : result false [0, 1, 0, 1, 0] = 223286 := by decide +kernel
theorem numtrue18 : result true [0, 1, 0, 1, 0] = 59874 := by decide +kernel
theorem numfalse19 : result false [0, 1, 0, 1, 1] = 236306 := by decide +kernel
theorem numtrue19 : result true [0, 1, 0, 1, 1] = 95358 := by decide +kernel
theorem numfalse20 : result false [0, 1, 0, 1, 2] = 1323068 := by decide +kernel
theorem numtrue20 : result true [0, 1, 0, 1, 2] = 684112 := by decide +kernel
theorem numfalse21 : result false [0, 1, 0, 2, 0] = 1254320 := by decide +kernel
theorem numtrue21 : result true [0, 1, 0, 2, 0] = 425256 := by decide +kernel
theorem numfalse22 : result false [0, 1, 0, 2, 1] = 1275244 := by decide +kernel
theorem numtrue22 : result true [0, 1, 0, 2, 1] = 622702 := by decide +kernel
theorem numfalse23 : result false [0, 1, 0, 2, 2] = 1352046 := by decide +kernel
theorem numtrue23 : result true [0, 1, 0, 2, 2] = 1196268 := by decide +kernel
theorem numfalse24 : result false [0, 1, 0, 2, 3] = 5152152 := by decide +kernel
theorem numtrue24 : result true [0, 1, 0, 2, 3] = 4145480 := by decide +kernel
theorem numfalse25 : result false [0, 1, 1, 0, 0] = 61338 := by decide +kernel
theorem numtrue25 : result true [0, 1, 1, 0, 0] = 96558 := by decide +kernel
end PG.Sv
