import PartitionGraphs.RotBits
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv
theorem numfalse39 : result false [0, 1, 2, 1, 0] = 1032104 := by decide +kernel
theorem numtrue39 : result true [0, 1, 2, 1, 0] = 415212 := by decide +kernel
theorem numfalse40 : result false [0, 1, 2, 1, 1] = 1250762 := by decide +kernel
theorem numtrue40 : result true [0, 1, 2, 1, 1] = 482410 := by decide +kernel
theorem numfalse41 : result false [0, 1, 2, 1, 2] = 1226328 := by decide +kernel
theorem numtrue41 : result true [0, 1, 2, 1, 2] = 389900 := by decide +kernel
theorem numfalse42 : result false [0, 1, 2, 1, 3] = 4547536 := by decide +kernel
theorem numtrue42 : result true [0, 1, 2, 1, 3] = 2372282 := by decide +kernel
theorem numfalse43 : result false [0, 1, 2, 2, 0] = 1243536 := by decide +kernel
theorem numtrue43 : result true [0, 1, 2, 2, 0] = 286644 := by decide +kernel
theorem numfalse44 : result false [0, 1, 2, 2, 1] = 1336148 := by decide +kernel
theorem numtrue44 : result true [0, 1, 2, 2, 1] = 251256 := by decide +kernel
theorem numfalse45 : result false [0, 1, 2, 2, 2] = 1398172 := by decide +kernel
theorem numtrue45 : result true [0, 1, 2, 2, 2] = 361844 := by decide +kernel
theorem numfalse46 : result false [0, 1, 2, 2, 3] = 5223864 := by decide +kernel
theorem numtrue46 : result true [0, 1, 2, 2, 3] = 1579710 := by decide +kernel
theorem numfalse47 : result false [0, 1, 2, 3, 0] = 3901220 := by decide +kernel
theorem numtrue47 : result true [0, 1, 2, 3, 0] = 2262928 := by decide +kernel
theorem numfalse48 : result false [0, 1, 2, 3, 1] = 4474998 := by decide +kernel
theorem numtrue48 : result true [0, 1, 2, 3, 1] = 2165802 := by decide +kernel
theorem numfalse49 : result false [0, 1, 2, 3, 2] = 4452650 := by decide +kernel
theorem numtrue49 : result true [0, 1, 2, 3, 2] = 2058124 := by decide +kernel
theorem numfalse50 : result false [0, 1, 2, 3, 3] = 4507870 := by decide +kernel
theorem numtrue50 : result true [0, 1, 2, 3, 3] = 4316422 := by decide +kernel
theorem numfalse51 : result false [0, 1, 2, 3, 4] = 10826796 := by decide +kernel
theorem numtrue51 : result true [0, 1, 2, 3, 4] = 9164664 := by decide +kernel
end PG.Sv
