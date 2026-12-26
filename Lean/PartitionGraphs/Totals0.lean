import PartitionGraphs.RotBits
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv
theorem numfalse0 : result false [0, 0, 0, 0, 0] = 25036 := by decide +kernel
theorem numtrue0 : result true [0, 0, 0, 0, 0] = 700 := by decide +kernel
theorem numfalse1 : result false [0, 0, 0, 0, 1] = 118482 := by decide +kernel
theorem numtrue1 : result true [0, 0, 0, 0, 1] = 6054 := by decide +kernel
theorem numfalse2 : result false [0, 0, 0, 1, 0] = 145748 := by decide +kernel
theorem numtrue2 : result true [0, 0, 0, 1, 0] = 39492 := by decide +kernel
theorem numfalse3 : result false [0, 0, 0, 1, 1] = 69868 := by decide +kernel
theorem numtrue3 : result true [0, 0, 0, 1, 1] = 173556 := by decide +kernel
theorem numfalse4 : result false [0, 0, 0, 1, 2] = 456110 := by decide +kernel
theorem numtrue4 : result true [0, 0, 0, 1, 2] = 866714 := by decide +kernel
theorem numfalse5 : result false [0, 0, 1, 0, 0] = 139574 := by decide +kernel
theorem numtrue5 : result true [0, 0, 1, 0, 0] = 6892 := by decide +kernel
theorem numfalse6 : result false [0, 0, 1, 0, 1] = 62246 := by decide +kernel
theorem numtrue6 : result true [0, 0, 1, 0, 1] = 23020 := by decide +kernel
theorem numfalse7 : result false [0, 0, 1, 0, 2] = 424806 := by decide +kernel
theorem numtrue7 : result true [0, 0, 1, 0, 2] = 160896 := by decide +kernel
theorem numfalse8 : result false [0, 0, 1, 1, 0] = 206262 := by decide +kernel
theorem numtrue8 : result true [0, 0, 1, 1, 0] = 0 := by decide +kernel
theorem numfalse9 : result false [0, 0, 1, 1, 1] = 141348 := by decide +kernel
theorem numtrue9 : result true [0, 0, 1, 1, 1] = 41824 := by decide +kernel
theorem numfalse10 : result false [0, 0, 1, 1, 2] = 814030 := by decide +kernel
theorem numtrue10 : result true [0, 0, 1, 1, 2] = 191700 := by decide +kernel
theorem numfalse11 : result false [0, 0, 1, 2, 0] = 905436 := by decide +kernel
theorem numtrue11 : result true [0, 0, 1, 2, 0] = 151324 := by decide +kernel
theorem numfalse12 : result false [0, 0, 1, 2, 1] = 555016 := by decide +kernel
theorem numtrue12 : result true [0, 0, 1, 2, 1] = 284272 := by decide +kernel
end PG.Sv
