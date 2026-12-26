import PartitionGraphs.RotBits
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace PG.Sv
theorem numfalse26 : result false [0, 1, 1, 0, 1] = 0 := by decide +kernel
theorem numtrue26 : result true [0, 1, 1, 0, 1] = 52506 := by decide +kernel
theorem numfalse27 : result false [0, 1, 1, 0, 2] = 333848 := by decide +kernel
theorem numtrue27 : result true [0, 1, 1, 0, 2] = 608810 := by decide +kernel
theorem numfalse28 : result false [0, 1, 1, 1, 0] = 209452 := by decide +kernel
theorem numtrue28 : result true [0, 1, 1, 1, 0] = 18182 := by decide +kernel
theorem numfalse29 : result false [0, 1, 1, 1, 1] = 233250 := by decide +kernel
theorem numtrue29 : result true [0, 1, 1, 1, 1] = 28852 := by decide +kernel
theorem numfalse30 : result false [0, 1, 1, 1, 2] = 1237124 := by decide +kernel
theorem numtrue30 : result true [0, 1, 1, 1, 2] = 125590 := by decide +kernel
theorem numfalse31 : result false [0, 1, 1, 2, 0] = 673264 := by decide +kernel
theorem numtrue31 : result true [0, 1, 1, 2, 0] = 625246 := by decide +kernel
theorem numfalse32 : result false [0, 1, 1, 2, 1] = 882642 := by decide +kernel
theorem numtrue32 : result true [0, 1, 1, 2, 1] = 386266 := by decide +kernel
theorem numfalse33 : result false [0, 1, 1, 2, 2] = 462812 := by decide +kernel
theorem numtrue33 : result true [0, 1, 1, 2, 2] = 1137466 := by decide +kernel
theorem numfalse34 : result false [0, 1, 1, 2, 3] = 2734404 := by decide +kernel
theorem numtrue34 : result true [0, 1, 1, 2, 3] = 3903204 := by decide +kernel
theorem numfalse35 : result false [0, 1, 2, 0, 0] = 845544 := by decide +kernel
theorem numtrue35 : result true [0, 1, 2, 0, 0] = 436554 := by decide +kernel
theorem numfalse36 : result false [0, 1, 2, 0, 1] = 815654 := by decide +kernel
theorem numtrue36 : result true [0, 1, 2, 0, 1] = 378552 := by decide +kernel
theorem numfalse37 : result false [0, 1, 2, 0, 2] = 415698 := by decide +kernel
theorem numtrue37 : result true [0, 1, 2, 0, 2] = 351942 := by decide +kernel
theorem numfalse38 : result false [0, 1, 2, 0, 3] = 2991620 := by decide +kernel
theorem numtrue38 : result true [0, 1, 2, 0, 3] = 2157032 := by decide +kernel
end PG.Sv
