import PartitionGraphs.Ap8

set_option maxRecDepth 100000

namespace PG.Ap

theorem k0 : zz (K5.getD 0 []) = true := by decide +kernel

theorem k1 : zz (K5.getD 1 []) = true := by decide +kernel

theorem k2 : zz (K5.getD 2 []) = true := by decide +kernel

theorem k3 : zz (K5.getD 3 []) = true := by decide +kernel

theorem k4 : zz (K5.getD 4 []) = true := by decide +kernel

theorem k5 : zz (K5.getD 5 []) = true := by decide +kernel

theorem k6 : zz (K5.getD 6 []) = true := by decide +kernel

theorem k7 : zz (K5.getD 7 []) = true := by decide +kernel

theorem k8 : zz (K5.getD 8 []) = true := by decide +kernel

end PG.Ap
