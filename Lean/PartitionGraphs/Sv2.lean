import PartitionGraphs.Sv1

set_option Elab.async false

namespace PG.Sv

theorem k0 : ck [0, 0, 0, 0, 0] 0 1409 = true := by decide +kernel

theorem k1 : ck [0, 0, 0, 0, 1] 0 5950 = true := by decide +kernel

theorem k2 : ck [0, 0, 0, 1, 0] 0 7593 = true := by decide +kernel

theorem k3 : ck [0, 0, 0, 1, 1] 0 3904 = true := by decide +kernel

theorem k4 : ck [0, 0, 0, 1, 2] 0 22906 = true := by decide +kernel

theorem k5 : ck [0, 0, 1, 0, 0] 0 7342 = true := by decide +kernel

theorem k6 : ck [0, 0, 1, 0, 1] 0 3524 = true := by decide +kernel

theorem k7 : ck [0, 0, 1, 0, 2] 0 21375 = true := by decide +kernel

theorem k8 : ck [0, 0, 1, 1, 0] 0 9690 = true := by decide +kernel

theorem k9 : ck [0, 0, 1, 1, 1] 0 7089 = true := by decide +kernel

theorem k10 : ck [0, 0, 1, 1, 2] 0 37163 = true := by decide +kernel

theorem k11 : ck [0, 0, 1, 2, 0] 0 41424 = true := by decide +kernel

theorem k12 : ck [0, 0, 1, 2, 1] 0 27297 = true := by decide +kernel

theorem k13 : ck [0, 0, 1, 2, 2] 0 27640 = true := by decide +kernel

theorem k14 : ck [0, 0, 1, 2, 3] 0 104002 = true := by decide +kernel

theorem k15 : ck [0, 1, 0, 0, 0] 0 10921 = true := by decide +kernel

theorem k16 : ck [0, 1, 0, 0, 1] 0 11293 = true := by decide +kernel

theorem k17 : ck [0, 1, 0, 0, 2] 0 59003 = true := by decide +kernel

theorem k18 : ck [0, 1, 0, 1, 0] 0 10393 = true := by decide +kernel

theorem k19 : ck [0, 1, 0, 1, 1] 0 10931 = true := by decide +kernel

theorem k20 : ck [0, 1, 0, 1, 2] 0 54815 = true := by decide +kernel

theorem k21 : ck [0, 1, 0, 2, 0] 0 53340 = true := by decide +kernel

theorem k22 : ck [0, 1, 0, 2, 1] 0 54263 = true := by decide +kernel

theorem k23 : ck [0, 1, 0, 2, 2] 0 56380 = true := by decide +kernel

theorem k24 : ck [0, 1, 0, 2, 3] 0 202914 = true := by decide +kernel

theorem k25 : ck [0, 1, 1, 0, 0] 0 3437 = true := by decide +kernel

def W0 : List (List Nat × Nat × Nat) :=
  [([0, 0, 0, 0, 0], 0, 1409), ([0, 0, 0, 0, 1], 0, 5950), ([0, 0, 0, 1, 0], 0, 7593),
    ([0, 0, 0, 1, 1], 0, 3904), ([0, 0, 0, 1, 2], 0, 22906), ([0, 0, 1, 0, 0], 0, 7342),
    ([0, 0, 1, 0, 1], 0, 3524), ([0, 0, 1, 0, 2], 0, 21375), ([0, 0, 1, 1, 0], 0, 9690),
    ([0, 0, 1, 1, 1], 0, 7089), ([0, 0, 1, 1, 2], 0, 37163), ([0, 0, 1, 2, 0], 0, 41424),
    ([0, 0, 1, 2, 1], 0, 27297), ([0, 0, 1, 2, 2], 0, 27640), ([0, 0, 1, 2, 3], 0, 104002),
    ([0, 1, 0, 0, 0], 0, 10921), ([0, 1, 0, 0, 1], 0, 11293), ([0, 1, 0, 0, 2], 0, 59003),
    ([0, 1, 0, 1, 0], 0, 10393), ([0, 1, 0, 1, 1], 0, 10931), ([0, 1, 0, 1, 2], 0, 54815),
    ([0, 1, 0, 2, 0], 0, 53340), ([0, 1, 0, 2, 1], 0, 54263), ([0, 1, 0, 2, 2], 0, 56380),
    ([0, 1, 0, 2, 3], 0, 202914), ([0, 1, 1, 0, 0], 0, 3437)]

theorem w0 : ∀ e ∈ W0, ck e.1 e.2.1 e.2.2 = true :=
  List.forall_mem_cons.2 ⟨k0,
  List.forall_mem_cons.2 ⟨k1,
  List.forall_mem_cons.2 ⟨k2,
  List.forall_mem_cons.2 ⟨k3,
  List.forall_mem_cons.2 ⟨k4,
  List.forall_mem_cons.2 ⟨k5,
  List.forall_mem_cons.2 ⟨k6,
  List.forall_mem_cons.2 ⟨k7,
  List.forall_mem_cons.2 ⟨k8,
  List.forall_mem_cons.2 ⟨k9,
  List.forall_mem_cons.2 ⟨k10,
  List.forall_mem_cons.2 ⟨k11,
  List.forall_mem_cons.2 ⟨k12,
  List.forall_mem_cons.2 ⟨k13,
  List.forall_mem_cons.2 ⟨k14,
  List.forall_mem_cons.2 ⟨k15,
  List.forall_mem_cons.2 ⟨k16,
  List.forall_mem_cons.2 ⟨k17,
  List.forall_mem_cons.2 ⟨k18,
  List.forall_mem_cons.2 ⟨k19,
  List.forall_mem_cons.2 ⟨k20,
  List.forall_mem_cons.2 ⟨k21,
  List.forall_mem_cons.2 ⟨k22,
  List.forall_mem_cons.2 ⟨k23,
  List.forall_mem_cons.2 ⟨k24,
  List.forall_mem_cons.2 ⟨k25,
  fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end PG.Sv
