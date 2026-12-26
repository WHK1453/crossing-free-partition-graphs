import PartitionGraphs.Sv1

set_option Elab.async false

namespace PG.Sv

theorem k26 : ck [0, 1, 1, 0, 1] 0 0 = true := by decide +kernel

theorem k27 : ck [0, 1, 1, 0, 2] 0 16725 = true := by decide +kernel

theorem k28 : ck [0, 1, 1, 1, 0] 0 9552 = true := by decide +kernel

theorem k29 : ck [0, 1, 1, 1, 1] 0 10816 = true := by decide +kernel

theorem k30 : ck [0, 1, 1, 1, 2] 0 51169 = true := by decide +kernel

theorem k31 : ck [0, 1, 1, 2, 0] 0 31644 = true := by decide +kernel

theorem k32 : ck [0, 1, 1, 2, 1] 0 40540 = true := by decide +kernel

theorem k33 : ck [0, 1, 1, 2, 2] 0 22440 = true := by decide +kernel

theorem k34 : ck [0, 1, 1, 2, 3] 0 120859 = true := by decide +kernel

theorem k35 : ck [0, 1, 2, 0, 0] 0 39220 = true := by decide +kernel

theorem k36 : ck [0, 1, 2, 0, 1] 0 37429 = true := by decide +kernel

theorem k37 : ck [0, 1, 2, 0, 2] 0 20568 = true := by decide +kernel

theorem k38 : ck [0, 1, 2, 0, 3] 0 130050 = true := by decide +kernel

theorem k39 : ck [0, 1, 2, 1, 0] 0 45315 = true := by decide +kernel

theorem k40 : ck [0, 1, 2, 1, 1] 0 53193 = true := by decide +kernel

theorem k41 : ck [0, 1, 2, 1, 2] 0 51616 = true := by decide +kernel

theorem k42 : ck [0, 1, 2, 1, 3] 0 181322 = true := by decide +kernel

theorem k43 : ck [0, 1, 2, 2, 0] 0 52024 = true := by decide +kernel

theorem k44 : ck [0, 1, 2, 2, 1] 0 55223 = true := by decide +kernel

theorem k45 : ck [0, 1, 2, 2, 2] 0 58101 = true := by decide +kernel

theorem k46 : ck [0, 1, 2, 2, 3] 0 203623 = true := by decide +kernel

theorem k47 : ck [0, 1, 2, 3, 0] 0 162508 = true := by decide +kernel

theorem k48 : ck [0, 1, 2, 3, 1] 1 182844 = true := by decide +kernel

theorem k49 : ck [0, 1, 2, 3, 2] 1 180217 = true := by decide +kernel

theorem k50 : ck [0, 1, 2, 3, 3] 0 181898 = true := by decide +kernel

theorem k51 : ck [0, 1, 2, 3, 4] 1 422362 = true := by decide +kernel

def W1 : List (List Nat × Nat × Nat) :=
  [([0, 1, 1, 0, 1], 0, 0), ([0, 1, 1, 0, 2], 0, 16725), ([0, 1, 1, 1, 0], 0, 9552),
    ([0, 1, 1, 1, 1], 0, 10816), ([0, 1, 1, 1, 2], 0, 51169), ([0, 1, 1, 2, 0], 0, 31644),
    ([0, 1, 1, 2, 1], 0, 40540), ([0, 1, 1, 2, 2], 0, 22440), ([0, 1, 1, 2, 3], 0, 120859),
    ([0, 1, 2, 0, 0], 0, 39220), ([0, 1, 2, 0, 1], 0, 37429), ([0, 1, 2, 0, 2], 0, 20568),
    ([0, 1, 2, 0, 3], 0, 130050), ([0, 1, 2, 1, 0], 0, 45315), ([0, 1, 2, 1, 1], 0, 53193),
    ([0, 1, 2, 1, 2], 0, 51616), ([0, 1, 2, 1, 3], 0, 181322), ([0, 1, 2, 2, 0], 0, 52024),
    ([0, 1, 2, 2, 1], 0, 55223), ([0, 1, 2, 2, 2], 0, 58101), ([0, 1, 2, 2, 3], 0, 203623),
    ([0, 1, 2, 3, 0], 0, 162508), ([0, 1, 2, 3, 1], 1, 182844), ([0, 1, 2, 3, 2], 1, 180217),
    ([0, 1, 2, 3, 3], 0, 181898), ([0, 1, 2, 3, 4], 1, 422362)]

theorem w1 : ∀ e ∈ W1, ck e.1 e.2.1 e.2.2 = true :=
  List.forall_mem_cons.2 ⟨k26,
  List.forall_mem_cons.2 ⟨k27,
  List.forall_mem_cons.2 ⟨k28,
  List.forall_mem_cons.2 ⟨k29,
  List.forall_mem_cons.2 ⟨k30,
  List.forall_mem_cons.2 ⟨k31,
  List.forall_mem_cons.2 ⟨k32,
  List.forall_mem_cons.2 ⟨k33,
  List.forall_mem_cons.2 ⟨k34,
  List.forall_mem_cons.2 ⟨k35,
  List.forall_mem_cons.2 ⟨k36,
  List.forall_mem_cons.2 ⟨k37,
  List.forall_mem_cons.2 ⟨k38,
  List.forall_mem_cons.2 ⟨k39,
  List.forall_mem_cons.2 ⟨k40,
  List.forall_mem_cons.2 ⟨k41,
  List.forall_mem_cons.2 ⟨k42,
  List.forall_mem_cons.2 ⟨k43,
  List.forall_mem_cons.2 ⟨k44,
  List.forall_mem_cons.2 ⟨k45,
  List.forall_mem_cons.2 ⟨k46,
  List.forall_mem_cons.2 ⟨k47,
  List.forall_mem_cons.2 ⟨k48,
  List.forall_mem_cons.2 ⟨k49,
  List.forall_mem_cons.2 ⟨k50,
  List.forall_mem_cons.2 ⟨k51,
  fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end PG.Sv
