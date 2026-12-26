import PartitionGraphs.DegreeAttain
import PartitionGraphs.Deg0
import PartitionGraphs.Deg1
import PartitionGraphs.Deg2
import PartitionGraphs.Deg3
import PartitionGraphs.Deg4
import PartitionGraphs.Deg5
import PartitionGraphs.Deg6
import PartitionGraphs.Deg7
import PartitionGraphs.Deg8
import PartitionGraphs.Deg9

namespace PG.Sv.Seven
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false
noncomputable section
def bucket0 : List (List ℕ) := [[0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 2], [0, 0, 1, 0, 1, 2], [0, 0, 1, 1, 1, 2], [0, 0, 1, 2, 1, 1], [0, 0, 1, 2, 3, 3], [0, 1, 0, 0, 2, 2], [0, 1, 0, 1, 2, 2], [0, 1, 0, 2, 2, 0], [0, 1, 1, 0, 0, 1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 2, 0, 1], [0, 1, 1, 2, 2, 3], [0, 1, 2, 0, 1, 0], [0, 1, 2, 0, 3, 2], [0, 1, 2, 1, 1, 3], [0, 1, 2, 2, 0, 0], [0, 1, 2, 2, 2, 2], [0, 1, 2, 3, 0, 3], [0, 1, 2, 3, 2, 3], [0, 1, 2, 3, 4, 3]]
theorem clean0 : ∀ x ∈ bucket0, fault x = 0 := by
  unfold bucket0
  refine List.forall_mem_cons.mpr ⟨cert0,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert10,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert20,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert30,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert40,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert50,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert60,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert70,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert80,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert90,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert100,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert110,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert120,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert130,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert140,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert150,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert160,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert170,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert180,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert190,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert200,?_⟩
  simp
def bucket1 : List (List ℕ) := [[0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 2, 0], [0, 0, 1, 0, 2, 0], [0, 0, 1, 1, 2, 0], [0, 0, 1, 2, 1, 2], [0, 0, 1, 2, 3, 4], [0, 1, 0, 0, 2, 3], [0, 1, 0, 1, 2, 3], [0, 1, 0, 2, 2, 1], [0, 1, 1, 0, 0, 2], [0, 1, 1, 1, 0, 2], [0, 1, 1, 2, 0, 2], [0, 1, 1, 2, 3, 0], [0, 1, 2, 0, 1, 1], [0, 1, 2, 0, 3, 3], [0, 1, 2, 1, 2, 0], [0, 1, 2, 2, 0, 1], [0, 1, 2, 2, 2, 3], [0, 1, 2, 3, 0, 4], [0, 1, 2, 3, 2, 4], [0, 1, 2, 3, 4, 4]]
theorem clean1 : ∀ x ∈ bucket1, fault x = 0 := by
  unfold bucket1
  refine List.forall_mem_cons.mpr ⟨cert1,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert11,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert21,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert31,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert41,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert51,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert61,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert71,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert81,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert91,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert101,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert111,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert121,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert131,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert141,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert151,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert161,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert171,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert181,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert191,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert201,?_⟩
  simp
def bucket2 : List (List ℕ) := [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1], [0, 0, 1, 1, 2, 1], [0, 0, 1, 2, 1, 3], [0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 1, 0, 2, 0, 0], [0, 1, 0, 2, 2, 2], [0, 1, 1, 0, 1, 0], [0, 1, 1, 1, 1, 0], [0, 1, 1, 2, 0, 3], [0, 1, 1, 2, 3, 1], [0, 1, 2, 0, 1, 2], [0, 1, 2, 0, 3, 4], [0, 1, 2, 1, 2, 1], [0, 1, 2, 2, 0, 2], [0, 1, 2, 2, 3, 0], [0, 1, 2, 3, 1, 0], [0, 1, 2, 3, 3, 0], [0, 1, 2, 3, 4, 5]]
theorem clean2 : ∀ x ∈ bucket2, fault x = 0 := by
  unfold bucket2
  refine List.forall_mem_cons.mpr ⟨cert2,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert12,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert22,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert32,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert42,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert52,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert62,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert72,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert82,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert92,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert102,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert112,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert122,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert132,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert142,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert152,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert162,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert172,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert182,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert192,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert202,?_⟩
  simp
def bucket3 : List (List ℕ) := [[0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 2, 2], [0, 0, 1, 0, 2, 2], [0, 0, 1, 1, 2, 2], [0, 0, 1, 2, 2, 0], [0, 1, 0, 0, 0, 1], [0, 1, 0, 1, 0, 1], [0, 1, 0, 2, 0, 1], [0, 1, 0, 2, 2, 3], [0, 1, 1, 0, 1, 1], [0, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 0], [0, 1, 1, 2, 3, 2], [0, 1, 2, 0, 1, 3], [0, 1, 2, 1, 0, 0], [0, 1, 2, 1, 2, 2], [0, 1, 2, 2, 0, 3], [0, 1, 2, 2, 3, 1], [0, 1, 2, 3, 1, 1], [0, 1, 2, 3, 3, 1]]
theorem clean3 : ∀ x ∈ bucket3, fault x = 0 := by
  unfold bucket3
  refine List.forall_mem_cons.mpr ⟨cert3,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert13,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert23,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert33,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert43,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert53,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert63,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert73,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert83,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert93,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert103,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert113,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert123,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert133,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert143,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert153,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert163,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert173,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert183,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert193,?_⟩
  simp
def bucket4 : List (List ℕ) := [[0, 0, 0, 0, 1, 2], [0, 0, 0, 1, 2, 3], [0, 0, 1, 0, 2, 3], [0, 0, 1, 1, 2, 3], [0, 0, 1, 2, 2, 1], [0, 1, 0, 0, 0, 2], [0, 1, 0, 1, 0, 2], [0, 1, 0, 2, 0, 2], [0, 1, 0, 2, 3, 0], [0, 1, 1, 0, 1, 2], [0, 1, 1, 1, 1, 2], [0, 1, 1, 2, 1, 1], [0, 1, 1, 2, 3, 3], [0, 1, 2, 0, 2, 0], [0, 1, 2, 1, 0, 1], [0, 1, 2, 1, 2, 3], [0, 1, 2, 2, 1, 0], [0, 1, 2, 2, 3, 2], [0, 1, 2, 3, 1, 2], [0, 1, 2, 3, 3, 2]]
theorem clean4 : ∀ x ∈ bucket4, fault x = 0 := by
  unfold bucket4
  refine List.forall_mem_cons.mpr ⟨cert4,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert14,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert24,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert34,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert44,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert54,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert64,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert74,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert84,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert94,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert104,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert114,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert124,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert134,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert144,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert154,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert164,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert174,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert184,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert194,?_⟩
  simp
def bucket5 : List (List ℕ) := [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 1, 2, 0, 0], [0, 0, 1, 2, 2, 2], [0, 1, 0, 0, 1, 0], [0, 1, 0, 1, 1, 0], [0, 1, 0, 2, 0, 3], [0, 1, 0, 2, 3, 1], [0, 1, 1, 0, 2, 0], [0, 1, 1, 1, 2, 0], [0, 1, 1, 2, 1, 2], [0, 1, 1, 2, 3, 4], [0, 1, 2, 0, 2, 1], [0, 1, 2, 1, 0, 2], [0, 1, 2, 1, 3, 0], [0, 1, 2, 2, 1, 1], [0, 1, 2, 2, 3, 3], [0, 1, 2, 3, 1, 3], [0, 1, 2, 3, 3, 3]]
theorem clean5 : ∀ x ∈ bucket5, fault x = 0 := by
  unfold bucket5
  refine List.forall_mem_cons.mpr ⟨cert5,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert15,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert25,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert35,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert45,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert55,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert65,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert75,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert85,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert95,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert105,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert115,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert125,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert135,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert145,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert155,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert165,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert175,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert185,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert195,?_⟩
  simp
def bucket6 : List (List ℕ) := [[0, 0, 0, 1, 0, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 2, 0, 1], [0, 0, 1, 2, 2, 3], [0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 1, 1], [0, 1, 0, 2, 1, 0], [0, 1, 0, 2, 3, 2], [0, 1, 1, 0, 2, 1], [0, 1, 1, 1, 2, 1], [0, 1, 1, 2, 1, 3], [0, 1, 2, 0, 0, 0], [0, 1, 2, 0, 2, 2], [0, 1, 2, 1, 0, 3], [0, 1, 2, 1, 3, 1], [0, 1, 2, 2, 1, 2], [0, 1, 2, 2, 3, 4], [0, 1, 2, 3, 1, 4], [0, 1, 2, 3, 3, 4]]
theorem clean6 : ∀ x ∈ bucket6, fault x = 0 := by
  unfold bucket6
  refine List.forall_mem_cons.mpr ⟨cert6,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert16,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert26,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert36,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert46,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert56,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert66,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert76,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert86,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert96,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert106,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert116,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert126,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert136,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert146,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert156,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert166,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert176,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert186,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert196,?_⟩
  simp
def bucket7 : List (List ℕ) := [[0, 0, 0, 1, 0, 2], [0, 0, 1, 0, 0, 2], [0, 0, 1, 1, 0, 2], [0, 0, 1, 2, 0, 2], [0, 0, 1, 2, 3, 0], [0, 1, 0, 0, 1, 2], [0, 1, 0, 1, 1, 2], [0, 1, 0, 2, 1, 1], [0, 1, 0, 2, 3, 3], [0, 1, 1, 0, 2, 2], [0, 1, 1, 1, 2, 2], [0, 1, 1, 2, 2, 0], [0, 1, 2, 0, 0, 1], [0, 1, 2, 0, 2, 3], [0, 1, 2, 1, 1, 0], [0, 1, 2, 1, 3, 2], [0, 1, 2, 2, 1, 3], [0, 1, 2, 3, 0, 0], [0, 1, 2, 3, 2, 0], [0, 1, 2, 3, 4, 0]]
theorem clean7 : ∀ x ∈ bucket7, fault x = 0 := by
  unfold bucket7
  refine List.forall_mem_cons.mpr ⟨cert7,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert17,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert27,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert37,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert47,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert57,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert67,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert77,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert87,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert97,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert107,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert117,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert127,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert137,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert147,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert157,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert167,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert177,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert187,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert197,?_⟩
  simp
def bucket8 : List (List ℕ) := [[0, 0, 0, 1, 1, 0], [0, 0, 1, 0, 1, 0], [0, 0, 1, 1, 1, 0], [0, 0, 1, 2, 0, 3], [0, 0, 1, 2, 3, 1], [0, 1, 0, 0, 2, 0], [0, 1, 0, 1, 2, 0], [0, 1, 0, 2, 1, 2], [0, 1, 0, 2, 3, 4], [0, 1, 1, 0, 2, 3], [0, 1, 1, 1, 2, 3], [0, 1, 1, 2, 2, 1], [0, 1, 2, 0, 0, 2], [0, 1, 2, 0, 3, 0], [0, 1, 2, 1, 1, 1], [0, 1, 2, 1, 3, 3], [0, 1, 2, 2, 2, 0], [0, 1, 2, 3, 0, 1], [0, 1, 2, 3, 2, 1], [0, 1, 2, 3, 4, 1]]
theorem clean8 : ∀ x ∈ bucket8, fault x = 0 := by
  unfold bucket8
  refine List.forall_mem_cons.mpr ⟨cert8,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert18,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert28,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert38,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert48,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert58,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert68,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert78,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert88,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert98,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert108,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert118,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert128,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert138,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert148,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert158,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert168,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert178,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert188,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert198,?_⟩
  simp
def bucket9 : List (List ℕ) := [[0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1], [0, 0, 1, 1, 1, 1], [0, 0, 1, 2, 1, 0], [0, 0, 1, 2, 3, 2], [0, 1, 0, 0, 2, 1], [0, 1, 0, 1, 2, 1], [0, 1, 0, 2, 1, 3], [0, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 0], [0, 1, 1, 2, 0, 0], [0, 1, 1, 2, 2, 2], [0, 1, 2, 0, 0, 3], [0, 1, 2, 0, 3, 1], [0, 1, 2, 1, 1, 2], [0, 1, 2, 1, 3, 4], [0, 1, 2, 2, 2, 1], [0, 1, 2, 3, 0, 2], [0, 1, 2, 3, 2, 2], [0, 1, 2, 3, 4, 2]]
theorem clean9 : ∀ x ∈ bucket9, fault x = 0 := by
  unfold bucket9
  refine List.forall_mem_cons.mpr ⟨cert9,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert19,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert29,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert39,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert49,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert59,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert69,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert79,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert89,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert99,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert109,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert119,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert129,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert139,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert149,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert159,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert169,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert179,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert189,?_⟩
  refine List.forall_mem_cons.mpr ⟨cert199,?_⟩
  simp
def prefixes := bucket0 ++ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 ++ bucket5 ++ bucket6 ++ bucket7 ++ bucket8 ++ bucket9
theorem clean : ∀ x ∈ prefixes, fault x = 0 := by
  simp only [prefixes,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨clean0,clean1⟩,clean2⟩,clean3⟩,clean4⟩,clean5⟩,clean6⟩,clean7⟩,clean8⟩,clean9⟩
theorem listed : ∀ x ∈ L, ∀ i ∈ List.range 6, (i = 0 ∨ i-1 ∈ x) →
    x ++ [i] ∈ prefixes := by decide +kernel
theorem allDegrees (P : Node) :
    (P ∈ A2 → 7 ≤ (neighbors P).ncard) ∧ (neighbors P).ncard ≤ 64 := by
  obtain ⟨f,y,c,e⟩ := ef P.property
  obtain ⟨l,m,h⟩ := lm y c
  have a : l = [f 0,f 1,f 2,f 3,f 4] := by
    have z : ∀ l ∈ L, l = [g l 0,g l 1,g l 2,g l 3,g l 4] := by decide +kernel
    simpa only [← h.b _ (by decide : 0 < 5),← h.b _ (by decide : 1 < 5),← h.b _ (by decide : 2 < 5),
      ← h.b _ (by decide : 3 < 5),← h.b _ (by decide : 4 < 5)] using z l m
  subst l
  have k := listed _ m (f 5) (List.mem_range.mpr (y 5)) (by
    by_cases q : f 5 = 0
    · exact Or.inl q
    obtain ⟨j,hj,hq⟩ := c 5 (by decide) (f 5 - 1) (by omega)
    right
    rw [← hq]
    interval_cases j <;> simp)
  have u := certified (l := [f 0,f 1,f 2,f 3,f 4,f 5]) ⟨y,by intro p hp; interval_cases p <;> rfl⟩
    (show Cf S 6 (Pf f) by rw [e];exact P.property) c (clean _ k)
  rw [moveCount P y e]
  exact ⟨fun t => u.1 (fun pe => x4 ⟨f,y,pe,e⟩ t),u.2⟩
theorem extremes :
    (∀ P ∈ A1, (neighbors P).ncard = 2) ∧
    (∀ P ∈ A2, 7 ≤ (neighbors P).ncard ∧ (neighbors P).ncard ≤ 64) ∧
    (∃ P ∈ A2, (neighbors P).ncard = 7) ∧ (∃ P ∈ A2, (neighbors P).ncard = 64) :=
  ⟨triangle,fun P a => ⟨(allDegrees P).1 a,(allDegrees P).2⟩,attain7,attain64⟩
end
end PG.Sv.Seven
