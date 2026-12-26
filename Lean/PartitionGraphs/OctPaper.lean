import PartitionGraphs.OctDiameter
import PartitionGraphs.Re4
namespace PG.Oct
open Finset Re
noncomputable section
set_option maxHeartbeats 3000000
theorem coordinates (i : Fin 4) :
    y (2*i.val) = a8 i - (20:ℝ) • Re.u8 i ∧
    y (2*i.val+1) = a8 i + (20:ℝ) • Re.u8 i := by
  fin_cases i <;> constructor <;> funext j <;> fin_cases j <;>
    norm_num [y,pt,q,T,gi,gr,a8,Re.u8,Fin.val_zero,Fin.val_one]
theorem pointSet : univ.biUnion B8 = S := by
  ext x
  rw [mem_biUnion,S_m]
  constructor
  · rintro ⟨i,_,e⟩
    have u := i.isLt
    rw [B8,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · exact ⟨_,by show 2*i.val+1 < 8; omega,(coordinates i).2⟩
    · exact ⟨_,by show 2*i.val < 8; omega,(coordinates i).1⟩
  · rintro ⟨j,m,rfl⟩
    let i : Fin 4 := ⟨j/2,by omega⟩
    refine ⟨i,mem_univ _,?_⟩
    rw [B8,mem_insert,mem_singleton,← (coordinates i).1,← (coordinates i).2]
    have a : i.val = j / 2 := rfl
    rcases (show j = 2*i.val+1 ∨ j = 2*i.val by omega) with e|e
    · exact Or.inl (congrArg y e)
    · exact Or.inr (congrArg y e)
def paperIso : encoded ≃g G (univ.biUnion B8) 4 := pointSet.symm ▸ graphIso
theorem appendixA :
    (univ.biUnion B8).card = 8 ∧ Gq (univ.biUnion B8) ∧
    Nat.card (Vx (univ.biUnion B8) 4) = 1371 ∧
    (G (univ.biUnion B8) 4).edgeSet.ncard = 11730 ∧
    (G (univ.biUnion B8) 4).Connected ∧
    (G (univ.biUnion B8) 4).diam = 6 := by
  rw [pointSet]
  exact ⟨S_c,gq,vertexCount,edgeCount,connected,diameter⟩
end
end PG.Oct
