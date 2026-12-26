import PartitionGraphs.ArcSum
import PartitionGraphs.ArcUnique
import PartitionGraphs.Sv15
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
namespace PG.Sv
noncomputable section
open Finset
set_option maxHeartbeats 220000

theorem nodes : (Set.univ : Set Node).ncard = 3217259 := by
  have e : (Set.univ : Set Node) = A1 ∪ A2 := Set.ext fun P => iff_of_true trivial (x3 P)
  have a := Set.finite_of_ncard_pos (s := A1) (by rw [x1]; decide)
  have b := Set.finite_of_ncard_pos (s := A2) (by rw [x2]; decide)
  rw [e, Set.ncard_union_eq (Set.disjoint_left.2 fun _ u v => x4 u v) a b,x1,x2]

theorem half (r : Bool) :
    (L.map (result r)).sum =
      ∑ i ∈ range (if r then 5 else 8), ∑ b ∈ range 6, (fiber r (swp r (5+i)) b).ncard := by
  rw [← List.sum_toFinset _ L1]
  have e : ∀ l, result r l =
      ∑ i ∈ range (if r then 5 else 8), ∑ b ∈ range 6, pc (am r i b l) := by
    intro l
    unfold result
    simp only [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [List.sum_toFinset _ L1,fiberCount r i b _ (mem_range.1 hb)]
  have := mem_range.1 hi
  split at this <;> omega

theorem arcTotal : (∑ p ∈ range 13, ∑ b ∈ range 6, (byMove p b).ncard) = 126273150 := by
  have e : 13 = 5+8 := rfl
  rw [e,sum_range_add,show 126273150 = 49320744 + 76952406 by rfl,
    ← sumtrue,← sumfalse,half,half]
  refine congrArg₂ Nat.add ?_ ?_
  · refine sum_congr rfl fun p hp => ?_
    have u : p < 5 := mem_range.1 hp
    have g : swp true (5+p) = p := by interval_cases p <;> decide
    simp only [byMove,decide_eq_true u,g]
  · refine sum_congr rfl fun p hp => ?_
    simp [byMove,swp]

theorem edgeCount : (G S 6).edgeSet.ncard = 63136575 := by
  classical
  have fn := Set.finite_of_ncard_pos (s := (Set.univ : Set Node)) (by rw [nodes]; decide)
  let : Finite Node := Set.finite_univ_iff.mp fn
  let : Fintype Node := Fintype.ofFinite Node
  let F (p b : ℕ) := (byMove p b).toFinset
  let B (p : ℕ) := (range 6).biUnion (F p)
  have bm' : ∀ p z, z ∈ B p ↔ ∃ b < 6, z ∈ byMove p b := by
    intros
    simp [B,F]
  have bc : ∀ p < 13, (B p).card = ∑ b ∈ range 6, (byMove p b).ncard := by
    intro p hp
    unfold B
    rw [card_biUnion]
    · exact sum_congr rfl fun b _ => (Set.ncard_eq_toFinset_card' _).symm
    intro a ha b hb n
    refine disjoint_left.2 fun z x y => n ?_
    exact (uniqueArc hp (mem_range.1 ha) (mem_range.1 hb)
      (Set.mem_toFinset.1 x) (Set.mem_toFinset.1 y)).2
  have w : (univ.filter fun z : Node × Node => (G S 6).Adj z.1 z.2) = (range 13).biUnion B := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_range,bm',covered]
  have t : ((range 13).biUnion B).card = 126273150 := by
    rw [card_biUnion,← arcTotal]
    · exact sum_congr rfl (fun p hp => bc p (mem_range.1 hp))
    intro p hp q _ n
    refine disjoint_left.2 fun z x y => n ?_
    obtain ⟨b,hb,m⟩ := (bm' p z).1 x
    obtain ⟨d,hd,l⟩ := (bm' q z).1 y
    exact (uniqueArc (mem_range.1 hp) hb hd m l).1
  have u := (G S 6).two_mul_card_edgeFinset
  rw [w,t] at u
  rw [← (G S 6).coe_edgeFinset,Set.ncard_coe_finset]
  omega
end
end PG.Sv
