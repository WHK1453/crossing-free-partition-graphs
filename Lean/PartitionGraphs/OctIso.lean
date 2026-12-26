import PartitionGraphs.OctWalk
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
namespace PG.Oct
open Eight Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
theorem withinZero (P Q : Node) : within P Q 0 ↔ P = Q := by
  constructor
  · rintro ⟨p,h⟩
    cases p <;> simp_all
  · rintro rfl
    exact ⟨.nil,by simp⟩
theorem adjT (x y : Name) :
    y.val ∈ targets x.val ↔ graph.Adj (unpack x) (unpack y) := by
  rw [targetSpec,pathT,succWithin,withinZero]
  constructor
  · rintro ⟨_,n,e|⟨R,m,t⟩⟩
    · exact (n (congrArg Subtype.val (uniqueName e))).elim
    · rw [(withinZero _ _).mp t] at m
      exact m.symm
  · intro a
    refine ⟨y.property,fun e => a.ne ?_,Or.inr ⟨_,a.symm,(withinZero _ _).mpr rfl⟩⟩
    exact congrArg unpack (Subtype.ext e.symm)
def encoded : SimpleGraph Name where
  Adj x y := y.val ∈ targets x.val
  symm := ⟨fun x y h => (adjT y x).mpr ((adjT x y).mp h).symm⟩
  loopless := ⟨fun x h => ((adjT x x).mp h).ne rfl⟩
def graphIso : encoded ≃g G S 4 where
  toEquiv := namesEquiv
  map_rel_iff' := by intro x y;exact (adjT x y).symm

local instance : Fintype Node := Fintype.ofEquiv Name namesEquiv
theorem degreeT (x : Name) : graph.degree (namesEquiv x) = (targets x.val).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun j m => namesEquiv ⟨j,((targetSpec _ _).mp m).1⟩) ?_ ?_ ?_
  · intro j m
    rw [SimpleGraph.mem_neighborFinset]
    exact (adjT x ⟨j,((targetSpec _ _).mp m).1⟩).mp m
  · intro a ha b hb e
    exact congrArg Subtype.val (namesEquiv.injective e)
  · intro P h
    obtain ⟨y,rfl⟩ := namesEquiv.surjective P
    rw [SimpleGraph.mem_neighborFinset] at h
    exact ⟨y.val,(adjT x y).mpr h,rfl⟩

theorem edgeCount : (G S 4).edgeSet.ncard = 11730 := by
  have e : ∑ P : Node, graph.degree P = 23460 := by
    rw [← Equiv.sum_comp namesEquiv (fun P => graph.degree P)]
    simp only [degreeT]
    exact (Finset.sum_attach vertices (fun i => (targets i).card)).trans directed
  have u := graph.sum_degrees_eq_twice_card_edges
  rw [e] at u
  rw [← graph.coe_edgeFinset,Set.ncard_coe_finset]
  omega
end
end PG.Oct
