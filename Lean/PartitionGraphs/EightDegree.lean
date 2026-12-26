import PartitionGraphs.EightCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace PG.Eight
set_option maxRecDepth 800
set_option maxHeartbeats 1500000
theorem targetSpec (i j : Nat) :
    j ∈ targets i ↔ j ∈ vertices ∧ j ≠ i ∧ path i 1 j := by
  rw [targets,Finset.mem_filter,path_iff,ball,ball]
  change _ ∧ (step (orbit i) &&& (canonical ^^^ 2^i)).testBit j = true ↔ _
  rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow,names_iff]
  by_cases e : canonical.testBit j = true
  · by_cases h : i = j
    · subst j; simp [e]
    simp [e,h,Ne.symm h]
  simp [e]

theorem rowData (p : Nat × List Nat) (m : p ∈ table) :
    targets p.1 = p.2.toFinset ∧ p.2.Nodup := by
  have ok := List.all_eq_true.mp checked p m
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp ok
  have h := Nat.eq_of_beq_eq_true b
  have x : canonical.testBit p.1 = true :=
    (names_iff _).mp (List.mem_toFinset.mpr (shape.1 ▸ (List.mem_map_of_mem (f := Prod.fst) m)))
  have e : targets p.1 = p.2.toFinset := by
    ext j
    rw [targets,Finset.mem_filter,List.mem_toFinset,← complete,h]
    refine and_iff_right_of_imp ?_
    intro w
    apply (names_iff j).mpr
    by_cases u : j = p.1
    · exact u.symm ▸ x
    change (step (orbit p.1) &&& (canonical ^^^ 2^p.1)).testBit j = true at w
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow] at w
    simpa [Ne.symm u] using (Bool.and_eq_true _ _ |>.mp w).2
  exact ⟨e,(ordered _ a).nodup⟩

def half (i : Nat) (s : Finset Nat) := (s.filter (fun j => i < j)).card
theorem aggregate (targets : Nat → Finset Nat) (s : List Nat) (l : List (Nat × List Nat)) (e : l.map Prod.fst = s)
    (d : s.Nodup) (h : ∀ p ∈ l, targets p.1 = p.2.toFinset ∧ p.2.Nodup) :
    (∑ i ∈ s.toFinset, (targets i).card) = total l ∧
    (∑ i ∈ s.toFinset, half i (targets i)) = (l.map lower).sum := by
  rw [List.sum_toFinset _ d,List.sum_toFinset _ d,← e,List.map_map,List.map_map]
  constructor
  · unfold total
    exact congrArg List.sum (List.map_congr_left (fun p m =>
      (congrArg Finset.card (h p m).1).trans (List.toFinset_card_of_nodup (h p m).2)))
  · refine congrArg List.sum (List.map_congr_left ?_)
    intro p m
    dsimp only [Function.comp,lower,half]
    rw [(h p m).1,List.filter_toFinset]
    exact List.toFinset_card_of_nodup ((h p m).2.filter _)
theorem directed : ∑ i ∈ vertices, (targets i).card = 23460 :=
  (aggregate targets names table shape.1 (ordered _ names_ok.1).nodup rowData).1.trans shape.2
theorem oriented : ∑ i ∈ vertices, half i (targets i) = 11730 :=
  (aggregate targets names table shape.1 (ordered _ names_ok.1).nodup rowData).2.trans lowerTotal
end PG.Eight
