import PartitionGraphs.Checks
import PartitionGraphs.Normalized
namespace PG
namespace Cage

def displayed : Rw :=
  ⟨0,6,2,[(0,13594230438920315),(18,2691536302297480167)],
    [(6,1753695224550304769),(7,275114447189874762),(8,676320860996220951)]⟩

theorem displayedIdentity : ok 3 25 13 q col displayed = true := by decide +kernel
theorem displayedBlock :
    ¬Disjoint (hu (insert (pt 3 q 0) (pa 3 25 q col 6)))
      (hu ((pa 3 25 q col 2).erase (pt 3 q 0))) :=
  (ok_s le_rfl (tb0 3 T) displayedIdentity).2.2

end Cage
namespace Sections
open Vi Finset
noncomputable section
theorem moveRay : PositivePath id (LinearMap.proj 2) {a,b,c} 2 {{b,c},{a}} {{c},{a,b}} := by
  have ab : a ≠ b := by intro e; have := congrFun e 0; norm_num [a,b] at this
  have ac : a ≠ c := by intro e; have := congrFun e 0; norm_num [a,c] at this
  have bc : b ≠ c := by intro e; have := congrFun e 0; norm_num [b,c] at this
  have pair (A B : Finset (E 3)) (h : Sc id A B) (u : A.Nonempty) (v : B.Nonempty)
      (z : A ∪ B = {a,b,c}) : Ok id {a,b,c} 2 {A,B} := by
    have ne : A ≠ B := by
      obtain ⟨x,hx⟩ := u
      exact fun e => sj h hx (e ▸ hx)
    refine ⟨?_,?_,?_,card_pair ne⟩
    · simp [u,v]
    · intro X i Y j n
      simp only [mem_insert,mem_singleton] at i j
      rcases i with rfl|rfl <;> rcases j with rfl|rfl
      · contradiction
      · exact h
      · exact h.s
      · contradiction
    · simpa using z
  refine .single ⟨pair _ _ ray.1 (by simp) (by simp) ?_,
    pair _ _ ray.2.1.s (by simp) (by simp) ?_,b,one_pos,∅,{c},{a},?_,?_,?_,?_⟩
  · ext; simp; tauto
  · ext; simp; tauto
  · simpa using bc
  · simpa using ab.symm
  · simp
  · simp [Finset.pair_comm b a]

def minor (a b : ℝ) : ℝ := Matrix.det !![a,b;1,1]
theorem minorValues (x : ℝ) : (minor 0 1,minor 0 x,minor 1 x) = (-1,-x,1-x) := by
  simp [minor,Matrix.det_fin_two]

end
end Sections
end PG
