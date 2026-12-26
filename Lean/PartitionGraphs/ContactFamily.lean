import PartitionGraphs.TripleLine
namespace PG.Contact
noncomputable section
set_option maxHeartbeats 12000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
def tip (t : ℝ) (i j : I) (x : X) := H x ∧ L t i j x = 0 ∧
  (∀ s : I, s ≠ i → s ≠ j → 0 < L t i s x) ∧
  ∃ r : I, r ≠ i ∧ r ≠ j ∧ 0 < L t r j x

def crossing (a b c d : X) :=
  (∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
    ∀ l, u*a l + (1-u)*b l = v*c l + (1-v)*d l) ∧
  ∃ i j, (a i-b i)*(c j-d j) ≠ (a j-b j)*(c i-d i)

def contact (t : ℝ) (i j : I) :=
  (∃ x y, H x ∧ H y ∧ L t i j x ≠ L t i j y) ∧
  ∃ a b c d, tip t i j a ∧ tip t i j b ∧ tip t j i c ∧ tip t j i d ∧ crossing a b c d

theorem bounds {t : ℝ} (h : 0 < t) (s : t < 1/100000) :
    0 < t^2 ∧ t^2 < t/100000 ∧ 0 < t^3 ∧ t^3 < t^2/100000 ∧ 0 < t^4 ∧ t^4 < t^3/100000 := by
  refine ⟨by positivity,?_,by positivity,?_,by positivity,?_⟩
  · linarith [mul_lt_mul_of_pos_left s h]
  · linarith [mul_lt_mul_of_pos_left s (show 0 < t^2 by positivity)]
  · linarith [mul_lt_mul_of_pos_left s (show 0 < t^3 by positivity)]

theorem edge01 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 0 1 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,1,0,0],?_⟩,
    ![0,t/4,3*t/4 + 1/4,3/4 - t], ![0,1/4 - t/4,3/4,t/4],
    ![0,-t/4,t/4 + 3/4,1/4], ![0,t/4 + 3/4,1/4,-t/4], ?_, ?_, ?_, ?_, ⟨1/4,3/4,?_⟩, ⟨1,2,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,2,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,4,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,2,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,4,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem edge02 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 0 2 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,1,0,0],?_⟩,
    ![t/4,0,3/4 - t/4,1/4], ![1/4 - t/4,0,t/4,3/4],
    ![-t/4,0,t/4 + 1/4,3/4], ![t/4 + 3/4,0,-t/4,1/4], ?_, ?_, ?_, ?_, ⟨1/4,3/4,?_⟩, ⟨0,2,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,1,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,3,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,1,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,3,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem edge03 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 0 3 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,0,1,0],?_⟩,
    ![t/4,t/12 + 3/4,0,1/4 - t/3], ![3/4 - t/4,1/4,0,t/4],
    ![-t/4,t/4 + 1/4,0,3/4], ![t/4 + 1/4,3/4,0,-t/4], ?_, ?_, ?_, ?_, ⟨3/4,1/4,?_⟩, ⟨0,1,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,1,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,4,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,1,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,4,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem edge04 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 0 4 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,0,0,1],?_⟩,
    ![t/12 + 3/4,t/4,1/4 - t/3,0], ![3*t/4 + 1/4,3/4 - t,t/4,0],
    ![t/4 + 1/4,-t/4,3/4,0], ![t/4 + 3/4,1/4,-t/4,0], ?_, ?_, ?_, ?_, ⟨3/4,1/4,?_⟩, ⟨0,1,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,2,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,3,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,2,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,3,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem edge12 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 1 2 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,1,0,0],?_⟩,
    ![3*t^2/5 - 19*t/20 - 1/8,-3*t^2/5 + 11*t/20 - 1/8,4*t/5 - 1/8,11/8 - 2*t/5], ![8*t^2/3 - 25*t/12 - 3/8,-8*t^2/3 - 55*t/12 - 3/8,6*t + 17/8,2*t/3 - 3/8],
    ![t^2/3 - 19*t/12 - 3/8,-t^2/3 + 11*t/12 - 3/8,2*t/3 - 3/8,17/8], ![2*t^2 - 5*t/4 - 1/8,-2*t^2 - 11*t/4 - 1/8,4*t + 11/8,-1/8], ?_, ?_, ?_, ?_, ⟨5/8,3/8,?_⟩, ⟨0,2,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,3,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,4,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,3,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,4,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem edge13 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 1 3 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,1,0,0],?_⟩,
    ![-t/4,1/4,t/4,3/4], ![-2*t - 3/8,3*t/4 - 3/8,t/2 - 3/8,3*t/4 + 17/8],
    ![t/4,3/4,-t/4,1/4], ![-t - 1/8,t/4 - 1/8,t/2 - 1/8,t/4 + 11/8], ?_, ?_, ?_, ?_, ⟨3/4,1/4,?_⟩, ⟨0,1,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,0,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,2,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,0,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,2,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem edge14 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 1 4 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,1,0,0],?_⟩,
    ![-t/4,1/4,3/4,t/4], ![t - 1/8,11/8 - t/4,-t/4 - 1/8,-t/2 - 1/8],
    ![t/4,3/4,1/4,-t/4], ![2*t - 3/8,17/8 - 3*t/4,-3*t/4 - 3/8,-t/2 - 3/8], ?_, ?_, ?_, ?_, ⟨1/4,3/4,?_⟩, ⟨0,1,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,0,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,3,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,0,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,3,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem edge23 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 2 3 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,1,0,0],?_⟩,
    ![1/4,-t/4,t/4,3/4], ![11/8 - t/2,13*t/12 - 1/8,-17*t/12 - 1/8,5*t/6 - 1/8],
    ![3/4,t/4,-t/4,1/4], ![17/8 - 3*t/2,9*t/4 - 3/8,-13*t/4 - 3/8,5*t/2 - 3/8], ?_, ?_, ?_, ?_, ⟨1/4,3/4,?_⟩, ⟨0,1,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,0,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,4,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,0,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,4,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem edge24 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 2 4 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,1,0,0],?_⟩,
    ![1/4,-t/4,3/4,t/4], ![-3/8,-11*t/4 - 3/8,17/8,11*t/4 - 3/8],
    ![3/4,t/4,1/4,-t/4], ![-1/8,-5*t/4 - 1/8,11/8,5*t/4 - 1/8], ?_, ?_, ?_, ?_, ⟨3/4,1/4,?_⟩, ⟨0,1,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,0,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,1,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,0,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,1,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem edge34 (t : ℝ) (h : 0 < t) (s : t < 1/100000) : contact t 3 4 := by
  obtain ⟨p,q,r,z,u,v⟩ := bounds h s
  refine ⟨⟨![1,0,0,0],![0,0,1,0],?_⟩,
    ![15*t/4 - 3/8,17/8 - 25*t/4,t - 3/8,3*t/2 - 3/8], ![11/8 - 3*t/4,5*t/4 - 1/8,-3*t/2 - 1/8,t - 1/8],
    ![9*t/4 - 1/8,11/8 - 15*t/4,t - 1/8,t/2 - 1/8], ![17/8 - 5*t/4,25*t/12 - 3/8,-19*t/6 - 3/8,7*t/3 - 3/8], ?_, ?_, ?_, ?_, ⟨3/8,5/8,?_⟩, ⟨0,1,?_⟩⟩
  · norm_num [H,L,F,D] <;> intro e <;> linarith
  · refine ⟨?_,?_,?_,1,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,2,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,1,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · refine ⟨?_,?_,?_,2,by decide,by decide,?_⟩
    · norm_num [H] <;> ring
    · norm_num [L,F,D] <;> ring
    · intro i; fin_cases i <;> norm_num [L,F,D] <;> linarith
    · norm_num [L,F,D] <;> linarith
  · norm_num [Fin.forall_fin_succ] <;> repeat' first | constructor | ring1
  · norm_num <;> intro e <;> linarith

theorem lemma62 {t : ℝ} (h : 0 < t) (s : t < 1/100000) :
    ∀ i j : I, i < j → contact t i j := by
  intro i j n
  fin_cases i <;> fin_cases j <;> try solve | norm_num at n
  · exact edge01 t h s
  · exact edge02 t h s
  · exact edge03 t h s
  · exact edge04 t h s
  · exact edge12 t h s
  · exact edge13 t h s
  · exact edge14 t h s
  · exact edge23 t h s
  · exact edge24 t h s
  · exact edge34 t h s
end
end PG.Contact
