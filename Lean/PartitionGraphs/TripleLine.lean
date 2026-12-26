import PartitionGraphs.Basic
namespace PG.Contact
noncomputable section
set_option maxHeartbeats 8000000
set_option linter.unusedTactic false
abbrev X := Fin 4 → ℝ
abbrev I := Fin 5
def H (x : X) := x 0 + x 1 + x 2 + x 3 = 1
def F (i : I) (x : X) : ℝ := ![0,-x 0,-x 1,-x 2,-x 3] i
def D (i j : I) (x : X) : ℝ :=
  let a := x 2 - x 3
  let b := x 1 - x 3
  let c := x 1 - x 2
  let d := x 0 - x 3 - 4*(x 1 + x 2)
  let e := x 0 - x 2 + 4*(x 1 + x 3)
  let f := -x 0 + x 1 + 4*(x 2 + x 3)
  ![![0,0,0,0,0],![0,0,a,b,c],![0,-a,0,d,e],![0,-b,-d,0,f],![0,-c,-e,-f,0]] i j

def L (t : ℝ) (i j : I) (x : X) := F i x - F j x + t * D i j x
def cyc (i j k : I) (x : X) := D i j x + D j k x + D k i x

def peak (i j k : I) (x : X) := H x ∧ F i x = F j x ∧ F i x = F k x ∧
  ∀ l : I, l ≠ i → l ≠ j → l ≠ k → F l x < F i x

theorem anti (t : ℝ) (i j : I) (x : X) : L t i j x = -L t j i x := by
  fin_cases i <;> fin_cases j <;> norm_num [L,F,D] <;> ring

theorem low (i j k : I) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    ∃ x, peak i j k x ∧ cyc i j k x < 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact (a rfl).elim | exact (b rfl).elim | exact (c rfl).elim | skip
  · refine ⟨![0,0,1/4,3/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,1/4,0,3/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,1/4,3/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,0,3/4,1/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![1/4,0,0,3/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![1/4,0,3/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,3/4,0,1/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![3/4,0,0,1/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![3/4,1/4,0,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,3/4,1/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![3/4,0,1/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![1/4,3/4,0,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,0,3/4,1/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,3/4,0,1/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,3/4,1/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,0,1/4,3/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-1/8,-1/8,-1/8,11/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-3/8,-3/8,17/8,-3/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,1/4,0,3/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-3/8,-3/8,-3/8,17/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-3/8,17/8,-3/8,-3/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,1/4,3/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-1/8,-1/8,11/8,-1/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-1/8,11/8,-1/8,-1/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,0,1/4,3/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![3/4,0,0,1/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![3/4,0,1/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,0,3/4,1/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-3/8,-3/8,-3/8,17/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-1/8,-1/8,11/8,-1/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![1/4,0,0,3/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-1/8,-1/8,-1/8,11/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![11/8,-1/8,-1/8,-1/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![1/4,0,3/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-3/8,-3/8,17/8,-3/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![17/8,-3/8,-3/8,-3/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,1/4,0,3/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![1/4,0,0,3/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![1/4,3/4,0,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,3/4,0,1/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-1/8,-1/8,-1/8,11/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-1/8,11/8,-1/8,-1/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![3/4,0,0,1/4],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-3/8,-3/8,-3/8,17/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![17/8,-3/8,-3/8,-3/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![3/4,1/4,0,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-3/8,17/8,-3/8,-3/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![11/8,-1/8,-1/8,-1/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,1/4,3/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![1/4,0,3/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![3/4,1/4,0,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![0,3/4,1/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-3/8,-3/8,17/8,-3/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-3/8,17/8,-3/8,-3/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![3/4,0,1/4,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-1/8,-1/8,11/8,-1/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![11/8,-1/8,-1/8,-1/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![1/4,3/4,0,0],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![-1/8,11/8,-1/8,-1/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]
  · refine ⟨![17/8,-3/8,-3/8,-3/8],?_⟩; norm_num [peak,H,F,cyc,D,Fin.forall_fin_succ]

theorem lemma61 (i j k : I) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    ∃ x y, peak i j k x ∧ peak i j k y ∧ cyc i j k x < 0 ∧ 0 < cyc i j k y := by
  obtain ⟨x,u,v⟩ := low i j k a b c
  obtain ⟨y,⟨h,e,f,g⟩,w⟩ := low i k j b a c.symm
  refine ⟨x,y,u,⟨h,f,e,fun l r s t => g l r t s⟩,v,?_⟩
  have r (i j : I) : D i j y = -D j i y := by
    have z := anti 1 i j y
    unfold L at z
    linarith
  unfold cyc at *
  linarith [r i j,r j k,r k i]
end
end PG.Contact
