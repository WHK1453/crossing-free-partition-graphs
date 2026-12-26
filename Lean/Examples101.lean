import PartitionGraphs.Formula11
import PartitionGraphs.MinorWords
open PG PG.Arith MvPolynomial

namespace Prop101Examples
def pairOrder : List (Fin 2 × Fin 2) := [(0,0),(0,1),(1,0),(1,1)]
def intSign (x : ℤ) : ℤ := if x < 0 then -1 else if x = 0 then 0 else 1
example : computeSig pairOrder intSign (fun i j => if i = j then (0 : ℤ) else 1) = 0 := by
  decide +kernel
example : computeSig pairOrder intSign (fun _ _ => (1 : ℤ)) = 1 := by
  decide +kernel
example : computeSig pairOrder intSign (fun i j => if i = j then (-2 : ℤ) else 0) = -2 := by
  decide +kernel
example : computeSig pairOrder intSign (fun _ _ => (0 : ℤ)) = 0 := by
  decide +kernel

example : zeroTest ((X 0 - 1 : Expr (Fin 1)) ^ 4) = true := by
  rw [zeroTest_iff]
  exact ⟨fun _ => 1,by norm_num⟩
example : zeroTest ((X 0 : Expr (Fin 1)) ^ 2 + 1) ≠ true := by
  rw [Ne,zeroTest_iff]
  rintro ⟨x,h⟩
  simp only [map_add,map_pow,map_one,aeval_X] at h
  linarith [sq_nonneg (x 0)]
example : 0 < realizations (fun _ : Unit => (X 0 : Expr (Fin 1)))
    (fun _ : Unit => (X 0 : Expr (Fin 1)) ^ 2 - 4) := by
  rw [realizations_iff]
  exact ⟨fun _ => 2, by norm_num, by norm_num⟩
example : (3 : WithTop ℕ) < rhoCount 40 4 := by
  apply (fixedSize 3 40 4 (by decide) (by decide)).mp
  intro S c
  exact (w12 S (by omega)).1
example : ¬ (3 : WithTop ℕ) < rhoCount 40 5 := by
  intro v
  have e := (fixedSize 3 40 5 (by decide) (by decide)).mpr v
  obtain ⟨S,n,_,_,_,_,h⟩ := w13 3 5 40 (Or.inr (Or.inl ⟨rfl,by decide,by decide⟩))
  exact h (e S n)
end Prop101Examples
