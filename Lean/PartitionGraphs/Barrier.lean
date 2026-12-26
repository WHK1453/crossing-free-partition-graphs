import PartitionGraphs.WordCount
import PartitionGraphs.Codes
namespace PG.Arith
noncomputable section
open MvPolynomial Filter Topology
variable {σ ι κ : Type} [Fintype σ] [Fintype ι] [Fintype κ]
def idx (σ : Type) [Fintype σ] := Fintype.equivFin (Option σ)
def widen (p : Expr σ) := rename (idx σ ∘ some) p

def barrier (D : ι → Expr σ) (Z : κ → Expr σ) :=
  (∑ i, (widen (Z i))^2) + (X (idx σ none) * ∏ i, widen (D i) - 1)^2

theorem evalReal (p : Poly m ℚ) (x : Space m) : val (toReal p) x = aeval x p := by
  rw [val, toReal, aeval_eq_eval, eval_map]; rfl

theorem barrierVal (D : ι → Expr σ) (Z : κ → Expr σ) (x : Space (Fintype.card (Option σ))) :
    val (toReal (barrier D Z)) x =
      (∑ i, val (toReal (widen (Z i))) x ^ 2) +
      (x (idx σ none) * ∏ i, val (toReal (widen (D i))) x - 1)^2 := by
  simp only [evalReal,barrier,map_add,map_sum,map_pow,map_sub,map_mul,aeval_X,map_prod,map_one]

theorem barrierSetup (D : ι → Expr σ) (Z : κ → Expr σ) {L : ℕ} (e : Even L) (j : 1 < L) :
    Setup (val (toReal (barrier D Z))) (fun i => val (toReal (widen (D i)))) L := by
  refine ⟨val_cont _,fun _ => val_cont _,?_,?_,e,by omega⟩
  · intro x
    rw [barrierVal]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  · intro x i h
    rw [barrierVal,Finset.prod_eq_zero (Finset.mem_univ i) h,mul_zero]
    norm_num
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem signFeasibility (D : ι → Expr σ) (Z : κ → Expr σ) {L : ℕ} (e : Even L) (j : 1 < L)
    (h : (barrier D Z).totalDegree < L) :
    0 < wordCount (barrier D Z) (fun i => widen (D i)) h j ↔
      ∃ y : σ → ℝ, (∀ i, 0 < aeval y (D i)) ∧ (∀ i, aeval y (Z i) = 0) := by
  rw [wordCorrect _ _ _ _ (barrierSetup D Z e j)]
  constructor
  · rintro ⟨x,a,b⟩
    rw [barrierVal,add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at b
    refine ⟨x ∘ (idx σ ∘ some),?_,?_⟩
    · simpa only [evalReal,widen,aeval_rename] using a
    · intro i
      simpa only [evalReal,widen,aeval_rename] using sq_eq_zero_iff.mp (b.1 i (Finset.mem_univ _))
  · rintro ⟨y,u,v⟩
    let z := ∏ i, aeval y (D i)
    have nz : z ≠ 0 := (Finset.prod_pos fun i _ => u i).ne'
    let x : Space (Fintype.card (Option σ)) := fun k => ((idx σ).symm k).elim z⁻¹ y
    have w (p : Expr σ) : val (toReal (widen p)) x = aeval y p := by
      rw [evalReal,widen,aeval_rename]
      rw [show x ∘ (idx σ ∘ some) = y by ext i; simp [x]]
    refine ⟨x,fun i => by rw [w]; exact u i,?_⟩
    have xx : x (idx σ none) = z⁻¹ := by simp [x]
    rw [barrierVal,xx]
    simp only [w,v,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    rw [inv_mul_cancel₀ nz]; norm_num

def realizations (D : ι → Expr σ) (Z : κ → Expr σ) : ℚ :=
  let L := 2 * ((barrier D Z).totalDegree + 1)
  wordCount (barrier D Z) (fun i => widen (D i)) (L := L) (by unfold L; omega) (by unfold L; omega)

theorem realizations_iff (D : ι → Expr σ) (Z : κ → Expr σ) :
    0 < realizations D Z ↔ ∃ y : σ → ℝ, (∀ i, 0 < aeval y (D i)) ∧ (∀ i, aeval y (Z i) = 0) :=
  signFeasibility D Z (even_two_mul _) _ _

theorem realizations_nat (D : ι → Expr σ) (Z : κ → Expr σ) :
    ∃ n : ℕ, realizations D Z = (n : ℚ) := by
  let L := 2 * ((barrier D Z).totalDegree + 1)
  have h := wordExact _ _ (by unfold L; omega) (by unfold L; omega)
    (barrierSetup D Z (L := L) (even_two_mul _) (by unfold L; omega))
  obtain ⟨_,u⟩ := h.exists
  obtain ⟨_,_,e⟩ := u.exists
  exact e
end
end PG.Arith
