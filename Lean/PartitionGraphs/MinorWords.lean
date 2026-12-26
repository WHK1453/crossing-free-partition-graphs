import PartitionGraphs.Barrier
import PartitionGraphs.Te4
namespace PG.Arith
open MvPolynomial
noncomputable section

variable {σ ι κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] {r n : ℕ}

theorem barrierDegree (D : ι → Expr σ) (Z : κ → Expr σ)
    (d : ∀ i, (D i).totalDegree ≤ r) (z : ∀ j, (Z j).totalDegree ≤ r)
    {M : ℕ} (a : Fintype.card ι ≤ M) (b : 1 ≤ M) :
    (barrier D Z).totalDegree < 2*r*M + 4 := by
  have u (p : Expr σ) : (widen p).totalDegree ≤ p.totalDegree := totalDegree_rename_le _ _
  have v := Nat.mul_le_mul_left r b
  have g : (∏ i, widen (D i)).totalDegree ≤ r*M := by
    apply (totalDegree_finsetProd _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ r (fun i _ => (u _).trans (d i))).trans
    rw [smul_eq_mul,Finset.card_univ,mul_comm]; exact Nat.mul_le_mul_left _ a
  unfold barrier
  apply (totalDegree_add _ _).trans_lt
  rw [max_lt_iff]
  constructor
  · have j : (∑ i, widen (Z i)^2).totalDegree ≤ 2*r :=
      totalDegree_finsetSum_le fun i _ => (totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ ((u _).trans (z i)))
    rw [mul_assoc]; omega
  · apply (totalDegree_pow _ _).trans_lt
    have j : (X (idx σ none) * ∏ i, widen (D i) - 1).totalDegree ≤ 1 + r*M := by
      apply (totalDegree_sub _ _).trans
      rw [totalDegree_one,max_eq_left (Nat.zero_le _)]
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      exact Nat.add_le_add_left g _
    rw [mul_assoc]; omega

def frame (p : Fin n → Fin r → Expr σ) (I : Fin (r+1) → Fin n) :
    Matrix (Fin (r+1)) (Fin (r+1)) (Expr σ) :=
  Matrix.of fun i => Fin.snoc (α := fun _ => Expr σ) (p (I i)) 1

omit [Fintype σ] in
theorem minorVal (p : Fin n → Fin r → Expr σ) (I : Fin (r+1) → Fin n) (y : σ → ℝ) :
    aeval y (frame p I).det = (Hm (fun i j => aeval y (p i j)) I).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  change aeval y (frame p I i j) = _
  cases j using Fin.lastCases <;> simp [Hm,frame]

omit [Fintype σ] in
theorem minorDegree (p : Fin n → Fin r → Expr σ) (u : ∀ i j, (p i j).totalDegree ≤ 1)
    (I : Fin (r+1) → Fin n) : (frame p I).det.totalDegree ≤ r := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro f _
  apply (totalDegree_mul _ _).trans
  have c (a : ℤ) : (a : Expr σ).totalDegree = 0 := by
    rw [← map_intCast (C : ℚ →+* Expr σ),totalDegree_C]
  rw [c,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  rw [Fin.sum_univ_castSucc]
  simp only [frame, Matrix.of_apply, Fin.snoc_last, totalDegree_one, add_zero, Fin.snoc_castSucc]
  apply (Finset.sum_le_card_nsmul _ _ 1 (fun i _ => u _ i)).trans
  simp

def oriented (p : Fin n → Fin r → Expr σ) (J : ι → Fin (r+1) → Fin n) (s : ι → Bool)
    (i : ι) := if s i then (frame p (J i)).det else -(frame p (J i)).det

theorem determinantCriterion (p : Fin n → Fin r → Expr σ)
    (u : ∀ i j, (p i j).totalDegree ≤ 1)
    (J : ι → Fin (r+1) → Fin n) (K : κ → Fin (r+1) → Fin n) (s : ι → Bool)
    (M : ℕ) (a : Fintype.card ι ≤ M) (b : 1 ≤ M) :
    ∃ h : (barrier (oriented p J s) (fun i => (frame p (K i)).det)).totalDegree < 2*r*M + 4,
    0 < wordCount _ (fun i => widen (oriented p J s i)) h (by omega) ↔
    ∃ y : σ → ℝ,
      (∀ i, if s i then 0 < (Hm (fun a j => aeval y (p a j)) (J i)).det
                    else (Hm (fun a j => aeval y (p a j)) (J i)).det < 0) ∧
      (∀ i, (Hm (fun a j => aeval y (p a j)) (K i)).det = 0) := by
  have h (i) : (oriented p J s i).totalDegree ≤ r := by
    unfold oriented
    split
    · exact minorDegree p u _
    · rw [totalDegree_neg]; exact minorDegree p u _
  refine ⟨barrierDegree _ _ h (fun i => minorDegree p u (K i)) a b,?_⟩
  rw [signFeasibility _ _ (by exact ⟨r*M+2,by ring⟩)]
  apply exists_congr
  intro y
  simp only [minorVal]
  apply and_congr_left'
  apply forall_congr'
  intro i
  unfold oriented
  split <;> simp [minorVal]
end
end PG.Arith
