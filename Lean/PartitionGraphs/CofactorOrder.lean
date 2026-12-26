import PartitionGraphs.PaperFilter
namespace PG.Arith
open Te
noncomputable section
variable {r n : ℕ}

def deleted (I : Row r n) (a : Fin n) (j : Fin (r+2)) : Row r n :=
  (Fin.cons a I) ∘ j.succAbove

def coefficient (x : Fin n → E r) (I : Row r n) (a : Fin n) (j : Fin (r+2)) :=
  (-1 : ℝ)^(j.val+1) * (Hm x (deleted I a j)).det

theorem coefficient_first (x : Fin n → E r) (I : Row r n) (a : Fin n) :
    coefficient x I a 0 = -(Hm x I).det := by
  have h : deleted I a 0 = I := by funext i; simp [deleted]
  simp [coefficient,h]

theorem coefficient_rest (x : Fin n → E r) (I : Row r n) (a : Fin n) (j : Fin (r+1)) :
    coefficient x I a j.succ = (Hm x (Function.update I j a)).det := by
  have h : Function.update I j a = deleted I a j.succ ∘ j.cycleRange := by
    funext i
    simp only [deleted,Function.comp_apply,Fin.succAbove_cycleRange]
    by_cases e : i = j
    · simp [e]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun u => e (Fin.succ_injective _ u))]
    simp [e]
  have e : (Hm x (Function.update I j a)).det =
      (Equiv.Perm.sign j.cycleRange : ℤ) * (Hm x (deleted I a j.succ)).det := by
    rw [h,← Matrix.det_permute];rfl
  rw [e,Fin.sign_cycleRange,coefficient,Fin.val_succ,pow_succ,pow_succ]
  simp

theorem opposite_iff (x : Fin n → E r) (I : Row r n) (a : Fin n) (j : Fin (r+1))
    (b : signs x I ≠ none) :
    coefficient x I a 0 * coefficient x I a j.succ < 0 ↔
      signs x (Function.update I j a) = signs x I := by
  rw [coefficient_first,coefficient_rest,neg_mul,neg_neg_iff_pos]
  exact (sameDir ((active _).mp b)).symm
end
end PG.Arith
