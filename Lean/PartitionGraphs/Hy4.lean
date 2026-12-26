import PartitionGraphs.Com

namespace PG.Hy

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

noncomputable section

def Nn (p q r s : ℝ) : Prop :=
  (¬0 < p ∧ ¬0 < q ∧ ¬0 < r ∧ ¬0 < s) ∨ (0 < p ∧ 0 < q ∧ 0 < r) ∨ (0 < p ∧ 0 < q ∧ 0 < s) ∨
    (0 < p ∧ 0 < r ∧ 0 < s) ∨ (0 < q ∧ 0 < r ∧ 0 < s)

theorem nn_c {p q r s p' q' r' s' : ℝ} (h : Nn p q r s) (a : 0 < p ↔ 0 < p')
    (b : 0 < q ↔ 0 < q') (c : 0 < r ↔ 0 < r') (e : 0 < s ↔ 0 < s') : Nn p' q' r' s' := by
  rw [Nn, a, b, c, e] at h
  exact h

theorem cd (c : Fin 4 → ℝ) : (Finset.univ.filter fun t => 0 < c t).card =
    (if 0 < c 0 then 1 else 0) + (if 0 < c 1 then 1 else 0) + (if 0 < c 2 then 1 else 0) +
      (if 0 < c 3 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_four]

theorem nn_o {c : Fin 4 → ℝ} (h : (Finset.univ.filter fun t => 0 < c t).card ≠ 1 ∧
    (Finset.univ.filter fun t => 0 < c t).card ≠ 2) : Nn (c 0) (c 1) (c 2) (c 3) := by
  rw [cd] at h
  rw [Nn]
  by_cases a : 0 < c 0 <;> by_cases b : 0 < c 1 <;> by_cases e : 0 < c 2 <;>
    by_cases f : 0 < c 3 <;> simp [a, b, e, f] at h ⊢

theorem pl {A B C H s : ℝ} (hs : s = 1 ∨ s = -1) (ah : A ≠ H) (bc : B ≠ C) (ac : A ≠ C)
    (bh : B ≠ H)
    (h1 : (0 < A - H → Nn (-(s * H)) (H - B) (C - H) (-1)) ∧
      (A - H < 0 → Nn (- -(s * H)) (-(H - B)) (-(C - H)) (- -1)))
    (h2 : (0 < B - C → Nn (-(s * C)) (C - A) (H - C) 1) ∧
      (B - C < 0 → Nn (- -(s * C)) (-(C - A)) (-(H - C)) (-1)))
    (h3 : (0 < C - B → Nn (A - B) 1 (-(s * B)) (B - H)) ∧
      (C - B < 0 → Nn (-(A - B)) (-1) (- -(s * B)) (-(B - H))))
    (h4 : (0 < H - A → Nn (B - A) (-1) (-(s * A)) (A - C)) ∧
      (H - A < 0 → Nn (-(B - A)) (- -1) (- -(s * A)) (-(A - C))))
    (h5 : Nn (-A) C B (-H)) : False := by
  rcases lt_or_gt_of_ne ah with u | u <;> rcases lt_or_gt_of_ne bc with v | v
  · have a1 := h1.2 (by linarith)
    have a2 := h2.2 (by linarith)
    have a3 := h3.1 (by linarith)
    have a4 := h4.1 (by linarith)
    clear h1 h2 h3 h4
    rcases lt_or_gt_of_ne ac with w | w <;> rcases lt_or_gt_of_ne bh with z | z <;>
      rcases hs with rfl | rfl <;>
      rcases a1 with a1 | a1 | a1 | a1 | a1 <;> first | (exfalso; linarith) | skip
    all_goals rcases a2 with a2 | a2 | a2 | a2 | a2 <;> first | (exfalso; linarith) | skip
    all_goals rcases a3 with a3 | a3 | a3 | a3 | a3 <;> first | (exfalso; linarith) | skip
    all_goals rcases a4 with a4 | a4 | a4 | a4 | a4 <;> first | (exfalso; linarith) | skip
    all_goals rcases h5 with h5 | h5 | h5 | h5 | h5 <;> first | (exfalso; linarith) | skip
  · have a1 := h1.2 (by linarith)
    have a2 := h2.1 (by linarith)
    have a3 := h3.2 (by linarith)
    have a4 := h4.1 (by linarith)
    clear h1 h2 h3 h4
    rcases lt_or_gt_of_ne ac with w | w <;> rcases lt_or_gt_of_ne bh with z | z <;>
      rcases hs with rfl | rfl <;>
      rcases a1 with a1 | a1 | a1 | a1 | a1 <;> first | (exfalso; linarith) | skip
    all_goals rcases a2 with a2 | a2 | a2 | a2 | a2 <;> first | (exfalso; linarith) | skip
    all_goals rcases a3 with a3 | a3 | a3 | a3 | a3 <;> first | (exfalso; linarith) | skip
    all_goals rcases a4 with a4 | a4 | a4 | a4 | a4 <;> first | (exfalso; linarith) | skip
    all_goals rcases h5 with h5 | h5 | h5 | h5 | h5 <;> first | (exfalso; linarith) | skip
  · have a1 := h1.1 (by linarith)
    have a2 := h2.2 (by linarith)
    have a3 := h3.1 (by linarith)
    have a4 := h4.2 (by linarith)
    clear h1 h2 h3 h4
    rcases lt_or_gt_of_ne ac with w | w <;> rcases lt_or_gt_of_ne bh with z | z <;>
      rcases hs with rfl | rfl <;>
      rcases a1 with a1 | a1 | a1 | a1 | a1 <;> first | (exfalso; linarith) | skip
    all_goals rcases a2 with a2 | a2 | a2 | a2 | a2 <;> first | (exfalso; linarith) | skip
    all_goals rcases a3 with a3 | a3 | a3 | a3 | a3 <;> first | (exfalso; linarith) | skip
    all_goals rcases a4 with a4 | a4 | a4 | a4 | a4 <;> first | (exfalso; linarith) | skip
    all_goals rcases h5 with h5 | h5 | h5 | h5 | h5 <;> first | (exfalso; linarith) | skip
  · have a1 := h1.1 (by linarith)
    have a2 := h2.1 (by linarith)
    have a3 := h3.2 (by linarith)
    have a4 := h4.2 (by linarith)
    clear h1 h2 h3 h4
    rcases lt_or_gt_of_ne ac with w | w <;> rcases lt_or_gt_of_ne bh with z | z <;>
      rcases hs with rfl | rfl <;>
      rcases a1 with a1 | a1 | a1 | a1 | a1 <;> first | (exfalso; linarith) | skip
    all_goals rcases a2 with a2 | a2 | a2 | a2 | a2 <;> first | (exfalso; linarith) | skip
    all_goals rcases a3 with a3 | a3 | a3 | a3 | a3 <;> first | (exfalso; linarith) | skip
    all_goals rcases a4 with a4 | a4 | a4 | a4 | a4 <;> first | (exfalso; linarith) | skip
    all_goals rcases h5 with h5 | h5 | h5 | h5 | h5 <;> first | (exfalso; linarith) | skip

end

end PG.Hy
