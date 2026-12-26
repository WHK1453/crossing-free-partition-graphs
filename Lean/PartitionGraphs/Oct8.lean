import PartitionGraphs.Sv8
import PartitionGraphs.Oct7

namespace PG.Oct

noncomputable section

open Sv (rz wz up un up_m un_m ca u_r u_w up_p mt)
abbrev y (i : ℕ) : E 3 := pt 3 q i

def l5 (a b c d e : ℕ) : List (ℕ × ℤ) :=
  [(a, co a b c d e 0), (b, co a b c d e 1), (c, co a b c d e 2), (d, co a b c d e 3),
    (e, co a b c d e 4)]

theorem l5_w (a b c d e : ℕ) : wz (l5 a b c d e) = 0 := by
  have := co_s a b c d e
  simp only [l5, wz]
  linarith

theorem l5_r (a b c d e : ℕ) : rz y (l5 a b c d e) = 0 := by
  funext t
  have h := congrArg (fun z : ℤ => (z : ℝ)) (co_t a b c d e t.1 t.2)
  push_cast at h
  simp only [l5, rz]
  show (co a b c d e 0 : ℝ) * (q a t.1 : ℝ) + ((co a b c d e 1 : ℝ) * (q b t.1 : ℝ) +
    ((co a b c d e 2 : ℝ) * (q c t.1 : ℝ) + ((co a b c d e 3 : ℝ) * (q d t.1 : ℝ) +
    ((co a b c d e 4 : ℝ) * (q e t.1 : ℝ) + 0)))) = 0
  linarith

theorem m5 {C E : Set (E 3)} (hC : Convex ℝ C) (hE : Convex ℝ E) {a b c d e : ℕ}
    (h0 : co a b c d e 0 ≠ 0)
    (h1 : ∀ o ∈ l5 a b c d e, 0 < co a b c d e 0 * o.2 → y o.1 ∈ C)
    (h2 : ∀ o ∈ l5 a b c d e, co a b c d e 0 * o.2 < 0 → y o.1 ∈ E)
    (h3 : ∃ o ∈ l5 a b c d e, co a b c d e 0 * o.2 < 0) : ¬Disjoint C E := by
  rcases lt_or_gt_of_ne h0 with s | s
  · intro k
    obtain ⟨o, o1, o2⟩ := h3
    refine mt hE hC y (l5 a b c d e) (fun o ho p => h2 o ho (mul_neg_of_neg_of_pos s p))
      (fun o ho p => h1 o ho (mul_pos_of_neg_of_neg s p)) (l5_r a b c d e) (l5_w a b c d e)
      ⟨o, o1, by
        by_contra k'
        exact absurd o2 (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos s.le (not_lt.1 k')))⟩ k.symm
  · exact mt hC hE y (l5 a b c d e) (fun o ho p => h1 o ho (mul_pos s p))
      (fun o ho p => h2 o ho (mul_neg_of_pos_of_neg s p)) (l5_r a b c d e) (l5_w a b c d e)
      ⟨(a, co a b c d e 0), by simp [l5], s⟩

abbrev bk (f : ℕ → ℕ) (a : ℕ) : Finset (E 3) := pa 3 8 q f a

theorem bk_y {f : ℕ → ℕ} {i a : ℕ} (h : i < 8) (e : f i = a) : y i ∈ hu (bk f a) :=
  hu_sub (pa_mem.2 ⟨i, h, e, rfl⟩)

theorem ia {f : ℕ → ℕ} {e : It} (he : e ∈ F) (v : vi f e) :
    ¬Disjoint (hu (bk f (f e.a))) (hu (bk f (f e.z))) := by
  obtain ⟨v1, v2, v3, _⟩ := v
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bn_s (List.all_eq_true.1 F_b e he)
  have k := List.all_eq_true.1 ict e he
  simp only [ic, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k
  rcases k with ⟨k0, k1, k2, k3, k4⟩ | ⟨k0, k1, k2, k3, k4⟩
  · refine m5 (hu_cv _) (hu_cv _) (a := e.a) (b := e.b) (c := e.c) (d := e.x) (e := e.y)
      (fun z => by rw [z] at k1; simp at k1) ?_ ?_ ⟨(e.x, co e.a e.b e.c e.x e.y 3), by simp [l5], k3⟩
    · intro o ho p
      simp only [l5, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with r | r | r | r | r <;> rw [r] at p ⊢
      · exact bk_y b1 rfl
      · exact bk_y b2 v1.symm
      · exact bk_y b3 v2.symm
      · exact absurd p (not_lt.2 k3.le)
      · exact absurd p (not_lt.2 k4.le)
    · intro o ho p
      simp only [l5, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with r | r | r | r | r <;> rw [r] at p ⊢
      · exact absurd p (not_lt.2 (mul_self_nonneg _))
      · exact absurd p (not_lt.2 k1.le)
      · exact absurd p (not_lt.2 k2.le)
      · exact bk_y b4 (by rw [k0])
      · exact bk_y b5 (by rw [k0, v3])
  · refine m5 (hu_cv _) (hu_cv _) (a := e.a) (b := e.b) (c := e.c) (d := e.y) (e := e.z)
      (fun z => by rw [z] at k1; simp at k1) ?_ ?_ ⟨(e.z, co e.a e.b e.c e.y e.z 4), by simp [l5], k4⟩
    · intro o ho p
      simp only [l5, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with r | r | r | r | r <;> rw [r] at p ⊢
      · exact bk_y b1 rfl
      · exact bk_y b2 v1.symm
      · exact bk_y b3 v2.symm
      · exact bk_y b5 (by rw [← v3, k0])
      · exact absurd p (not_lt.2 k4.le)
    · intro o ho p
      simp only [l5, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with r | r | r | r | r <;> rw [r] at p ⊢
      · exact absurd p (not_lt.2 (mul_self_nonneg _))
      · exact absurd p (not_lt.2 k1.le)
      · exact absurd p (not_lt.2 k2.le)
      · exact absurd p (not_lt.2 k3.le)
      · exact bk_y b6 rfl

end

end PG.Oct
