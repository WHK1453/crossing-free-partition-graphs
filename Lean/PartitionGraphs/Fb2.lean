import PartitionGraphs.Fb1

namespace PG.Fb

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

theorem i2l (S : Finset (E d)) (P : Finset (Finset (E d))) (p : E d) (c : Cf S (1 + 1) P)
    (e : Ep S p) : ∃ Q, Rl S (1 + 1) (S.card - 2) P Q ∧ {p} ∈ Q := by
  obtain ⟨hp, H, h1, h2, h3⟩ := e
  obtain ⟨A, a, pA⟩ := cf_x c hp
  obtain ⟨B, b⟩ : ∃ B, B ∈ P.erase A := by
    have t := Finset.card_erase_of_mem a
    have u := c.d
    exact Finset.card_pos.1 (by omega)
  have b' := Finset.mem_erase.1 b
  obtain ⟨R, r, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ds c a b'.2 b'.1.symm
  have z : R = ∅ := Finset.card_eq_zero.1 (by omega)
  have ab := cf_p c a b'.2 b'.1.symm
  have t := pil h1 h2 pA (fun x hx n => h3 x (cf_s c a hx) n) (c.a B b'.2)
    (fun x hx => h3 x (cf_s c b'.2 hx) fun n => sp_d ab pA (by rw [← n]; exact hx)) ab r4 r7
    (fun C hC => by
      rw [z] at hC
      exact absurd hC (Finset.notMem_empty C)) r8 r3
  rw [← r] at t
  obtain ⟨Q, u, v⟩ := t
  have w := ca c a
  exact ⟨Q, u.w (by omega), v⟩

theorem c3l {S A B C : Finset (E d)} {p : E d} {H : E d → ℝ} (hH : Ae H)
    (hS : ∀ x ∈ S, H x ≠ 0) (hB : ∀ x ∈ B, 0 < H x) (hC : ∀ x ∈ C, H x < 0) (pA : p ∈ A)
    (hp : H p < 0) (e : Ep S p) (bn : B.Nonempty) (cn : C.Nonempty) (ab : Sp A B)
    (ac : Sp A C) (s : S = A ∪ (B ∪ C)) :
    ∃ Q, Rl S 3 (A.card - 1) (insert A (insert B {C})) Q ∧ {p} ∈ Q := by
  have aS : ∀ x ∈ A, x ∈ S := fun x hx => by
    rw [s]
    exact Finset.mem_union_left _ hx
  have cS : ∀ x ∈ C, x ∈ S := fun x hx => by
    rw [s]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have bi : ({C} : Finset (Finset (E d))).biUnion id = C := Finset.singleton_biUnion
  have bC : Sp C B := (sp_i H hH hB hC).symm
  have t := swl (S := S) (R := {C}) (k := 3) (ae_n hH)
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      exact cn)
    (fun D hD D' hD' n => absurd ((Finset.mem_singleton.1 hD).trans
      (Finset.mem_singleton.1 hD').symm) n) (by simp) _ A B rfl bn
    (fun x hx => by
      have := hB x hx
      show -H x < 0
      linarith)
    (fun x hx => neg_ne_zero.2 (hS x (aS x hx)))
    ⟨p, pA, by
      show 0 < -H p
      linarith⟩ ab
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      exact ac.symm)
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      refine sp_i (fun x => -H x) (ae_n hH) (fun x hx => ?_) fun x hx => ?_
      · have := hC x hx
        show 0 < -H x
        linarith
      · show -H x < 0
        rcases Finset.mem_union.1 hx with h | h
        · have := hB x h
          linarith
        · exact (Finset.mem_filter.1 h).2)
    (by rw [bi]; exact s)
  obtain ⟨A1, eA⟩ : ∃ A1, A1 = A.filter fun x => 0 < -H x := ⟨_, rfl⟩
  obtain ⟨B1, eB⟩ : ∃ B1, B1 = B ∪ A.filter fun x => -H x < 0 := ⟨_, rfl⟩
  have m := ct A (H := fun x => -H x) fun x hx => neg_ne_zero.2 (hS x (aS x hx))
  rw [← eA] at m
  rw [← eA, ← eB] at t
  have mA : ∀ x, x ∈ A1 ↔ x ∈ A ∧ 0 < -H x := fun x => by rw [eA, Finset.mem_filter]
  have mB : ∀ x, x ∈ B1 ↔ x ∈ B ∨ x ∈ A ∧ -H x < 0 := fun x => by
    rw [eB, Finset.mem_union, Finset.mem_filter]
  have B1p : ∀ x ∈ B1, 0 < H x := by
    intro x hx
    rcases (mB x).1 hx with h | h
    · exact hB x h
    · linarith [h.2]
  have pA1 : p ∈ A1 := (mA p).2 ⟨pA, by linarith⟩
  have s1 : S = A1 ∪ (C ∪ ({B1} : Finset (Finset (E d))).biUnion id) := by
    have bj : ({B1} : Finset (Finset (E d))).biUnion id = B1 := Finset.singleton_biUnion
    rw [bj]
    ext x
    rw [Finset.mem_union, Finset.mem_union, mA, mB]
    constructor
    · intro hx
      have hx' := hx
      rw [s, Finset.mem_union, Finset.mem_union] at hx'
      rcases hx' with h | h | h
      · rcases lt_or_gt_of_ne (hS x hx) with g | g
        · exact Or.inl ⟨h, by linarith⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · rw [s, Finset.mem_union, Finset.mem_union]
      rintro (h | h | h | h)
      · exact Or.inl h.1
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h.1
  obtain ⟨_, J, j1, j2, j3⟩ := e
  have ac1 : Sp A1 C := sp_m ac (fun x hx => ((mA x).1 hx).1) (Finset.Subset.refl _)
  have t2 := pil (S := S) (R := {B1}) (k := 3) j1 j2 pA1
    (fun x hx n => j3 x (aS x ((mA x).1 hx).1) n) cn
    (fun x hx => j3 x (cS x hx) fun n => sp_d ac pA (by rw [← n]; exact hx)) ac1
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      obtain ⟨x, hx⟩ := bn
      exact ⟨x, (mB x).2 (Or.inl hx)⟩)
    (fun D hD D' hD' n => absurd ((Finset.mem_singleton.1 hD).trans
      (Finset.mem_singleton.1 hD').symm) n)
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      refine sp_i H hH B1p fun x hx => ?_
      rcases Finset.mem_union.1 hx with h | h
      · exact hC x h
      · linarith [((mA x).1 h).2]) s1 (by simp)
  have sm : (insert C {B1} : Finset (Finset (E d))) = insert B1 {C} := Finset.pair_comm C B1
  rw [sm] at t2
  obtain ⟨Q, u, v⟩ := t2
  have m1 : 0 < A1.card := Finset.card_pos.2 ⟨p, pA1⟩
  exact ⟨Q, (t.t u).w (by omega), v⟩

theorem i3l (S : Finset (E d)) (P : Finset (Finset (E d))) (p : E d) (c : Cf S (2 + 1) P)
    (e : Ep S p) : ∃ Q, Rl S (2 + 1) (S.card - 3) P Q ∧ {p} ∈ Q := by
  obtain ⟨A, a, pA⟩ := cf_x c e.1
  have w := ca c a
  obtain ⟨B, b⟩ : ∃ B, B ∈ P.erase A := by
    have t := Finset.card_erase_of_mem a
    have u := c.d
    exact Finset.card_pos.1 (by omega)
  have b' := Finset.mem_erase.1 b
  obtain ⟨R, r, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ds c a b'.2 b'.1.symm
  obtain ⟨C, z⟩ := Finset.card_eq_one.1 (show R.card = 1 by omega)
  have cR : C ∈ R := by
    rw [z]
    exact Finset.mem_singleton_self C
  have bi : ({C} : Finset (Finset (E d))).biUnion id = C := Finset.singleton_biUnion
  rw [z, bi] at r8
  rw [z] at r
  have ab := cf_p c a b'.2 b'.1.symm
  have ac := (r5 C cR).symm
  obtain ⟨F, f1, f2, f3⟩ := sp_o (r6 C cR).symm
  obtain ⟨H, h1, h2, h3, _⟩ := ij S f1
  have bS : ∀ x ∈ B, x ∈ S := fun x hx => cf_s c b'.2 hx
  have cS : ∀ x ∈ C, x ∈ S := fun x hx => by
    rw [r8]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have hB : ∀ x ∈ B, 0 < H x := fun x hx => (h2 x (bS x hx)).1 (f2 x hx)
  have hC : ∀ x ∈ C, H x < 0 := fun x hx => (h2 x (cS x hx)).2 (f3 x hx)
  rw [r]
  rcases lt_or_gt_of_ne (h3 p e.1) with l | l
  · obtain ⟨Q, u, v⟩ := c3l h1 h3 hB hC pA l e (c.a B b'.2) (r4 C cR) ab ac r8
    exact ⟨Q, u.w (by omega), v⟩
  · have t := c3l (S := S) (B := C) (C := B) (ae_n h1) (fun x hx => neg_ne_zero.2 (h3 x hx))
      (fun x hx => by
        show 0 < -H x
        linarith [hC x hx])
      (fun x hx => by
        show -H x < 0
        linarith [hB x hx]) pA
      (by
        show -H p < 0
        linarith) e (r4 C cR) (c.a B b'.2) ac ab (by
        rw [Finset.union_comm C B]
        exact r8)
    have sm : (insert C {B} : Finset (Finset (E d))) = insert B {C} := Finset.pair_comm C B
    rw [sm] at t
    obtain ⟨Q, u, v⟩ := t
    exact ⟨Q, u.w (by omega), v⟩

end

end PG.Fb
