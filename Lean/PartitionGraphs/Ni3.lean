import PartitionGraphs.Ni2

namespace PG.Ni

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

theorem hn {H : E d → ℝ} (h : Ae H) {B : Finset (E d)} (b : ∀ x ∈ B, H x < 0) :
    ∀ x ∈ hu B, H x < 0 := by
  obtain ⟨f, r, e⟩ := h
  have t : hu B ⊆ {x | f x < r} :=
    convexHull_min (fun x hx => by
      have := b x (Finset.mem_coe.1 hx)
      rw [e x] at this
      show f x < r
      linarith) (convex_halfSpace_lt f.isLinear r)
  intro x hx
  have : f x < r := t hx
  rw [e x]
  linarith

theorem hp {H : E d → ℝ} (h : Ae H) {A B : Finset (E d)} (a : ∀ x ∈ A, 0 < H x)
    (b : ∀ x ∈ B, H x < 0) : Disjoint (hu A) (hu B) := (sp_i H h a b).dj

theorem t2 {H : E d → ℝ} (hH : Ae H) : ∀ (m : ℕ) {S : Finset (E d)} {k : ℕ}
    {P : Finset (Finset (E d))} {A B : Finset (E d)}, (A.filter fun x => H x < 0).card = m →
    Cf S k P → A ∈ P → B ∈ P → A ≠ B → (∀ x ∈ B, H x < 0) → (∀ x ∈ A, H x ≠ 0) →
    (∃ x ∈ A, 0 < H x) →
    (∀ C ∈ P, 1 < C.card → C ≠ A → C ≠ B →
      Disjoint (hu C) (hu (B ∪ A.filter fun x => H x < 0))) →
    ∃ Q B', Rb S k P Q ∧ (A.filter fun x => 0 < H x) ∈ Q ∧ B' ∈ Q ∧
      hu B' ⊆ hu (B ∪ A.filter fun x => H x < 0) ∧
      (∀ C ∈ P, C ≠ A → C ≠ B → Disjoint (hu C) (hu (B ∪ A.filter fun x => H x < 0)) → C ∈ Q) ∧
      ∀ C ∈ Q, 1 < C.card → C = (A.filter fun x => 0 < H x) ∨ C = B' ∨
        (C ∈ P ∧ C ≠ A ∧ C ≠ B) := by
  intro m
  induction m with
  | zero =>
    intro S k P A B o c a b ab hB hA pA r
    have e : (A.filter fun x => 0 < H x) = A := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      rcases lt_or_gt_of_ne (hA x hx) with l | l
      · have : x ∈ A.filter fun x => H x < 0 := Finset.mem_filter.2 ⟨hx, l⟩
        rw [Finset.card_eq_zero.1 o] at this
        exact absurd this (Finset.notMem_empty x)
      · exact l
    rw [e]
    refine ⟨P, B, rb_r c, a, b, hu_mono Finset.subset_union_left, fun C hC _ _ _ => hC,
      fun C hC _ => ?_⟩
    by_cases u : C = A
    · exact Or.inl u
    · by_cases v : C = B
      · exact Or.inr (Or.inl v)
      · exact Or.inr (Or.inr ⟨hC, u, v⟩)
  | succ m ih =>
    intro S k P A B o c a b ab hB hA pA r
    obtain ⟨F, hF, Fa, Fb⟩ := sp_o (cf_p c a b ab)
    have n : ∃ x ∈ A, H x < 0 := by
      have t : (A.filter fun x => H x < 0).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨x, hx⟩ := t
      exact ⟨x, Finset.mem_filter.1 hx⟩
    obtain ⟨x, xA, xH, sx⟩ := s1 hF hH Fa Fb hB hA n
    obtain ⟨z, zA, zH⟩ := pA
    have zx : z ≠ x := by
      intro w
      rw [w] at zH
      linarith
    have zE : z ∈ A.erase x := Finset.mem_erase.2 ⟨zx, zA⟩
    have xm : x ∈ A.filter fun x => H x < 0 := Finset.mem_filter.2 ⟨xA, xH⟩
    have K1 : hu (insert x B) ⊆ hu (B ∪ A.filter fun x => H x < 0) := by
      refine hu_mono (Finset.insert_subset (Finset.mem_union_right _ xm)
        Finset.subset_union_left)
    obtain ⟨Q1, B1, q1, q2, q3, q4, q5, q6⟩ := t1 _ le_rfl c a b ab xA ⟨z, zE⟩ sx.dj
      fun C hC u v w => (r C hC u v w).mono_right K1
    have c' := rcf q1
    have hB1 : ∀ y ∈ B1, H y < 0 := fun y hy => hn hH (B := insert x B) (fun y hy => by
      rcases Finset.mem_insert.1 hy with u | u
      · rw [u]
        exact xH
      · exact hB y u) y (q4 (hu_sub hy))
    have e1 : ((A.erase x).filter fun y => 0 < H y) = A.filter fun y => 0 < H y := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, u⟩, v⟩
        exact ⟨u, v⟩
      · rintro ⟨u, v⟩
        refine ⟨⟨fun w => ?_, u⟩, v⟩
        rw [w] at v
        linarith
    have e3 : ((A.erase x).filter fun y => H y < 0) = (A.filter fun y => H y < 0).erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact and_assoc
    have o' : ((A.erase x).filter fun y => H y < 0).card = m := by
      rw [e3, Finset.card_erase_of_mem xm]
      omega
    have K2 : hu (B1 ∪ (A.erase x).filter fun y => H y < 0) ⊆
        hu (B ∪ A.filter fun x => H x < 0) := by
      refine hm fun y hy => ?_
      rcases Finset.mem_union.1 hy with u | u
      · exact K1 (q4 (hu_sub u))
      · rw [e3] at u
        exact hu_sub (Finset.mem_union_right _ (Finset.mem_of_mem_erase u))
    have n1 : A.erase x ≠ B1 := by
      intro e
      rw [e] at zE
      linarith [hB1 z zE]
    obtain ⟨Q, B', p1, p2, p3, p4, p5, p6⟩ := ih o' c' q2 q3 n1 hB1
      (fun y hy => hA y (Finset.mem_of_mem_erase hy)) ⟨z, zE, zH⟩ fun C hC u v w => by
        rcases q6 C hC u with g | g | ⟨g1, g2, g3⟩
        · exact absurd g v
        · exact absurd g w
        · exact (r C g1 u g2 g3).mono_right K2
    rw [e1] at p2 p6
    refine ⟨Q, B', q1.t p1, p2, p3, p4.trans K2, fun C hC u v w => ?_, fun C hC u => ?_⟩
    · refine p5 C (q5 C hC u v (w.mono_right K1)) ?_ ?_ (w.mono_right K2)
      · intro e
        rw [← e] at zE
        exact u (cf_q c hC a zE zA)
      · intro e
        obtain ⟨y, hy⟩ := c'.a B1 q3
        rw [e] at w
        exact Set.disjoint_left.1 w (hu_sub hy) (K1 (q4 (hu_sub hy)))
    · rcases p6 C hC u with g | g | ⟨g1, g2, g3⟩
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · rcases q6 C g1 u with g | g | g
        · exact absurd g g2
        · exact absurd g g3
        · exact Or.inr (Or.inr g)

def Nt (P : Finset (Finset (E d))) : Prop :=
  ∃ A B C : Finset (E d), ∀ X ∈ P, 1 < X.card → X = A ∨ X = B ∨ X = C

end

end PG.Ni
