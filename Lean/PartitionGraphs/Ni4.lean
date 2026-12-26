import PartitionGraphs.Ni3

namespace PG.Ni

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

theorem a1 {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} {A B : Finset (E d)} {p : E d}
    (c : Cf S k P) (a : A ∈ P) (b : B ∈ P) (ab : A ≠ B) (pA : p ∈ A) (e : Ep S p)
    (r : ∀ C ∈ P, 1 < C.card → C ≠ A → C ≠ B → Disjoint (hu C) (hu (B ∪ A))) :
    ∃ Q B', Rb S k P Q ∧ {p} ∈ Q ∧
      ∀ C ∈ Q, 1 < C.card → C = B' ∨ (C ∈ P ∧ C ≠ A ∧ C ≠ B) := by
  obtain ⟨_, H, h1, h2, h3⟩ := e
  have hA : ∀ x ∈ A, x ≠ p → H x < 0 := fun x hx n => h3 x (cf_s c a hx) n
  have e : (A.filter fun x => 0 < H x) = {p} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨u, v⟩
      by_contra n
      exact lt_asymm v (hA y u n)
    · intro u
      rw [u]
      exact ⟨pA, h2⟩
  obtain ⟨Q, B', q1, q2, _, _, _, q6⟩ := t2 h1 _ rfl c a b ab
    (fun x hx => h3 x (cf_s c b hx) fun n => ab (cf_q c a b pA (by rw [← n]; exact hx)))
    (fun x hx => by
      by_cases n : x = p
      · rw [n]
        exact h2.ne'
      · exact (hA x hx n).ne) ⟨p, pA, h2⟩
    fun C hC u v w => (r C hC u v w).mono_right
      (hu_mono (Finset.union_subset_union_right (Finset.filter_subset _ _)))
  rw [e] at q2 q6
  refine ⟨Q, B', q1, q2, fun C hC u => ?_⟩
  rcases q6 C hC u with g | g
  · rw [g, Finset.card_singleton] at u
    omega
  · exact g

theorem a2 {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} {A B C : Finset (E d)} {p : E d}
    {H : E d → ℝ} (c : Cf S k P) (a : A ∈ P) (b : B ∈ P) (hC : C ∈ P) (ab : A ≠ B) (ac : A ≠ C)
    (pA : p ∈ A) (e : Ep S p) (hH : Ae H) (hS : ∀ x ∈ S, H x ≠ 0) (h1 : ∀ x ∈ B, 0 < H x)
    (h2 : ∀ x ∈ C, H x < 0) (h3 : H p < 0)
    (r : ∀ X ∈ P, 1 < X.card → X = A ∨ X = B ∨ X = C) : ∃ Q, Rb S k P Q ∧ Nt Q ∧ {p} ∈ Q := by
  have bc : C ≠ B := by
    intro t
    obtain ⟨x, hx⟩ := c.a B b
    have u := h2 x (by rw [t]; exact hx)
    linarith [h1 x hx]
  have cK : Disjoint (hu C) (hu (B ∪ A.filter fun x => -H x < 0)) := by
    refine hp (ae_n hH) (fun x hx => ?_) fun x hx => ?_
    · linarith [h2 x hx]
    · rcases Finset.mem_union.1 hx with u | u
      · linarith [h1 x u]
      · exact (Finset.mem_filter.1 u).2
  obtain ⟨Q, B1, q1, q2, q3, q4, q5, q6⟩ := t2 (ae_n hH) _ rfl c a b ab
    (fun x hx => by linarith [h1 x hx]) (fun x hx => neg_ne_zero.2 (hS x (cf_s c a hx)))
    ⟨p, pA, by linarith⟩ (by
      intro X hX u v w
      rcases r X hX u with g | g | g
      · exact absurd g v
      · exact absurd g w
      · rw [g]
        exact cK)
  have c' := rcf q1
  have C1 := q5 C hC ac.symm bc cK
  have p1 : p ∈ A.filter fun x => 0 < -H x := Finset.mem_filter.2 ⟨pA, by linarith⟩
  have n1 : (A.filter fun x => 0 < -H x) ≠ C := by
    intro t
    rw [t] at p1
    exact ac (cf_q c a hC pA p1)
  have hB1 : ∀ y ∈ B1, -H y < 0 := fun y hy =>
    hn (ae_n hH) (B := B ∪ A.filter fun x => -H x < 0) (fun x hx => by
      rcases Finset.mem_union.1 hx with u | u
      · linarith [h1 x u]
      · exact (Finset.mem_filter.1 u).2) y (q4 (hu_sub hy))
  obtain ⟨Q', B', r1, r2, r3⟩ := a1 c' q2 C1 n1 p1 e (by
    intro X hX u v w
    rcases q6 X hX u with g | g | ⟨g1, g2, g3⟩
    · exact absurd g v
    · rw [g]
      refine (hp (ae_n hH) (fun x hx => ?_) hB1).symm
      rcases Finset.mem_union.1 hx with u | u
      · linarith [h2 x u]
      · exact (Finset.mem_filter.1 u).2
    · rcases r X g1 u with g | g | g
      · exact absurd g g2
      · exact absurd g g3
      · exact absurd g w)
  refine ⟨Q', q1.t r1, ⟨B', B1, B1, fun X hX u => ?_⟩, r2⟩
  rcases r3 X hX u with g | ⟨g1, g2, g3⟩
  · exact Or.inl g
  · rcases q6 X g1 u with g | g | ⟨g4, g5, g6⟩
    · exact absurd g g2
    · exact Or.inr (Or.inl g)
    · rcases r X g4 u with g | g | g
      · exact absurd g g5
      · exact absurd g g6
      · exact absurd g g3

theorem a3 {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} {p : E d} (k2 : 2 ≤ k)
    (c : Cf S k P) (n : Nt P) (e : Ep S p) : ∃ Q, Rb S k P Q ∧ Nt Q ∧ {p} ∈ Q := by
  obtain ⟨A, a, pA⟩ := cf_x c e.1
  by_cases g : 1 < A.card
  swap
  · obtain ⟨z, rfl⟩ := c1 (c.a A a) g
    rw [Finset.mem_singleton.1 pA]
    exact ⟨P, rb_r c, n, a⟩
  have m1 : ∀ B ∈ P, A ≠ B → (∀ X ∈ P, 1 < X.card → X = A ∨ X = B) →
      ∃ Q, Rb S k P Q ∧ Nt Q ∧ {p} ∈ Q := by
    intro B b ab r
    obtain ⟨Q, B', q1, q2, q3⟩ := a1 c a b ab pA e fun X hX u v w => by
      rcases r X hX u with t | t
      · exact absurd t v
      · exact absurd t w
    refine ⟨Q, q1, ⟨B', B', B', fun X hX u => ?_⟩, q2⟩
    rcases q3 X hX u with t | ⟨t, v, w⟩
    · exact Or.inl t
    · rcases r X t u with t | t
      · exact absurd t v
      · exact absurd t w
  have m2 : ∀ B : Finset (E d), (∀ X ∈ P, 1 < X.card → X = A ∨ X = B) →
      ∃ Q, Rb S k P Q ∧ Nt Q ∧ {p} ∈ Q := by
    intro B r
    by_cases h : B ∈ P ∧ A ≠ B
    · exact m1 B h.1 h.2 r
    · obtain ⟨D, dD⟩ : ∃ D, D ∈ P.erase A := by
        have t := Finset.card_erase_of_mem a
        have u := c.d
        exact Finset.card_pos.1 (by omega)
      have dD := Finset.mem_erase.1 dD
      refine m1 D dD.2 dD.1.symm fun X hX u => ?_
      rcases r X hX u with t | t
      · exact Or.inl t
      · rw [t] at hX
        by_cases w : A = B
        · exact Or.inl (t.trans w.symm)
        · exact absurd ⟨hX, w⟩ h
  have m3 : ∀ B C : Finset (E d), (∀ X ∈ P, 1 < X.card → X = A ∨ X = B ∨ X = C) →
      ∃ Q, Rb S k P Q ∧ Nt Q ∧ {p} ∈ Q := by
    intro B C r
    by_cases hB : B ∈ P ∧ A ≠ B
    swap
    · refine m2 C fun X hX u => ?_
      rcases r X hX u with t | t | t
      · exact Or.inl t
      · rw [t] at hX
        by_cases w : A = B
        · exact Or.inl (t.trans w.symm)
        · exact absurd ⟨hX, w⟩ hB
      · exact Or.inr t
    by_cases hC : C ∈ P ∧ A ≠ C ∧ B ≠ C
    swap
    · refine m2 B fun X hX u => ?_
      rcases r X hX u with t | t | t
      · exact Or.inl t
      · exact Or.inr t
      · rw [t] at hX
        by_cases w : A = C
        · exact Or.inl (t.trans w.symm)
        · by_cases w' : B = C
          · exact Or.inr (t.trans w'.symm)
          · exact absurd ⟨hX, w, w'⟩ hC
    obtain ⟨F, f1, f2, f3⟩ := sp_o (cf_p c hB.1 hC.1 hC.2.2)
    obtain ⟨H, h1, h2, h3, _⟩ := ij S f1
    have b1 : ∀ x ∈ B, 0 < H x := fun x hx => (h2 x (cf_s c hB.1 hx)).1 (f2 x hx)
    have b2 : ∀ x ∈ C, H x < 0 := fun x hx => (h2 x (cf_s c hC.1 hx)).2 (f3 x hx)
    rcases lt_or_gt_of_ne (h3 p e.1) with l | l
    · exact a2 c a hB.1 hC.1 hB.2 hC.2.1 pA e h1 h3 b1 b2 l r
    · exact a2 c a hC.1 hB.1 hC.2.1 hB.2 pA e (ae_n h1) (fun x hx => neg_ne_zero.2 (h3 x hx))
        (fun x hx => by linarith [b2 x hx]) (fun x hx => by linarith [b1 x hx]) (by linarith)
        fun X hX u => by
          rcases r X hX u with t | t | t
          · exact Or.inl t
          · exact Or.inr (Or.inr t)
          · exact Or.inr (Or.inl t)
  obtain ⟨X, Y, Z, r⟩ := n
  rcases r A a g with t | t | t
  · exact m3 Y Z fun W hW u => by rw [t]; exact r W hW u
  · refine m3 X Z fun W hW u => ?_
    rw [t]
    rcases r W hW u with t | t | t
    · exact Or.inr (Or.inl t)
    · exact Or.inl t
    · exact Or.inr (Or.inr t)
  · refine m3 X Y fun W hW u => ?_
    rw [t]
    rcases r W hW u with t | t | t
    · exact Or.inr (Or.inl t)
    · exact Or.inr (Or.inr t)
    · exact Or.inl t

theorem a4 (J : ℕ → Finset (E d) → Finset (Finset (E d)) → Prop)
    (j1 : ∀ k S P p, 1 ≤ k → J (k + 1) S P → Cf S (k + 1) P → Ep S p → ∃ Q, Rb S (k + 1) P Q ∧
      J (k + 1) S Q ∧ {p} ∈ Q)
    (j2 : ∀ k S P p, J (k + 1) S P → Cf S (k + 1) P → {p} ∈ P → J k (S.erase p) (P.erase {p})) :
    ∀ k, ∀ (S : Finset (E d)) (P Q : Finset (Finset (E d))), Cf S (k + 1) P → Cf S (k + 1) Q →
      J (k + 1) S P → J (k + 1) S Q → Rb S (k + 1) P Q := by
  intro k
  induction k with
  | zero => exact fun S P Q a b _ _ => cn1 S P Q a b
  | succ k ih =>
    intro S P Q a b u v
    have n : S.Nonempty := by
      have t := cf_c a
      exact Finset.card_pos.1 (by omega)
    obtain ⟨p, e⟩ := ex_p n
    obtain ⟨P', p1, p2, p3⟩ := j1 _ S P p (by omega) u a e
    obtain ⟨Q', q1, q2, q3⟩ := j1 _ S Q p (by omega) v b e
    have t := jp e (ih _ _ _ (rm (rcf p1) p3) (rm (rcf q1) q3) (j2 _ _ _ _ p2 (rcf p1) p3)
      (j2 _ _ _ _ q2 (rcf q1) q3))
    rw [er_u p3, er_u q3] at t
    exact (p1.t t).t q1.s

theorem a5 {k : ℕ} (h : 1 ≤ k) {S : Finset (E d)} {P Q : Finset (Finset (E d))} (a : Cf S k P)
    (b : Cf S k Q) (u : Nt P) (v : Nt Q) : Rb S k P Q := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine a4 (fun _ _ P => Nt P) (fun k S P p h n c e => a3 (by omega) c n e) ?_ m S P Q a b u v
  rintro k S P p ⟨A, B, C, r⟩ _ _
  exact ⟨A, B, C, fun X hX u => r X (Finset.mem_of_mem_erase hX) u⟩

end

end PG.Ni
