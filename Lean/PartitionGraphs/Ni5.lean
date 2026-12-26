import PartitionGraphs.Ni4

namespace PG.Ni

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

theorem cc {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf S k P) :
    ∑ X ∈ P, (X.card - 1) + k = S.card := by
  have pd : ((P : Finset (Finset (E d))) : Set (Finset (E d))).PairwiseDisjoint id := by
    intro A a B b n
    show Disjoint A B
    exact Finset.disjoint_left.2 fun x u v =>
      n (cf_q c (Finset.mem_coe.1 a) (Finset.mem_coe.1 b) u v)
  have u := Finset.card_biUnion pd
  rw [c.c] at u
  have v : ∑ X ∈ P, (id X).card = ∑ X ∈ P, ((X.card - 1) + 1) :=
    Finset.sum_congr rfl fun X hX => (Nat.sub_add_cancel (Finset.card_pos.2 (c.a X hX))).symm
  rw [u, v, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, c.d]

theorem ct {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf S k P)
    {T : Finset (Finset (E d))} (t : T ⊆ P) : ∑ X ∈ T, (X.card - 1) + k ≤ S.card := by
  have u := cc c
  have v : ∑ X ∈ T, (X.card - 1) ≤ ∑ X ∈ P, (X.card - 1) := Finset.sum_le_sum_of_subset t
  omega

theorem fr {S : Finset (E d)} (g : Gq S) {A B : Finset (E d)} (a : A ⊆ S) (b : B ⊆ S)
    (n : Disjoint A B) (h : A.card + B.card ≤ d + 1) : Disjoint (hu A) (hu B) := by
  have t := g (A ∪ B) (Finset.union_subset a b) ((Finset.card_union_le A B).trans h)
  have u := AffineIndependent.convexHull_inter' (R := ℝ) (t₁ := A) (t₂ := B) t
  rw [← Finset.coe_inter, Finset.disjoint_iff_inter_eq_empty.1 n, Finset.coe_empty,
    convexHull_empty] at u
  exact Set.disjoint_iff_inter_eq_empty.2 u.symm

theorem b1 {S : Finset (E d)} (g : Gq S) {k : ℕ} (l : S.card + 1 ≤ k + d) {p : E d} :
    ∀ (m : ℕ) {P : Finset (Finset (E d))} {A B : Finset (E d)}, A.card = m + 1 → Cf S k P →
      A ∈ P → B ∈ P → A ≠ B → p ∈ A → ∃ Q, Rb S k P Q ∧ {p} ∈ Q := by
  intro m
  induction m with
  | zero =>
    intro P A B o c a b ab pA
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 o
    rw [Finset.mem_singleton.1 pA]
    exact ⟨P, rb_r c, a⟩
  | succ m ih =>
    intro P A B o c a b ab pA
    obtain ⟨x, hx⟩ : (A.erase p).Nonempty := by
      apply Finset.card_pos.1
      rw [Finset.card_erase_of_mem pA]
      omega
    have hx' := Finset.mem_erase.1 hx
    have pE : p ∈ A.erase x := Finset.mem_erase.2 ⟨hx'.1.symm, pA⟩
    have xB : x ∉ B := fun t => ab (cf_q c a b hx'.2 t)
    have iS : insert x B ⊆ S := Finset.insert_subset (cf_s c a hx'.2) (cf_s c b)
    have ci := Finset.card_insert_of_notMem xB
    have ce := Finset.card_erase_of_mem hx'.2
    have t2 := ct c (T := {A, B}) (Finset.insert_subset a (Finset.singleton_subset_iff.2 b))
    rw [Finset.sum_pair ab] at t2
    have Bp := Finset.card_pos.2 (c.a B b)
    have dj : Disjoint (A.erase x) (insert x B) := by
      refine Finset.disjoint_left.2 fun y h1 h2 => ?_
      have h1 := Finset.mem_erase.1 h1
      rcases Finset.mem_insert.1 h2 with e | e
      · exact h1.1 e
      · exact ab (cf_q c a b h1.2 e)
    have n1 : A.erase x ≠ insert x B := fun e =>
      Finset.notMem_erase x A (by rw [e]; exact Finset.mem_insert_self _ _)
    obtain ⟨Q, q1, q2⟩ := st c a b ab hx'.2 ⟨p, pE⟩
      (fr g ((Finset.erase_subset _ _).trans (cf_s c a)) iS dj (by omega)) fun C hC u v => by
        have t3 := ct c (T := {C, A, B}) (Finset.insert_subset hC
          (Finset.insert_subset a (Finset.singleton_subset_iff.2 b)))
        rw [Finset.sum_insert (by simp [u, v]), Finset.sum_pair ab] at t3
        have Cp := Finset.card_pos.2 (c.a C hC)
        refine fr g (cf_s c hC) iS (Finset.disjoint_left.2 fun y h1 h2 => ?_) (by omega)
        rcases Finset.mem_insert.1 h2 with e | e
        · rw [e] at h1
          exact u (cf_q c hC a h1 hx'.2)
        · exact v (cf_q c hC b h1 e)
    obtain ⟨Q', r1, r2⟩ := ih (by omega) (rcf q1) ((q2 _).2 (Or.inl rfl))
      ((q2 _).2 (Or.inr (Or.inl rfl))) n1 pE
    exact ⟨Q', q1.t r1, r2⟩

theorem gq_m {S T : Finset (E d)} (g : Gq S) (t : T ⊆ S) : Gq T :=
  fun U u h => g U (u.trans t) h

theorem b2 {k : ℕ} (h : 1 ≤ k) {S : Finset (E d)} (g : Gq S) (l : S.card + 1 ≤ k + d)
    {P Q : Finset (Finset (E d))} (a : Cf S k P) (b : Cf S k Q) : Rb S k P Q := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine a4 (fun k S _ => Gq S ∧ S.card + 1 ≤ k + d) ?_ ?_ m S P Q a b ⟨g, l⟩ ⟨g, l⟩
  · rintro k S P p k1 ⟨g, l⟩ c e
    obtain ⟨A, a, pA⟩ := cf_x c e.1
    obtain ⟨B, hB⟩ : ∃ B, B ∈ P.erase A := by
      have t := Finset.card_erase_of_mem a
      have u := c.d
      exact Finset.card_pos.1 (by omega)
    have hB := Finset.mem_erase.1 hB
    have := Finset.card_pos.2 ⟨p, pA⟩
    obtain ⟨Q, q1, q2⟩ := b1 g l (A.card - 1) (by omega) c a hB.2 hB.1.symm pA
    exact ⟨Q, q1, ⟨g, l⟩, q2⟩
  · rintro k S P p ⟨g, l⟩ c e
    have pS := cf_s c e (Finset.mem_singleton_self p)
    refine ⟨gq_m g (Finset.erase_subset _ _), ?_⟩
    have := Finset.card_erase_of_mem pS
    have := Finset.card_pos.2 ⟨p, pS⟩
    omega

theorem cno {k : ℕ} (a : 1 ≤ k) {S : Finset (E d)} (s : k < S.card)
    (h : ∀ P Q, Cf S k P → Cf S k Q → Rb S k P Q) : (G S k).Connected := by
  have n : Nonempty (Vx S k) := ex S k a s.le
  refine ⟨fun P Q => ?_⟩
  obtain ⟨_, _, r⟩ := h P.1 Q.1 P.2 Q.2
  exact r

end

end PG.Ni
