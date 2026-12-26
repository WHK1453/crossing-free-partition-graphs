import PartitionGraphs.Fb4

namespace PG.Fb

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

theorem tk (f : V →ₗ[ℝ] ℝ) (S : Finset V) (i : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∀ j, j ≤ S.card → ∃ U ⊆ S, U.card = j ∧ ∀ x ∈ U, ∀ y ∈ S \ U, f y < f x := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨∅, Finset.empty_subset S, rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | succ j ih =>
    intro h
    obtain ⟨U, a, b, c⟩ := ih (by omega)
    have n : (S \ U).Nonempty := by
      apply Finset.card_pos.1
      rw [Finset.card_sdiff_of_subset a]
      omega
    obtain ⟨z, hz, m⟩ := Finset.exists_max_image (S \ U) f n
    have hz' := Finset.mem_sdiff.1 hz
    refine ⟨insert z U, Finset.insert_subset hz'.1 a, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hz'.2, b]
    · intro x hx y hy
      have hy' := Finset.mem_sdiff.1 hy
      have y1 : y ∈ S \ U := Finset.mem_sdiff.2
        ⟨hy'.1, fun t => hy'.2 (Finset.mem_insert_of_mem t)⟩
      rcases Finset.mem_insert.1 hx with e | e
      · rw [e]
        refine lt_of_le_of_ne (m y y1) fun q => hy'.2 ?_
        rw [i y hy'.1 z hz'.1 q]
        exact Finset.mem_insert_self _ _
      · exact c x e y y1

theorem bl (f : V →ₗ[ℝ] ℝ) (m : ℕ) (m1 : 1 ≤ m) : ∀ (k : ℕ) (S : Finset V),
    (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) → k + 1 ≤ S.card → S.card ≤ (k + 1) * m →
    ∃ P, Cf S (k + 1) P ∧ ∀ A ∈ P, A.card ≤ m := by
  intro k
  induction k with
  | zero =>
    intro S _ a b
    refine ⟨{S}, one S (Finset.card_pos.1 (by omega)), fun A h => ?_⟩
    rw [Finset.mem_singleton.1 h]
    omega
  | succ k ih =>
    intro S i a b
    have b' : S.card ≤ (k + 1) * m + m := by
      rw [← Nat.succ_mul]
      exact b
    have l : k + 1 ≤ (k + 1) * m := Nat.le_mul_of_pos_right _ m1
    obtain ⟨U, u1, u2, u3⟩ := tk f S i (min m (S.card - (k + 1))) (by omega)
    have c := Finset.card_sdiff_of_subset u1
    have n : (S \ U).Nonempty := Finset.card_pos.1 (by omega)
    have n' : U.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨P, p, h⟩ := ih (S \ U)
      (fun x hx y hy => i x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1)
      (by omega) (by omega)
    obtain ⟨x, hx, mx⟩ := Finset.exists_max_image (S \ U) f n
    obtain ⟨y, hy, my⟩ := Finset.exists_min_image U f n'
    have t := u3 y hy x hx
    have z := cf_j (H := fun v => f v - (f x + f y) / 2) ⟨f, (f x + f y) / 2, fun v => rfl⟩
      (fun v hv => by
        have := mx v hv
        show f v - (f x + f y) / 2 < 0
        linarith) (fun v hv => by
        have := my v hv
        show 0 < f v - (f x + f y) / 2
        linarith) p (one U n')
    rw [Finset.sdiff_union_of_subset u1] at z
    refine ⟨_, z, fun A hA => ?_⟩
    rcases Finset.mem_union.1 hA with g | g
    · exact h A g
    · rw [Finset.mem_singleton.1 g]
      omega

theorem gr {S : Finset V} {k : ℕ} {P Q : Vx S k} (a : (G S k).Adj P Q) {m : ℕ}
    (h : ∀ A ∈ P.1, A.card ≤ m) : ∀ A ∈ Q.1, A.card ≤ m + 1 := by
  obtain ⟨_, R, A, B, x, u, v, e, e'⟩ := a
  rw [e] at h
  rw [e']
  intro X hX
  rcases Finset.mem_insert.1 hX with g | g
  · have t := h _ (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem u] at t
    rw [g]
    omega
  · rcases Finset.mem_insert.1 g with g | g
    · have t := h _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rw [g, Finset.card_insert_of_notMem v]
      omega
    · have t := h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem g))
      omega

theorem gw {S : Finset V} {k : ℕ} {P Q : Vx S k} (w : (G S k).Walk P Q) : ∀ m : ℕ,
    (∀ A ∈ P.1, A.card ≤ m) → ∀ A ∈ Q.1, A.card ≤ m + w.length := by
  induction w with
  | nil => exact fun m h => h
  | cons a w ih =>
    intro m h A hA
    have t := ih (m + 1) (gr a h) A hA
    refine t.trans (Nat.le_of_eq ?_)
    show m + 1 + w.length = m + (w.length + 1)
    omega

theorem hs {S : Finset V} {k : ℕ} {P : Finset (Finset V)} (c : Cf S k P) (k1 : 1 ≤ k)
    (h : ∀ A ∈ P, ∀ B ∈ P, 1 < A.card → 1 < B.card → A = B) :
    ∃ A ∈ P, S.card + 1 ≤ A.card + k := by
  have pd : ((P : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    intro A a B b n
    show Disjoint A B
    exact Finset.disjoint_left.2 fun x u v =>
      n (cf_q c (Finset.mem_coe.1 a) (Finset.mem_coe.1 b) u v)
  have e : S.card = ∑ A ∈ P, A.card := by
    rw [← c.c, Finset.card_biUnion pd]
    rfl
  have n : P.Nonempty := Finset.card_pos.1 (by
    have := c.d
    omega)
  obtain ⟨A, a, m⟩ := Finset.exists_max_image P (fun A => A.card) n
  refine ⟨A, a, ?_⟩
  have u : ∑ B ∈ P.erase A, B.card ≤ (P.erase A).card := by
    calc ∑ B ∈ P.erase A, B.card ≤ ∑ _B ∈ P.erase A, 1 := by
          refine Finset.sum_le_sum fun B b => ?_
          have b' := Finset.mem_erase.1 b
          by_contra l
          have l' : 1 < B.card := by omega
          have g : B.card ≤ A.card := m B b'.2
          exact b'.1 (h B b'.2 A a l' (by omega))
      _ = (P.erase A).card := by simp
  have t := Finset.card_erase_of_mem a
  have v := Finset.add_sum_erase P (fun B => B.card) a
  have w := c.d
  have v' : A.card + ∑ B ∈ P.erase A, B.card = ∑ B ∈ P, B.card := v
  omega

theorem lo {S : Finset V} (s : 4 ≤ S.card) (c : (G S 4).Connected) :
    ∃ P Q, S.card - 3 - (S.card + 3) / 4 ≤ (G S 4).dist P Q := by
  obtain ⟨f, i⟩ := fi S
  obtain ⟨P, p, a⟩ := bl f ((S.card + 3) / 4) (by omega) 3 S i s (by omega)
  obtain ⟨Q, q, _, b⟩ := hk f 3 S i s
  obtain ⟨A, hA, l⟩ := hs q (by norm_num) b
  obtain ⟨w, e⟩ := c.exists_walk_length_eq_dist ⟨P, p⟩ ⟨Q, q⟩
  refine ⟨⟨P, p⟩, ⟨Q, q⟩, ?_⟩
  have t := gw w _ a A hA
  omega

end A

end

end PG.Fb

namespace PG

theorem p12 (h : P33q) : P12 := by
  intro S s
  have n : Nonempty (Vx S 4) := ex S 4 (by norm_num) s
  have c : (G S 4).Connected := by
    refine ⟨fun P Q => ?_⟩
    obtain ⟨_, _, r⟩ := (Fb.up h P.2 Q.2).b
    exact r
  refine ⟨c, fun P Q => ?_, Fb.lo s c⟩
  obtain ⟨_, _, w, l⟩ := Fb.up h P.2 Q.2
  exact (SimpleGraph.dist_le w).trans l

end PG
