import PartitionGraphs.Ra4

namespace PG.Ra

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {d : ℕ}

theorem Gs.v {S : Finset (E d)} {k : ℕ} {p : E d} {P Q : Finset (Finset (E d))}
    (h : Rp S k p P Q) : Cf S k Q ∧ Rd p Q := by
  obtain ⟨_, b, _, e, _⟩ := h
  exact ⟨b, e⟩

theorem tw {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf S k P) (k2 : 2 ≤ k) :
    ∃ A ∈ P, ∃ B ∈ P, A ≠ B := by
  have t : 1 < P.card := by
    rw [c.d]
    omega
  exact Finset.one_lt_card.1 t

theorem r0 {S : Finset (E d)} {k : ℕ} {p : E d} {h : E d →ₗ[ℝ] ℝ} {P : Finset (Finset (E d))}
    {A B : Finset (E d)} (c : Cf S k P) (r : Rd p P) (z : ∀ x ∈ S, h (x - p) ≠ 0) (hA : A ∈ P)
    (b : B ∈ P) (y : ∀ x ∈ A, 0 < h (x - p)) (hB : ∀ x ∈ B, h (x - p) < 0)
    (q : ¬∃ C ∈ P, C ≠ A ∧ 1 < C.card ∧ ∃ x ∈ C, 0 < h (x - p)) :
    ∃ Q, Rp S k p P Q ∧ Gs S k p Q := by
  have t : ∀ C ∈ P, (∀ x ∈ C, 0 < h (x - p)) ∨ ∀ x ∈ C, h (x - p) < 0 := by
    intro C hC
    by_cases m : C = A
    · rw [m]
      exact Or.inl y
    · by_cases l : 1 < C.card
      · refine Or.inr fun x hx => ?_
        rcases lt_or_gt_of_ne (z x (cf_s c hC hx)) with u | u
        · exact u
        · exact absurd ⟨C, hC, m, l, x, hx, u⟩ q
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.1
          (le_antisymm (not_lt.1 l) (Finset.card_pos.2 (c.a C hC)))
        rw [hx]
        rcases lt_or_gt_of_ne (z x (cf_s c hC (by rw [hx]; exact Finset.mem_singleton_self x)))
          with u | u
        · refine Or.inr fun w hw => ?_
          rw [Finset.mem_singleton.1 hw]
          exact u
        · refine Or.inl fun w hw => ?_
          rw [Finset.mem_singleton.1 hw]
          exact u
  obtain ⟨a', b', u⟩ := pu c r t ⟨A, hA, y⟩ ⟨B, b, hB⟩
  exact ⟨P, rp_r c r, h, a', b', z, u⟩

theorem r3 (a : P82) {S : Finset (E 3)} {k : ℕ} {p : E 3} {h : E 3 →ₗ[ℝ] ℝ} (g : Gn S p)
    (z : ∀ x ∈ S, h (x - p) ≠ 0) (B : Finset (E 3)) (hB : ∀ x ∈ B, h (x - p) < 0) :
    ∀ (n : ℕ) (P : Finset (Finset (E 3))) (A : Finset (E 3)), (Po S h p \ A).card ≤ n →
    Cf S k P → Rd p P → A ∈ P → B ∈ P → (∀ x ∈ A, 0 < h (x - p)) →
    ∃ Q, Rp S k p P Q ∧ Gs S k p Q := by
  intro n
  induction n with
  | zero =>
    intro P A e c r hA b y
    by_cases q : ∃ C ∈ P, C ≠ A ∧ 1 < C.card ∧ ∃ x ∈ C, 0 < h (x - p)
    · exfalso
      obtain ⟨C, hC, m, _, x, hx, l⟩ := q
      have t : x ∈ Po S h p \ A := Finset.mem_sdiff.2 ⟨po.2 ⟨cf_s c hC hx, l⟩,
        fun u => m (cf_q c hC hA hx u)⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 e)] at t
      exact Finset.notMem_empty x t
    · exact r0 c r z hA b y hB q
  | succ n ih =>
    intro P A e c r hA b y
    by_cases q : ∃ C ∈ P, C ≠ A ∧ 1 < C.card ∧ ∃ x ∈ C, 0 < h (x - p)
    · obtain ⟨Q, w, u1, u2, u3, u4, u5⟩ := a S k p h P A c r g z hA y q
      have v := Gs.v u1
      have wS : w ∈ S := cf_s v.1 u4 (Finset.mem_insert_self _ _)
      have t : (Po S h p \ insert w A).card < (Po S h p \ A).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨w, ?_, ?_⟩)
        · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _)
        · exact Finset.mem_sdiff.2 ⟨po.2 ⟨wS, u3⟩, u2⟩
        · intro m
          exact (Finset.mem_sdiff.1 m).2 (Finset.mem_insert_self _ _)
      obtain ⟨Q', s, s'⟩ := ih Q (insert w A) (by omega) v.1 v.2 u4 (u5 B b hB) fun x hx => by
        rcases Finset.mem_insert.1 hx with o | o
        · rw [o]
          exact u3
        · exact y x o
      exact ⟨Q', u1.t s, s'⟩
    · exact r0 c r z hA b y hB q

theorem pp {S : Finset (E d)} {k : ℕ} {p : E d} {P : Finset (Finset (E d))} (g : Gn S p)
    (s : 1 < S.card) (c : Cf S k P) (r : Rd p P) {A B : Finset (E d)} (hA : A ∈ P) (hB : B ∈ P)
    (n : A ≠ B) : ∃ h : E d →ₗ[ℝ] ℝ, (∀ x ∈ S, h (x - p) ≠ 0) ∧ (∀ x ∈ A, 0 < h (x - p)) ∧
      ∀ x ∈ B, h (x - p) < 0 := by
  obtain ⟨f, u, v⟩ := r A hA B hB n
  obtain ⟨h, m, z⟩ := pz S p (ob g s) f
  exact ⟨h, z, fun x hx => (m x (cf_s c hA hx)).1 (u x hx),
    fun x hx => (m x (cf_s c hB hx)).2 (v x hx)⟩

theorem x3 {S : Finset (E d)} {k : ℕ} {p : E d} {P : Finset (Finset (E d))} (g : Gn S p)
    (s : k < S.card) (k2 : 2 ≤ k) (k3 : k ≤ 3) (c : Cf S k P) (r : Rd p P) :
    ∃ Q, Rp S k p P Q ∧ Gs S k p Q := by
  obtain ⟨A, hA, B, hB, n⟩ := tw c k2
  obtain ⟨h, z, u, v⟩ := pp g (by omega) c r hA hB n
  have b' : B ∈ P.erase A := Finset.mem_erase.2 ⟨n.symm, hB⟩
  have e : ((P.erase A).erase B).card ≤ 1 := by
    rw [Finset.card_erase_of_mem b', Finset.card_erase_of_mem hA, c.d]
    omega
  by_cases o : ∃ D ∈ P, D ≠ A ∧ D ≠ B
  · obtain ⟨D, hD, d1, d2⟩ := o
    refine wt g z c r hA hD u ⟨B, hB, v⟩ fun C hC c1 c2 => ?_
    by_cases c3 : C = B
    · rw [c3]
      exact v
    · exact absurd (Finset.card_le_one.1 e C
        (Finset.mem_erase.2 ⟨c3, Finset.mem_erase.2 ⟨c1, hC⟩⟩) D
        (Finset.mem_erase.2 ⟨d2, Finset.mem_erase.2 ⟨d1, hD⟩⟩)) c2
  · exact wt g z c r hA hB u ⟨B, hB, v⟩ fun C hC c1 c2 => absurd ⟨C, hC, c1, c2⟩ o

theorem x4 {S : Finset (E d)} {p : E d} {P : Finset (Finset (E d))} (g : Gn S p)
    (s : 4 < S.card) (c : Cf S 4 P) (r : Rd p P) {A B C : Finset (E d)} (hA : A ∈ P)
    (hB : B ∈ P) (hC : C ∈ P) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) {f : E d →ₗ[ℝ] ℝ}
    (fa : ∀ x ∈ A, 0 < f (x - p)) (fb : ∀ x ∈ B, f (x - p) < 0)
    (fc : ∀ x ∈ C, f (x - p) < 0) : ∃ Q, Rp S 4 p P Q ∧ Gs S 4 p Q := by
  obtain ⟨h, m, z⟩ := pz S p (ob g (by omega)) f
  have b1 : B ∈ P.erase A := Finset.mem_erase.2 ⟨ab.symm, hB⟩
  have c1 : C ∈ (P.erase A).erase B :=
    Finset.mem_erase.2 ⟨bc.symm, Finset.mem_erase.2 ⟨ac.symm, hC⟩⟩
  have e : (((P.erase A).erase B).erase C).card = 1 := by
    rw [Finset.card_erase_of_mem c1, Finset.card_erase_of_mem b1, Finset.card_erase_of_mem hA,
      c.d]
  obtain ⟨D, hD⟩ := Finset.card_eq_one.1 e
  have dD : D ∈ ((P.erase A).erase B).erase C := by
    rw [hD]
    exact Finset.mem_singleton_self D
  have hD' : D ∈ P :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase dD))
  have vb : ∀ x ∈ B, h (x - p) < 0 := fun x hx => (m x (cf_s c hB hx)).2 (fb x hx)
  refine wt g z c r hA hD' (fun x hx => (m x (cf_s c hA hx)).1 (fa x hx)) ⟨B, hB, vb⟩ ?_
  intro X hX n1 n2
  by_cases n3 : X = B
  · rw [n3]
    exact vb
  · by_cases n4 : X = C
    · rw [n4]
      exact fun x hx => (m x (cf_s c hC hx)).2 (fc x hx)
    · have t : X ∈ ((P.erase A).erase B).erase C := Finset.mem_erase.2
        ⟨n4, Finset.mem_erase.2 ⟨n3, Finset.mem_erase.2 ⟨n1, hX⟩⟩⟩
      rw [hD] at t
      exact absurd (Finset.mem_singleton.1 t) n2

theorem x1 {S : Finset (E d)} {p : E d} {P : Finset (Finset (E d))} (g : Gn S p)
    (s : 4 < S.card) (c : Cf S 4 P) (r : Rd p P) {x : E d} (hx : {x} ∈ P) :
    ∃ Q, Rp S 4 p P Q ∧ Gs S 4 p Q := by
  have t : 1 < (P.erase {x}).card := by
    rw [Finset.card_erase_of_mem hx, c.d]
    norm_num
  obtain ⟨B, hB, C, hC, n⟩ := Finset.one_lt_card.1 t
  have b := Finset.mem_erase.1 hB
  have b' := Finset.mem_erase.1 hC
  obtain ⟨h, z, u, v⟩ := pp g (by omega) c r b.2 b'.2 n
  rcases lt_or_gt_of_ne (z x (cf_s c hx (Finset.mem_singleton_self x))) with l | l
  · refine x4 g s c r b.2 b'.2 hx n b.1 b'.1 u v fun y hy => ?_
    rw [Finset.mem_singleton.1 hy]
    exact l
  · refine x4 (f := -h) g s c r b'.2 b.2 hx n.symm b'.1 b.1 (fun y hy => ?_) (fun y hy => ?_)
      fun y hy => ?_
    · rw [LinearMap.neg_apply]
      linarith [v y hy]
    · rw [LinearMap.neg_apply]
      linarith [u y hy]
    · rw [LinearMap.neg_apply, Finset.mem_singleton.1 hy]
      linarith

end A

end

end PG.Ra

namespace PG

theorem p85 (a : P82) (b : P84) (c : P81) : P85 := by
  intro k k2 S p ks g
  refine Ra.uf b k2 ks g (fun a a1 _ => cnk c a a1) fun P u v => ?_
  obtain ⟨A, hA, B, hB, n⟩ := Ra.tw u k2
  obtain ⟨h, z, s, t⟩ := Ra.pp g (by omega) u v hA hB n
  exact Ra.r3 a g z B t _ P A le_rfl u v hA hB s

end PG
