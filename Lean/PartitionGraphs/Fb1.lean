import PartitionGraphs.Com

namespace PG.Fb

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

theorem ct (A : Finset V) {H : V → ℝ} (h : ∀ x ∈ A, H x ≠ 0) :
    (A.filter fun x => 0 < H x).card + (A.filter fun x => H x < 0).card = A.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (u | u)
      · exact u.1
      · exact u.1
    · intro u
      rcases lt_or_gt_of_ne (h x u) with l | l
      · exact Or.inr ⟨u, l⟩
      · exact Or.inl ⟨u, l⟩
  · refine Finset.disjoint_left.2 fun x u v => ?_
    exact lt_asymm (Finset.mem_filter.1 u).2 (Finset.mem_filter.1 v).2

theorem ca {S : Finset V} {k : ℕ} {P : Finset (Finset V)} (c : Cf S k P) {A : Finset V}
    (h : A ∈ P) : A.card + k ≤ S.card + 1 := by
  have pd : ((P : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    intro A a B b n
    show Disjoint A B
    exact Finset.disjoint_left.2 fun x u v => n (cf_q c (Finset.mem_coe.1 a) (Finset.mem_coe.1 b) u v)
  have e : S.card = ∑ A ∈ P, A.card := by
    rw [← c.c, Finset.card_biUnion pd]
    rfl
  have t := Finset.card_erase_of_mem h
  have u : (P.erase A).card ≤ ∑ B ∈ P.erase A, B.card := by
    calc (P.erase A).card = ∑ _B ∈ P.erase A, 1 := by simp
      _ ≤ ∑ B ∈ P.erase A, B.card := Finset.sum_le_sum fun B b =>
        Finset.card_pos.2 (c.a B (Finset.mem_of_mem_erase b))
  have v := Finset.add_sum_erase P (fun B => B.card) h
  have w := c.d
  omega

theorem swl {S : Finset V} {R : Finset (Finset V)} {k : ℕ} {H : V → ℝ} (hH : Ae H)
    (r : ∀ C ∈ R, C.Nonempty) (rr : ∀ C ∈ R, ∀ D ∈ R, C ≠ D → Sp C D)
    (c : k = R.card + 2) : ∀ (n : ℕ) (A B : Finset V),
    (A.filter fun x => H x < 0).card = n → B.Nonempty → (∀ x ∈ B, H x < 0) →
    (∀ x ∈ A, H x ≠ 0) → (∃ x ∈ A, 0 < H x) → Sp A B → (∀ C ∈ R, Sp C A) →
    (∀ C ∈ R, Sp C (B ∪ A.filter fun x => H x < 0)) → S = A ∪ (B ∪ R.biUnion id) →
    Rl S k n (insert A (insert B R))
      (insert (A.filter fun x => 0 < H x) (insert (B ∪ A.filter fun x => H x < 0) R)) := by
  intro n
  induction n with
  | zero =>
    intro A B h b _ g q ab ra rb s
    have e : (A.filter fun x => H x < 0) = ∅ := Finset.card_eq_zero.1 h
    have e' : (A.filter fun x => 0 < H x) = A := by
      apply Finset.filter_true_of_mem
      intro x hx
      by_contra l
      have m : x ∈ A.filter fun x => H x < 0 :=
        Finset.mem_filter.2 ⟨hx, lt_of_le_of_ne (not_lt.1 l) (g x hx)⟩
      rw [e] at m
      exact Finset.notMem_empty x m
    rw [e, Finset.union_empty] at rb
    rw [e, e', Finset.union_empty]
    obtain ⟨x, hx, _⟩ := q
    exact rl_r 0 (mk2 ⟨x, hx⟩ b ab r ra rb rr s c)
  | succ n ih =>
    intro A B h b l g q ab ra rb s
    obtain ⟨F, hF, Fa, Fb⟩ := sp_o ab
    have m : ∃ x ∈ A, H x < 0 := by
      have t : (A.filter fun x => H x < 0).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨x, hx⟩ := t
      exact ⟨x, Finset.mem_filter.1 hx⟩
    obtain ⟨x, xA, xH, sx⟩ := s1 hF hH Fa Fb l g m
    have xB : x ∉ B := fun t => sp_d ab xA t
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
    have e2 : (insert x B ∪ (A.erase x).filter fun y => H y < 0) =
        B ∪ A.filter fun y => H y < 0 := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ((u | u) | ⟨⟨_, u⟩, v⟩)
        · rw [u]
          exact Or.inr ⟨xA, xH⟩
        · exact Or.inl u
        · exact Or.inr ⟨u, v⟩
      · rintro (u | ⟨u, v⟩)
        · exact Or.inl (Or.inr u)
        · by_cases w : y = x
          · exact Or.inl (Or.inl w)
          · exact Or.inr ⟨⟨w, u⟩, v⟩
    have e3 : ((A.erase x).filter fun y => H y < 0) = (A.filter fun y => H y < 0).erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact and_assoc
    have h' : ((A.erase x).filter fun y => H y < 0).card = n := by
      have u := congrArg Finset.card e3
      have o : x ∈ A.filter fun y => H y < 0 := Finset.mem_filter.2 ⟨xA, xH⟩
      have v := Finset.card_erase_of_mem o
      omega
    have s' : S = A.erase x ∪ (insert x B ∪ R.biUnion id) := by
      rw [s]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (u | u | u)
        · by_cases w : y = x
          · exact Or.inr (Or.inl (Or.inl w))
          · exact Or.inl ⟨w, u⟩
        · exact Or.inr (Or.inl (Or.inr u))
        · exact Or.inr (Or.inr u)
      · rintro (⟨_, u⟩ | (u | u) | u)
        · exact Or.inl u
        · rw [u]
          exact Or.inl xA
        · exact Or.inr (Or.inl u)
        · exact Or.inr (Or.inr u)
    have ra' : ∀ C ∈ R, Sp C (A.erase x) := fun C hC =>
      sp_m (ra C hC) (Finset.Subset.refl _) (Finset.erase_subset _ _)
    have rB : ∀ C ∈ R, Sp C B := fun C hC =>
      sp_m (rb C hC) (Finset.Subset.refl _) Finset.subset_union_left
    have rb' : ∀ C ∈ R, Sp C (insert x B) := by
      intro C hC
      refine sp_m (rb C hC) (Finset.Subset.refl _) ?_
      intro y hy
      rcases Finset.mem_insert.1 hy with u | u
      · rw [u]
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨xA, xH⟩)
      · exact Finset.mem_union_left _ u
    obtain ⟨z, zA, zH⟩ := q
    have zx : z ≠ x := by
      intro w
      rw [w] at zH
      linarith
    have zE : z ∈ A.erase x := Finset.mem_erase.2 ⟨zx, zA⟩
    have c1 : Cf S k (insert A (insert B R)) := mk2 ⟨x, xA⟩ b ab r ra rB rr s c
    have c2 : Cf S k (insert (A.erase x) (insert (insert x B) R)) :=
      mk2 ⟨z, zE⟩ (Finset.insert_nonempty x B) sx r ra' rb' rr s' c
    have mv : Mv (insert A (insert B R)) (insert (A.erase x) (insert (insert x B) R)) :=
      ⟨R, A.erase x, B, x, Finset.notMem_erase x A, xB, by rw [Finset.insert_erase xA], rfl⟩
    have st := ih (A.erase x) (insert x B) h' (Finset.insert_nonempty x B)
      (fun y hy => by
        rcases Finset.mem_insert.1 hy with u | u
        · rw [u]
          exact xH
        · exact l y u)
      (fun y hy => g y (Finset.mem_of_mem_erase hy)) ⟨z, zE, zH⟩ sx ra'
      (by
        rw [e2]
        exact rb) s'
    rw [e1, e2] at st
    exact ((rl_m c1 c2 mv).t st).w (by omega)

theorem pil {S A B : Finset V} {R : Finset (Finset V)} {k : ℕ} {H : V → ℝ} {p : V}
    (hH : Ae H) (hp : 0 < H p) (pA : p ∈ A) (hA : ∀ x ∈ A, x ≠ p → H x < 0)
    (b : B.Nonempty) (hB : ∀ x ∈ B, H x < 0) (ab : Sp A B) (r : ∀ C ∈ R, C.Nonempty)
    (rr : ∀ C ∈ R, ∀ D ∈ R, C ≠ D → Sp C D) (ru : ∀ C ∈ R, Sp C (B ∪ A))
    (s : S = A ∪ (B ∪ R.biUnion id)) (c : k = R.card + 2) :
    ∃ Q, Rl S k (A.card - 1) (insert A (insert B R)) Q ∧ {p} ∈ Q := by
  have e : (A.filter fun x => 0 < H x) = {p} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨u, v⟩
      by_contra n
      exact lt_asymm v (hA y u n)
    · intro u
      rw [u]
      exact ⟨pA, hp⟩
  have g : ∀ x ∈ A, H x ≠ 0 := by
    intro x hx
    by_cases n : x = p
    · rw [n]
      exact hp.ne'
    · exact (hA x hx n).ne
  have t := swl hH r rr c (A.filter fun x => H x < 0).card A B rfl b hB g ⟨p, pA, hp⟩ ab
    (fun C hC => sp_m (ru C hC) (Finset.Subset.refl _) Finset.subset_union_right)
    (fun C hC => sp_m (ru C hC) (Finset.Subset.refl _)
      (Finset.union_subset_union (Finset.Subset.refl _) (Finset.filter_subset _ _))) s
  rw [e] at t
  have u := ct A g
  rw [e, Finset.card_singleton] at u
  exact ⟨_, t.w (by omega), Finset.mem_insert_self _ _⟩

theorem jnl {S T : Finset V} {k r n : ℕ} {P Q R : Finset (Finset V)} {H : V → ℝ} (hH : Ae H)
    (hS : ∀ x ∈ S, H x < 0) (hT : ∀ x ∈ T, 0 < H x) (q : Cf T r R) (h : Rl S k n P Q) :
    Rl (S ∪ T) (k + r) n (P ∪ R) (Q ∪ R) := by
  have a : ∀ (u v : Vx S k) (w : (G S k).Walk u v), Rl (S ∪ T) (k + r) w.length (u.1 ∪ R) (v.1 ∪ R) := by
    intro u v w
    induction w with
    | @nil u => exact rl_r _ (cf_j hH hS hT u.2 q)
    | @cons u v z b _ ih =>
      obtain ⟨_, R0, A, B, x, m, m', e, e'⟩ := b
      refine Rl.w (Rl.t (rl_m (cf_j hH hS hT u.2 q)
        (cf_j hH hS hT v.2 q) ⟨R0 ∪ R, A, B, x, m, m', ?_, ?_⟩) ih) (Nat.le_of_eq (Nat.add_comm _ _))
      · rw [e, Finset.insert_union, Finset.insert_union]
      · rw [e', Finset.insert_union, Finset.insert_union]
  obtain ⟨p, p', w, l⟩ := h
  exact (a ⟨P, p⟩ ⟨Q, p'⟩ w).w l

def Ep (S : Finset V) (p : V) : Prop :=
  p ∈ S ∧ ∃ H : V → ℝ, Ae H ∧ 0 < H p ∧ ∀ y ∈ S, y ≠ p → H y < 0

theorem jpl {S : Finset V} {k n : ℕ} {p : V} (h : Ep S p) {P Q : Finset (Finset V)}
    (r : Rl (S.erase p) k n P Q) : Rl S (k + 1) n (P ∪ {{p}}) (Q ∪ {{p}}) := by
  obtain ⟨hp, H, a, b, c⟩ := h
  have t := jnl a (fun x hx => c x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
    (fun x hx => by
      rw [Finset.mem_singleton.1 hx]
      exact b) (one {p} (Finset.singleton_nonempty p)) r
  rw [er_u hp] at t
  exact t

end

end PG.Fb
