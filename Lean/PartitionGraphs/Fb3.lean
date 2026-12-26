import PartitionGraphs.Fb2

namespace PG.Fb

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

theorem hl {A B : Finset V} {f H : V → ℝ} (hf : Ae f) (hH : Ae H)
    (i : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, f x = f y → x = y) (a1 : ∀ x ∈ A, 0 < f x)
    (b1 : ∀ x ∈ B, f x < 0) (g : ∀ x ∈ A, H x ≠ 0) (g' : ∀ x ∈ B, H x ≠ 0) {z : V}
    (hz : z ∈ A) (zH : H z < 0) (mA : ∀ y ∈ A, H y < 0 → f z / (-H z) ≤ f y / (-H y))
    (mB : ∀ y ∈ B, 0 < H y → f z / (-H z) ≤ f y / (-H y)) :
    ∃ x ∈ A, H x < 0 ∧ Sp (A.erase x) (insert x B) := by
  have zn : 0 < -H z := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = f z / (-H z) := ⟨_, rfl⟩
  have tp : 0 < t := by
    rw [ht]
    exact div_pos (a1 z hz) zn
  have h1 : ∀ y ∈ A, H y < 0 → 0 ≤ f y + t * H y := by
    intro y hy l
    have v : 0 < -H y := by linarith
    have u := mA y hy l
    rw [← ht, le_div_iff₀ v] at u
    have w : t * (-H y) = -(t * H y) := by ring
    linarith
  have h2 : ∀ y ∈ B, f y + t * H y ≤ 0 := by
    intro y hy
    rcases lt_or_gt_of_ne (g' y hy) with l | l
    · have u1 := mul_neg_of_pos_of_neg tp l
      linarith [b1 y hy]
    · have u := mB y hy l
      rw [← ht, div_neg, ← neg_div, le_div_iff₀ l] at u
      linarith
  have hzz : f z + t * H z = 0 := by
    have u : t * (-H z) = f z := by
      rw [ht]
      exact div_mul_cancel₀ _ zn.ne'
    have w : t * (-H z) = -(t * H z) := by ring
    linarith
  obtain ⟨x, hx, mx⟩ := Finset.exists_min_image
    ((A.filter fun x => H x < 0).filter fun x => f x + t * H x = 0) f
    ⟨z, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hz, zH⟩, hzz⟩⟩
  have hx1 := Finset.mem_filter.1 hx
  have hx2 := Finset.mem_filter.1 hx1.1
  obtain ⟨e, e0, k⟩ := pr (A ∪ B) (fun y => f y + t * H y) fun y => f y - f x
  have k1 := k e e0 le_rfl
  obtain ⟨e', e0', k'⟩ := pr (A ∪ B) (fun y => f y + t * H y + e * (f y - f x)) fun _ => -1
  have k2 := k' e' e0' le_rfl
  have q1 : ∀ y ∈ A, y ≠ x → 0 < f y + t * H y + e * (f y - f x) := by
    intro y hy n
    by_cases c : 0 < f y + t * H y
    · exact (k1 y (Finset.mem_union_left _ hy)).1 c
    · by_cases l : H y < 0
      · have c2 : f y + t * H y = 0 := le_antisymm (not_lt.1 c) (h1 y hy l)
        have u1 : f x ≤ f y := mx y (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hy, l⟩, c2⟩)
        have u2 : f x ≠ f y := fun q => n (i y (Finset.mem_union_left _ hy) x
          (Finset.mem_union_left _ hx2.1) q.symm)
        have u3 : 0 < f y - f x := by linarith [lt_of_le_of_ne u1 u2]
        have u4 := mul_pos e0 u3
        linarith
      · exfalso
        apply c
        have u1 : 0 < H y := lt_of_le_of_ne (not_lt.1 l) (g y hy).symm
        have u2 := mul_pos tp u1
        have u3 := a1 y hy
        linarith
  have q2 : ∀ y ∈ B, f y + t * H y + e * (f y - f x) < 0 := by
    intro y hy
    rcases lt_or_eq_of_le (h2 y hy) with l | l
    · exact (k1 y (Finset.mem_union_right _ hy)).2 l
    · have u3 : f y - f x < 0 := by linarith [b1 y hy, a1 x hx2.1]
      have u4 := mul_neg_of_pos_of_neg e0 u3
      linarith
  refine ⟨x, hx2.1, hx2.2, sp_i (fun y => f y + t * H y + e * (f y - f x) + e' * (-1)) ?_ ?_ ?_⟩
  · exact ae_e (ae_c (1 + e) t (-(e * f x) - e') hf hH) fun y => by ring
  · intro y hy
    have hy' := Finset.mem_erase.1 hy
    exact (k2 y (Finset.mem_union_left _ hy'.2)).1 (q1 y hy'.2 hy'.1)
  · intro y hy
    show f y + t * H y + e * (f y - f x) + e' * (-1) < 0
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h, hx1.2, sub_self, mul_zero]
      linarith
    · exact (k2 y (Finset.mem_union_right _ h)).2 (q2 y h)

theorem s2 {A B : Finset V} {H : V → ℝ} (s : Sp A B) (hH : Ae H) (g : ∀ x ∈ A, H x ≠ 0)
    (g' : ∀ x ∈ B, H x ≠ 0) (n : (∃ x ∈ A, H x < 0) ∨ ∃ x ∈ B, 0 < H x) :
    (∃ x ∈ A, H x < 0 ∧ Sp (A.erase x) (insert x B)) ∨
      ∃ x ∈ B, 0 < H x ∧ Sp (B.erase x) (insert x A) := by
  obtain ⟨F, hF, a, b⟩ := sp_o s
  obtain ⟨f, hf, s, _, i⟩ := ij (A ∪ B) hF
  have a1 : ∀ x ∈ A, 0 < f x := fun x hx => (s x (Finset.mem_union_left _ hx)).1 (a x hx)
  have b1 : ∀ x ∈ B, f x < 0 := fun x hx => (s x (Finset.mem_union_right _ hx)).2 (b x hx)
  have Dn : ((A.filter fun x => H x < 0) ∪ B.filter fun x => 0 < H x).Nonempty := by
    rcases n with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
    · exact ⟨x, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)⟩
    · exact ⟨x, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)⟩
  obtain ⟨z, hz, mz⟩ := Finset.exists_min_image _ (fun x => f x / (-H x)) Dn
  have mA : ∀ y ∈ A, H y < 0 → f z / (-H z) ≤ f y / (-H y) := fun y hy h =>
    mz y (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hy, h⟩))
  have mB : ∀ y ∈ B, 0 < H y → f z / (-H z) ≤ f y / (-H y) := fun y hy h =>
    mz y (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hy, h⟩))
  rcases Finset.mem_union.1 hz with h | h
  · have h := Finset.mem_filter.1 h
    exact Or.inl (hl hf hH i a1 b1 g g' h.1 h.2 mA mB)
  · have h := Finset.mem_filter.1 h
    obtain ⟨x, h1, h2, h3⟩ := hl (A := B) (B := A) (f := fun x => -f x) (H := fun x => -H x)
      (ae_n hf) (ae_n hH)
      (fun x hx y hy q => i x (by rwa [Finset.union_comm]) y (by rwa [Finset.union_comm])
        (neg_injective q)) (fun x hx => neg_pos.2 (b1 x hx)) (fun x hx => neg_neg_of_pos (a1 x hx))
      (fun x hx => neg_ne_zero.2 (g' x hx)) (fun x hx => neg_ne_zero.2 (g x hx)) h.1
      (neg_neg_of_pos h.2)
      (fun y hy l => by
        rw [neg_div_neg_eq, neg_div_neg_eq]
        exact mB y hy (neg_neg_iff_pos.1 l))
      (fun y hy l => by
        rw [neg_div_neg_eq, neg_div_neg_eq]
        exact mA y hy (neg_pos.1 l))
    exact Or.inr ⟨x, h1, neg_neg_iff_pos.1 h2, h3⟩

theorem c2 {S A B : Finset V} (a : A.Nonempty) (b : B.Nonempty) (s : Sp A B) (e : S = A ∪ B) :
    Cf S 2 {A, B} := by
  have t := mk2 (S := S) (R := ∅) (k := 2) a b s (by simp) (by simp) (by simp) (by simp)
    (by rw [e, Finset.biUnion_empty, Finset.union_empty]) (by simp)
  exact t

theorem st {S A B : Finset V} (s : Sp A B) (e : S = A ∪ B) {x : V} (hx : x ∈ A)
    (n : (A.erase x).Nonempty) (b : B.Nonempty) (s' : Sp (A.erase x) (insert x B)) :
    S = A.erase x ∪ insert x B ∧ Rl S 2 1 {A, B} {A.erase x, insert x B} := by
  have e' : S = A.erase x ∪ insert x B := by
    rw [e]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (u | u)
      · by_cases w : y = x
        · exact Or.inr (Or.inl w)
        · exact Or.inl ⟨w, u⟩
      · exact Or.inr (Or.inr u)
    · rintro (⟨_, u⟩ | u | u)
      · exact Or.inl u
      · rw [u]
        exact Or.inl hx
      · exact Or.inr u
  refine ⟨e', rl_m (c2 ⟨x, hx⟩ b s e) (c2 n (Finset.insert_nonempty _ _) s' e')
    ⟨∅, A.erase x, B, x, Finset.notMem_erase x A, fun t => sp_d s hx t, ?_, rfl⟩⟩
  rw [Finset.insert_erase hx]
  rfl

theorem cd {A B : Finset V} {H : V → ℝ} {x : V} (hx : x ∈ A) (h : H x < 0) :
    ((A.erase x).filter fun y => H y < 0).card + 1 = (A.filter fun y => H y < 0).card ∧
      ((insert x B).filter fun y => 0 < H y) = B.filter fun y => 0 < H y := by
  constructor
  · have e : ((A.erase x).filter fun y => H y < 0) = (A.filter fun y => H y < 0).erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact and_assoc
    rw [e]
    exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hx, h⟩)
  · rw [Finset.filter_insert, ite_eq_right (not_lt.2 h.le)]

theorem fl {S A B : Finset V} {H : V → ℝ} (e : S = A ∪ B) (a : (A.filter fun x => H x < 0) = ∅)
    (b : ∀ x ∈ B, H x < 0) (n : ∀ x ∈ S, H x ≠ 0) : (S.filter fun x => 0 < H x) = A := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨u, v⟩
    rw [e] at u
    rcases Finset.mem_union.1 u with u | u
    · exact u
    · exact absurd v (not_lt.2 (b x u).le)
  · intro u
    have xS : x ∈ S := by
      rw [e]
      exact Finset.mem_union_left _ u
    refine ⟨xS, ?_⟩
    rcases lt_or_gt_of_ne (n x xS) with l | l
    · have m : x ∈ A.filter fun x => H x < 0 := Finset.mem_filter.2 ⟨u, l⟩
      rw [a] at m
      exact absurd m (Finset.notMem_empty x)
    · exact l

theorem sd {S : Finset V} {H : V → ℝ} (hH : Ae H) (g : ∀ x ∈ S, H x ≠ 0) : ∀ (n : ℕ)
    (A B : Finset V), (A.filter fun x => H x < 0).card + (B.filter fun x => 0 < H x).card = n →
    (∃ x ∈ A, 0 < H x) → (∃ x ∈ B, H x < 0) → Sp A B → S = A ∪ B →
    Rl S 2 n {A, B} {S.filter fun x => 0 < H x, S.filter fun x => H x < 0} := by
  intro n
  induction n with
  | zero =>
    intro A B c a b s e
    have a' : A.Nonempty := by
      obtain ⟨x, h, _⟩ := a
      exact ⟨x, h⟩
    have b' : B.Nonempty := by
      obtain ⟨x, h, _⟩ := b
      exact ⟨x, h⟩
    have c1 : (A.filter fun x => H x < 0) = ∅ := Finset.card_eq_zero.1 (by omega)
    have c3 : (B.filter fun x => 0 < H x) = ∅ := Finset.card_eq_zero.1 (by omega)
    have gA : ∀ x ∈ A, H x ≠ 0 := fun x hx => g x (by
      rw [e]
      exact Finset.mem_union_left _ hx)
    have gB : ∀ x ∈ B, H x ≠ 0 := fun x hx => g x (by
      rw [e]
      exact Finset.mem_union_right _ hx)
    have pA : ∀ x ∈ A, 0 < H x := by
      intro x hx
      rcases lt_or_gt_of_ne (gA x hx) with l | l
      · exact absurd (Finset.mem_filter.2 ⟨hx, l⟩) (by
          rw [c1]
          exact Finset.notMem_empty x)
      · exact l
    have pB : ∀ x ∈ B, H x < 0 := by
      intro x hx
      rcases lt_or_gt_of_ne (gB x hx) with l | l
      · exact l
      · exact absurd (Finset.mem_filter.2 ⟨hx, l⟩) (by
          rw [c3]
          exact Finset.notMem_empty x)
    have e1 := fl e c1 pB g
    have e2 : (S.filter fun x => H x < 0) = B := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨u, v⟩
        rw [e] at u
        rcases Finset.mem_union.1 u with u | u
        · exact absurd v (not_lt.2 (pA x u).le)
        · exact u
      · intro u
        exact ⟨by
          rw [e]
          exact Finset.mem_union_right _ u, pB x u⟩
    rw [e1, e2]
    exact rl_r 0 (c2 a' b' s e)
  | succ n ih =>
    intro A B c a b s e
    have gA : ∀ x ∈ A, H x ≠ 0 := fun x hx => g x (by
      rw [e]
      exact Finset.mem_union_left _ hx)
    have gB : ∀ x ∈ B, H x ≠ 0 := fun x hx => g x (by
      rw [e]
      exact Finset.mem_union_right _ hx)
    obtain ⟨u, uA, uH⟩ := a
    obtain ⟨v, vB, vH⟩ := b
    have m : (∃ x ∈ A, H x < 0) ∨ ∃ x ∈ B, 0 < H x := by
      by_contra q
      rw [not_or] at q
      have q1 : (A.filter fun x => H x < 0) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun x hx h => q.1 ⟨x, hx, h⟩
      have q2 : (B.filter fun x => 0 < H x) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun x hx h => q.2 ⟨x, hx, h⟩
      rw [q1, q2] at c
      simp at c
    rcases s2 s hH gA gB m with ⟨x, xA, xH, sx⟩ | ⟨x, xB, xH, sx⟩
    · have ux : u ∈ A.erase x := Finset.mem_erase.2 ⟨fun w => by
        rw [w] at uH
        linarith, uA⟩
      obtain ⟨e', r⟩ := st s e xA ⟨u, ux⟩ ⟨v, vB⟩ sx
      obtain ⟨d1, d2⟩ := cd (B := B) xA xH
      have t := ih (A.erase x) (insert x B) (by
        rw [d2]
        omega) ⟨u, ux, uH⟩ ⟨v, Finset.mem_insert_of_mem vB, vH⟩ sx e'
      exact (r.t t).w (by omega)
    · have vx : v ∈ B.erase x := Finset.mem_erase.2 ⟨fun w => by
        rw [w] at vH
        linarith, vB⟩
      obtain ⟨e', r⟩ := st (S := S) s.symm (by rw [e, Finset.union_comm]) xB ⟨v, vx⟩ ⟨u, uA⟩ sx
      obtain ⟨d1, d2⟩ := cd (A := B) (B := A) (H := fun x => -H x) xB (neg_neg_of_pos xH)
      simp only [neg_lt_zero, neg_pos] at d1 d2
      have t := ih (insert x A) (B.erase x) (by
        rw [d2]
        omega) ⟨u, Finset.mem_insert_of_mem uA, uH⟩ ⟨v, vx, vH⟩ sx.symm
        (by rw [e', Finset.union_comm])
      rw [Finset.pair_comm (B.erase x), Finset.pair_comm B] at r
      exact (r.t t).w (by omega)

end A

variable {d : ℕ}

theorem q2 {S : Finset (E d)} {P Q : Finset (Finset (E d))} (p : Cf S 2 P) (q : Cf S 2 Q) :
    Rl S 2 (S.card - 2) P Q := by
  obtain ⟨A, B, ab, eP⟩ := Finset.card_eq_two.1 p.d
  obtain ⟨C, D, cd, eQ⟩ := Finset.card_eq_two.1 q.d
  subst eP eQ
  have hA : A ∈ ({A, B} : Finset (Finset (E d))) := Finset.mem_insert_self _ _
  have hB : B ∈ ({A, B} : Finset (Finset (E d))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hC : C ∈ ({C, D} : Finset (Finset (E d))) := Finset.mem_insert_self _ _
  have hD : D ∈ ({C, D} : Finset (Finset (E d))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have sA := cf_p p hA hB ab
  have e1 : S = A ∪ B := by
    have t := p.c
    rw [Finset.biUnion_insert, Finset.singleton_biUnion] at t
    exact t.symm
  have e2 : S = C ∪ D := by
    have t := q.c
    rw [Finset.biUnion_insert, Finset.singleton_biUnion] at t
    exact t.symm
  obtain ⟨F, f1, f2, f3⟩ := sp_o (cf_p q hC hD cd)
  obtain ⟨H, h1, h2, h3, _⟩ := ij S f1
  have pC : ∀ x ∈ C, 0 < H x := fun x hx => (h2 x (cf_s q hC hx)).1 (f2 x hx)
  have pD : ∀ x ∈ D, H x < 0 := fun x hx => (h2 x (cf_s q hD hx)).2 (f3 x hx)
  have c1 : (S.filter fun x => 0 < H x) = C :=
    fl e2 (Finset.filter_eq_empty_iff.2 fun x hx => not_lt.2 (pC x hx).le) pD h3
  have c4 : (S.filter fun x => H x < 0) = D := by
    have t := fl (S := S) (A := D) (B := C) (H := fun x => -H x)
      (by rw [e2, Finset.union_comm])
      (Finset.filter_eq_empty_iff.2 fun x hx => not_lt.2 (neg_pos.2 (pD x hx)).le)
      (fun x hx => neg_neg_of_pos (pC x hx)) fun x hx => neg_ne_zero.2 (h3 x hx)
    simp only [neg_pos] at t
    exact t
  have w : ∀ A B : Finset (E d), Sp A B → S = A ∪ B → (∃ x ∈ A, 0 < H x) →
      (∃ x ∈ B, H x < 0) → Rl S 2 (S.card - 2) {A, B} {C, D} := by
    intro A B s e a b
    have t := sd h1 h3 _ A B rfl a b s e
    rw [c1, c4] at t
    have k1 := ct A (H := H) fun x hx => h3 x (by
      rw [e]
      exact Finset.mem_union_left _ hx)
    have k2 := ct B (H := H) fun x hx => h3 x (by
      rw [e]
      exact Finset.mem_union_right _ hx)
    have k3 : S.card = A.card + B.card := by
      rw [e]
      exact Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x u v => sp_d s u v)
    obtain ⟨x, xA, xH⟩ := a
    obtain ⟨y, yB, yH⟩ := b
    have k4 : 0 < (A.filter fun x => 0 < H x).card :=
      Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨xA, xH⟩⟩
    have k5 : 0 < (B.filter fun x => H x < 0).card :=
      Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨yB, yH⟩⟩
    exact t.w (by omega)
  have sg : ∀ X ∈ ({A, B} : Finset (Finset (E d))), (∃ x ∈ X, 0 < H x) ∨ ∃ x ∈ X, H x < 0 := by
    intro X hX
    obtain ⟨x, hx⟩ := p.a X hX
    rcases lt_or_gt_of_ne (h3 x (cf_s p hX hx)) with l | l
    · exact Or.inr ⟨x, hx, l⟩
    · exact Or.inl ⟨x, hx, l⟩
  have tg : ∀ Y ∈ ({C, D} : Finset (Finset (E d))), ∃ x ∈ Y, x ∈ A ∨ x ∈ B := by
    intro Y hY
    obtain ⟨x, hx⟩ := q.a Y hY
    have t := cf_s q hY hx
    rw [e1] at t
    exact ⟨x, hx, Finset.mem_union.1 t⟩
  have w1 := w A B sA e1
  have w2 := w B A sA.symm (by rw [e1, Finset.union_comm])
  rw [Finset.pair_comm B A] at w2
  obtain ⟨c, c5, c6⟩ := tg C hC
  obtain ⟨o, o5, o6⟩ := tg D hD
  have c7 := pC c c5
  have o7 := pD o o5
  rcases c6 with c6 | c6 <;> rcases o6 with o6 | o6
  · rcases sg B hB with l | l
    · exact w2 l ⟨o, o6, o7⟩
    · exact w1 ⟨c, c6, c7⟩ l
  · exact w1 ⟨c, c6, c7⟩ ⟨o, o6, o7⟩
  · exact w2 ⟨c, c6, c7⟩ ⟨o, o6, o7⟩
  · rcases sg A hA with l | l
    · exact w1 l ⟨o, o6, o7⟩
    · exact w2 ⟨c, c6, c7⟩ l

end

end PG.Fb
