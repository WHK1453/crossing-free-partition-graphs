import PartitionGraphs.Basic

namespace PG

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Ae (F : V → ℝ) : Prop := ∃ (f : V →ₗ[ℝ] ℝ) (r : ℝ), ∀ x, F x = f x - r

theorem ae_e {F H : V → ℝ} (h : Ae F) (e : ∀ x, H x = F x) : Ae H := by
  obtain ⟨f, r, a⟩ := h
  exact ⟨f, r, fun x => (e x).trans (a x)⟩

theorem ae_c {F H : V → ℝ} (a b c : ℝ) (h : Ae F) (h' : Ae H) :
    Ae fun x => a * F x + b * H x + c := by
  obtain ⟨f, r, u⟩ := h
  obtain ⟨g, s, v⟩ := h'
  refine ⟨a • f + b • g, a * r + b * s - c, fun x => ?_⟩
  show a * F x + b * H x + c = _
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    u x, v x]
  ring

theorem ae_n {F : V → ℝ} (h : Ae F) : Ae fun x => -F x :=
  ae_e (ae_c (-1) 0 0 h h) fun x => by ring

theorem sp_o {A B : Finset V} (h : Sp A B) :
    ∃ F : V → ℝ, Ae F ∧ (∀ x ∈ A, 0 < F x) ∧ ∀ x ∈ B, F x < 0 := by
  obtain ⟨f, r, a, b⟩ := h
  refine ⟨fun x => r - f x, ⟨-f, -r, fun x => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · show r - f x = _
    rw [LinearMap.neg_apply]
    ring
  · have t := a x hx
    show 0 < r - f x
    linarith
  · have t := b x hx
    show r - f x < 0
    linarith

theorem sp_i {A B : Finset V} (F : V → ℝ) (h : Ae F) (a : ∀ x ∈ A, 0 < F x)
    (b : ∀ x ∈ B, F x < 0) : Sp A B := by
  obtain ⟨f, r, e⟩ := h
  refine ⟨-f, -r, fun x hx => ?_, fun x hx => ?_⟩
  · have t := a x hx
    rw [e x] at t
    rw [LinearMap.neg_apply]
    linarith
  · have t := b x hx
    rw [e x] at t
    rw [LinearMap.neg_apply]
    linarith

theorem sp_m {A B A' B' : Finset V} (h : Sp A B) (a : A' ⊆ A) (b : B' ⊆ B) : Sp A' B' := by
  obtain ⟨f, r, u, v⟩ := h
  exact ⟨f, r, fun x hx => u x (a hx), fun x hx => v x (b hx)⟩

theorem sp_d {A B : Finset V} (h : Sp A B) {x : V} (a : x ∈ A) (b : x ∈ B) : False := by
  obtain ⟨f, r, u, v⟩ := h
  exact lt_asymm (u x a) (v x b)

theorem sp_n {A B : Finset V} (h : Sp A B) (a : A.Nonempty) : A ≠ B := by
  intro e
  obtain ⟨x, hx⟩ := a
  exact sp_d h hx (by rw [← e]; exact hx)

variable [DecidableEq V]

theorem pr (S : Finset V) (F J : V → ℝ) : ∃ e : ℝ, 0 < e ∧ ∀ t, 0 < t → t ≤ e → ∀ x ∈ S,
    (0 < F x → 0 < F x + t * J x) ∧ (F x < 0 → F x + t * J x < 0) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun t _ _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert y S _ ih =>
    obtain ⟨e, h, k⟩ := ih
    by_cases z : F y = 0
    · refine ⟨e, h, fun t a b x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with g | g
      · rw [g, z]
        exact ⟨fun l => absurd l (lt_irrefl _), fun l => absurd l (lt_irrefl _)⟩
      · exact k t a b x g
    · have p : 0 < 1 + |J y| := by
        have := abs_nonneg (J y)
        linarith
      have q : 0 < |F y| / (1 + |J y|) := div_pos (abs_pos.2 z) p
      refine ⟨min e (|F y| / (1 + |J y|)), lt_min h q, fun t a b x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with g | g
      · rw [g]
        have u : t * (1 + |J y|) ≤ |F y| := (le_div_iff₀ p).1 (b.trans (min_le_right _ _))
        have u' : t * |J y| + t ≤ |F y| := by
          have r : t * (1 + |J y|) = t * |J y| + t := by ring
          linarith
        have v : |t * J y| = t * |J y| := by rw [abs_mul, abs_of_pos a]
        have w1 := neg_abs_le (t * J y)
        have w2 := le_abs_self (t * J y)
        constructor
        · intro l
          rw [abs_of_pos l] at u'
          linarith
        · intro l
          rw [abs_of_neg l] at u'
          linarith
      · exact k t a (b.trans (min_le_left _ _)) x g

theorem ij (S : Finset V) {F : V → ℝ} (h : Ae F) : ∃ H : V → ℝ, Ae H ∧
    (∀ x ∈ S, (0 < F x → 0 < H x) ∧ (F x < 0 → H x < 0)) ∧ (∀ x ∈ S, H x ≠ 0) ∧
    ∀ x ∈ S, ∀ y ∈ S, H x = H y → x = y := by
  obtain ⟨f, fj⟩ := fi S
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x ∈ S, 0 < f x + c := by
    refine ⟨1 + ∑ y ∈ S, |f y|, fun x hx => ?_⟩
    have a : |f x| ≤ ∑ y ∈ S, |f y| :=
      Finset.single_le_sum (f := fun y => |f y|) (fun y _ => abs_nonneg (f y)) hx
    have b := neg_abs_le (f x)
    linarith
  obtain ⟨e, e0, k⟩ := pr S F fun x => f x + c
  let B : Finset ℝ := (S ×ˢ S).image fun i => (F i.2 - F i.1) / (f i.1 - f i.2)
  obtain ⟨t, ht, tB'⟩ := ((Set.Ioo_infinite e0).sdiff B.finite_toSet).nonempty
  have tB : t ∉ B := fun h => tB' (Finset.mem_coe.2 h)
  have k' := k t ht.1 ht.2.le
  refine ⟨fun x => F x + t * (f x + c), ?_, k', fun x hx => ?_, fun x hx y hy q => ?_⟩
  · have a : Ae fun x => f x := ⟨f, 0, fun x => (sub_zero (f x)).symm⟩
    exact ae_e (ae_c 1 t (t * c) h a) fun x => by ring
  · show F x + t * (f x + c) ≠ 0
    rcases lt_trichotomy (F x) 0 with l | l | l
    · exact ((k' x hx).2 l).ne
    · rw [l, zero_add]
      exact (mul_pos ht.1 (hc x hx)).ne'
    · exact ((k' x hx).1 l).ne'
  · by_contra n
    have q' : F x + t * (f x + c) = F y + t * (f y + c) := q
    have m : f x - f y ≠ 0 := fun z => n (fj x hx y hy (sub_eq_zero.1 z))
    apply tB
    refine Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩
    show (F y - F x) / (f x - f y) = t
    rw [div_eq_iff m]
    linarith

theorem s1 {A B : Finset V} {F H : V → ℝ} (hF : Ae F) (hH : Ae H) (a : ∀ x ∈ A, 0 < F x)
    (b : ∀ x ∈ B, F x < 0) (b' : ∀ x ∈ B, H x < 0) (g : ∀ x ∈ A, H x ≠ 0)
    (n : ∃ x ∈ A, H x < 0) : ∃ x ∈ A, H x < 0 ∧ Sp (A.erase x) (insert x B) := by
  obtain ⟨f, hf, s, _, i⟩ := ij (A ∪ B) hF
  have a1 : ∀ x ∈ A, 0 < f x := fun x hx => (s x (Finset.mem_union_left _ hx)).1 (a x hx)
  have b1 : ∀ x ∈ B, f x < 0 := fun x hx => (s x (Finset.mem_union_right _ hx)).2 (b x hx)
  have Dn : (A.filter fun x => H x < 0).Nonempty := by
    obtain ⟨x, hx, h⟩ := n
    exact ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩
  obtain ⟨z, hz, mz⟩ := Finset.exists_min_image (A.filter fun x => H x < 0)
    (fun x => f x / (-H x)) Dn
  have hz' := Finset.mem_filter.1 hz
  have zn : 0 < -H z := by linarith [hz'.2]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = f z / (-H z) := ⟨_, rfl⟩
  have tp : 0 < t := by
    rw [ht]
    exact div_pos (a1 z hz'.1) zn
  have h1 : ∀ y ∈ A, H y < 0 → 0 ≤ f y + t * H y := by
    intro y hy l
    have v : 0 < -H y := by linarith
    have u : f z / (-H z) ≤ f y / (-H y) := mz y (Finset.mem_filter.2 ⟨hy, l⟩)
    rw [← ht, le_div_iff₀ v] at u
    have w : t * (-H y) = -(t * H y) := by ring
    linarith
  have hzz : f z + t * H z = 0 := by
    have u : t * (-H z) = f z := by
      rw [ht]
      exact div_mul_cancel₀ _ zn.ne'
    have w : t * (-H z) = -(t * H z) := by ring
    linarith
  obtain ⟨x, hx, mx⟩ := Finset.exists_min_image
    ((A.filter fun x => H x < 0).filter fun x => f x + t * H x = 0) f
    ⟨z, Finset.mem_filter.2 ⟨hz, hzz⟩⟩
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
    · have u1 := mul_neg_of_pos_of_neg tp (b' y h)
      have u2 : f y + t * H y < 0 := by linarith [b1 y h]
      exact (k2 y (Finset.mem_union_right _ h)).2
        ((k1 y (Finset.mem_union_right _ h)).2 u2)

theorem mk2 {S A B : Finset V} {R : Finset (Finset V)} {k : ℕ} (a : A.Nonempty)
    (b : B.Nonempty) (ab : Sp A B) (r : ∀ C ∈ R, C.Nonempty) (ra : ∀ C ∈ R, Sp C A)
    (rb : ∀ C ∈ R, Sp C B) (rr : ∀ C ∈ R, ∀ D ∈ R, C ≠ D → Sp C D)
    (s : S = A ∪ (B ∪ R.biUnion id)) (c : k = R.card + 2) :
    Cf S k (insert A (insert B R)) := by
  have nB : B ∉ R := fun h => sp_n (rb B h) b rfl
  have nA : A ∉ insert B R := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact sp_n ab a h
    · exact sp_n (ra A h) a rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.1 hX with h | h
    · rw [h]
      exact a
    · rcases Finset.mem_insert.1 h with h | h
      · rw [h]
        exact b
      · exact r X h
  · intro X hX Y hY n
    rcases Finset.mem_insert.1 hX with h | h
    · rcases Finset.mem_insert.1 hY with g | g
      · exact absurd (h.trans g.symm) n
      · rcases Finset.mem_insert.1 g with g | g
        · rw [h, g]
          exact ab.dj
        · rw [h]
          exact (ra Y g).symm.dj
    · rcases Finset.mem_insert.1 h with h | h
      · rcases Finset.mem_insert.1 hY with g | g
        · rw [h, g]
          exact ab.symm.dj
        · rcases Finset.mem_insert.1 g with g | g
          · exact absurd (h.trans g.symm) n
          · rw [h]
            exact (rb Y g).symm.dj
      · rcases Finset.mem_insert.1 hY with g | g
        · rw [g]
          exact (ra X h).dj
        · rcases Finset.mem_insert.1 g with g | g
          · rw [g]
            exact (rb X h).dj
          · exact (rr X h Y g n).dj
  · rw [s, Finset.biUnion_insert, Finset.biUnion_insert] <;> rfl
  · rw [Finset.card_insert_of_notMem nA, Finset.card_insert_of_notMem nB, c]

def Rb (S : Finset V) (k : ℕ) (P Q : Finset (Finset V)) : Prop :=
  ∃ (p : Cf S k P) (q : Cf S k Q), (G S k).Reachable ⟨P, p⟩ ⟨Q, q⟩

theorem rb_r {S : Finset V} {k : ℕ} {P : Finset (Finset V)} (p : Cf S k P) : Rb S k P P :=
  ⟨p, p, SimpleGraph.Reachable.refl _⟩

theorem Rb.t {S : Finset V} {k : ℕ} {P Q R : Finset (Finset V)} (h : Rb S k P Q)
    (h' : Rb S k Q R) : Rb S k P R := by
  obtain ⟨p, q, a⟩ := h
  obtain ⟨q', r, b⟩ := h'
  exact ⟨p, r, a.trans b⟩

theorem Rb.s {S : Finset V} {k : ℕ} {P Q : Finset (Finset V)} (h : Rb S k P Q) :
    Rb S k Q P := by
  obtain ⟨p, q, a⟩ := h
  exact ⟨q, p, a.symm⟩

theorem rb_m {S : Finset V} {k : ℕ} {P Q : Finset (Finset V)} (p : Cf S k P) (q : Cf S k Q)
    (m : Mv P Q) : Rb S k P Q := by
  by_cases e : P = Q
  · subst e
    exact rb_r p
  · have a : (G S k).Adj ⟨P, p⟩ ⟨Q, q⟩ := ⟨e, m⟩
    exact ⟨p, q, a.reachable⟩

theorem sw {S : Finset V} {R : Finset (Finset V)} {k : ℕ} {H : V → ℝ} (hH : Ae H)
    (r : ∀ C ∈ R, C.Nonempty) (rr : ∀ C ∈ R, ∀ D ∈ R, C ≠ D → Sp C D)
    (c : k = R.card + 2) : ∀ (n : ℕ) (A B : Finset V),
    (A.filter fun x => H x < 0).card = n → B.Nonempty → (∀ x ∈ B, H x < 0) →
    (∀ x ∈ A, H x ≠ 0) → (∃ x ∈ A, 0 < H x) → Sp A B → (∀ C ∈ R, Sp C A) →
    (∀ C ∈ R, Sp C (B ∪ A.filter fun x => H x < 0)) → S = A ∪ (B ∪ R.biUnion id) →
    Rb S k (insert A (insert B R))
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
    exact rb_r (mk2 ⟨x, hx⟩ b ab r ra rb rr s c)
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
    exact (rb_m c1 c2 mv).t st

theorem pi {S A B : Finset V} {R : Finset (Finset V)} {k : ℕ} {H : V → ℝ} {p : V}
    (hH : Ae H) (hp : 0 < H p) (pA : p ∈ A) (hA : ∀ x ∈ A, x ≠ p → H x < 0)
    (b : B.Nonempty) (hB : ∀ x ∈ B, H x < 0) (ab : Sp A B) (r : ∀ C ∈ R, C.Nonempty)
    (rr : ∀ C ∈ R, ∀ D ∈ R, C ≠ D → Sp C D) (ru : ∀ C ∈ R, Sp C (B ∪ A))
    (s : S = A ∪ (B ∪ R.biUnion id)) (c : k = R.card + 2) :
    ∃ Q, Rb S k (insert A (insert B R)) Q ∧ {p} ∈ Q := by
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
  have t := sw hH r rr c (A.filter fun x => H x < 0).card A B rfl b hB g ⟨p, pA, hp⟩ ab
    (fun C hC => sp_m (ru C hC) (Finset.Subset.refl _) Finset.subset_union_right)
    (fun C hC => sp_m (ru C hC) (Finset.Subset.refl _)
      (Finset.union_subset_union (Finset.Subset.refl _) (Finset.filter_subset _ _))) s
  rw [e] at t
  exact ⟨_, t, Finset.mem_insert_self _ _⟩

theorem cf_s {S : Finset V} {k : ℕ} {P : Finset (Finset V)} (c : Cf S k P) {A : Finset V}
    (h : A ∈ P) : A ⊆ S := by
  intro x hx
  rw [← c.c]
  exact Finset.mem_biUnion.2 ⟨A, h, hx⟩

theorem cf_x {S : Finset V} {k : ℕ} {P : Finset (Finset V)} (c : Cf S k P) {x : V}
    (h : x ∈ S) : ∃ A ∈ P, x ∈ A := by
  rw [← c.c] at h
  exact Finset.mem_biUnion.1 h

theorem cf_q {S : Finset V} {k : ℕ} {P : Finset (Finset V)} (c : Cf S k P) {A B : Finset V}
    (a : A ∈ P) (b : B ∈ P) {x : V} (h : x ∈ A) (h' : x ∈ B) : A = B := by
  by_contra n
  exact Set.disjoint_left.1 (c.b A a B b n) (hu_sub h) (hu_sub h')

theorem cf_c {S : Finset V} {k : ℕ} {P : Finset (Finset V)} (c : Cf S k P) : k ≤ S.card := by
  have pd : ((P : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    intro A a B b n
    show Disjoint A B
    exact Finset.disjoint_left.2 fun x u v => n (cf_q c (Finset.mem_coe.1 a) (Finset.mem_coe.1 b) u v)
  rw [← c.c, Finset.card_biUnion pd, ← c.d]
  calc P.card = ∑ _A ∈ P, 1 := by simp
    _ ≤ ∑ A ∈ P, (id A).card := Finset.sum_le_sum fun A a => Finset.card_pos.2 (c.a A a)

theorem cf_j {S T : Finset V} {k r : ℕ} {P R : Finset (Finset V)} {H : V → ℝ} (hH : Ae H)
    (hS : ∀ x ∈ S, H x < 0) (hT : ∀ x ∈ T, 0 < H x) (p : Cf S k P) (q : Cf T r R) :
    Cf (S ∪ T) (k + r) (P ∪ R) := by
  have x : ∀ A ∈ P, ∀ B ∈ R, Sp B A := fun A a B b =>
    sp_i H hH (fun x hx => hT x (cf_s q b hx)) fun x hx => hS x (cf_s p a hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A a
    rcases Finset.mem_union.1 a with a | a
    · exact p.a A a
    · exact q.a A a
  · intro A a B b n
    rcases Finset.mem_union.1 a with a | a
    · rcases Finset.mem_union.1 b with b | b
      · exact p.b A a B b n
      · exact (x A a B b).symm.dj
    · rcases Finset.mem_union.1 b with b | b
      · exact (x B b A a).dj
      · exact q.b A a B b n
  · rw [Finset.union_biUnion, p.c, q.c]
  · have d : Disjoint P R := Finset.disjoint_left.2 fun A a b => sp_n (x A a A b) (q.a A b) rfl
    rw [Finset.card_union_of_disjoint d, p.d, q.d]

theorem jn {S T : Finset V} {k r : ℕ} {P Q R : Finset (Finset V)} {H : V → ℝ} (hH : Ae H)
    (hS : ∀ x ∈ S, H x < 0) (hT : ∀ x ∈ T, 0 < H x) (q : Cf T r R) (h : Rb S k P Q) :
    Rb (S ∪ T) (k + r) (P ∪ R) (Q ∪ R) := by
  have a : ∀ u v : Vx S k, (G S k).Walk u v → Rb (S ∪ T) (k + r) (u.1 ∪ R) (v.1 ∪ R) := by
    intro u v w
    induction w with
    | @nil u => exact rb_r (cf_j hH hS hT u.2 q)
    | @cons u v z b _ ih =>
      obtain ⟨_, R0, A, B, x, m, n, e, e'⟩ := b
      refine Rb.t (rb_m (cf_j hH hS hT u.2 q)
        (cf_j hH hS hT v.2 q) ⟨R0 ∪ R, A, B, x, m, n, ?_, ?_⟩) ih
      · rw [e, Finset.insert_union, Finset.insert_union]
      · rw [e', Finset.insert_union, Finset.insert_union]
  obtain ⟨p, p', ⟨w⟩⟩ := h
  exact a ⟨P, p⟩ ⟨Q, p'⟩ w

def Ep (S : Finset V) (p : V) : Prop :=
  p ∈ S ∧ ∃ H : V → ℝ, Ae H ∧ 0 < H p ∧ ∀ y ∈ S, y ≠ p → H y < 0

theorem mn {S : Finset V} {F : V → ℝ} (h : Ae F) {p : V} (hp : p ∈ S)
    (m : ∀ y ∈ S, F p ≤ F y) (i : ∀ y ∈ S, F p = F y → p = y) : Ep S p := by
  obtain ⟨e, e0, k⟩ := pr S (fun y => F p - F y) fun _ => 1
  refine ⟨hp, fun y => F p - F y + e * 1, ?_, ?_, fun y hy n => ?_⟩
  · exact ae_e (ae_c (-1) 0 (F p + e) h h) fun x => by ring
  · show 0 < F p - F p + e * 1
    linarith
  · refine (k e e0 le_rfl y hy).2 ?_
    show F p - F y < 0
    have t := lt_of_le_of_ne (m y hy) fun q => n (i y hy q).symm
    linarith

theorem ex_p {S : Finset V} (h : S.Nonempty) : ∃ p, Ep S p := by
  obtain ⟨f, i⟩ := fi S
  obtain ⟨p, hp, m⟩ := Finset.exists_min_image S f h
  exact ⟨p, mn ⟨f, 0, fun x => (sub_zero (f x)).symm⟩ hp m fun y hy q => i p hp y hy q⟩

theorem ep_m {S T : Finset V} {p : V} (h : Ep S p) (t : T ⊆ S) (hp : p ∈ T) : Ep T p := by
  obtain ⟨_, H, a, b, c⟩ := h
  exact ⟨hp, H, a, b, fun y hy n => c y (t hy) n⟩

theorem one (T : Finset V) (h : T.Nonempty) : Cf T 1 {T} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A a
    rw [Finset.mem_singleton.1 a]
    exact h
  · intro A a B b n
    exact absurd ((Finset.mem_singleton.1 a).trans (Finset.mem_singleton.1 b).symm) n
  · simp
  · simp

theorem er_u {T : Type*} [DecidableEq T] {S : Finset T} {p : T} (h : p ∈ S) : S.erase p ∪ {p} = S := by
  rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase h]

theorem jp {S : Finset V} {k : ℕ} {p : V} (h : Ep S p) {P Q : Finset (Finset V)}
    (r : Rb (S.erase p) k P Q) : Rb S (k + 1) (P ∪ {{p}}) (Q ∪ {{p}}) := by
  obtain ⟨hp, H, a, b, c⟩ := h
  have t := jn a (fun x hx => c x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
    (fun x hx => by
      rw [Finset.mem_singleton.1 hx]
      exact b) (one {p} (Finset.singleton_nonempty p)) r
  rw [er_u hp] at t
  exact t

theorem rm {S : Finset V} {k : ℕ} {P : Finset (Finset V)} {p : V} (c : Cf S (k + 1) P)
    (h : {p} ∈ P) : Cf (S.erase p) k (P.erase {p}) := by
  refine ⟨fun A a => c.a A (Finset.mem_of_mem_erase a), fun A a B b n =>
    c.b A (Finset.mem_of_mem_erase a) B (Finset.mem_of_mem_erase b) n, ?_, ?_⟩
  · ext y
    rw [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨A, a, hy⟩
      have hy' : y ∈ A := hy
      have a' := Finset.mem_erase.1 a
      refine ⟨fun e => a'.1 ?_, cf_s c a'.2 hy'⟩
      rw [e] at hy'
      exact cf_q c a'.2 h hy' (Finset.mem_singleton_self p)
    · rintro ⟨n, hy⟩
      obtain ⟨A, a, hA⟩ := cf_x c hy
      refine ⟨A, Finset.mem_erase.2 ⟨fun e => n ?_, a⟩, hA⟩
      rw [e] at hA
      exact Finset.mem_singleton.1 hA
  · have u := Finset.card_erase_of_mem h
    have v := c.d
    omega

end A

end

end PG
