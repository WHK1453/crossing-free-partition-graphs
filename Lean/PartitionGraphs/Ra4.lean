import PartitionGraphs.Ra3

namespace PG.Ra

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

def Gs (S : Finset (E d)) (k : ℕ) (p : E d) (P : Finset (Finset (E d))) : Prop :=
  ∃ (h : E d →ₗ[ℝ] ℝ) (a b : ℕ), (∀ x ∈ S, h (x - p) ≠ 0) ∧ 1 ≤ a ∧ 1 ≤ b ∧ b + a = k ∧
    Gd S p h a b P

theorem ob {S : Finset (E d)} {p : E d} (g : Gn S p) (c : 1 < S.card) : ∀ x ∈ S, x ≠ p := by
  intro x hx e
  obtain ⟨y, hy, n⟩ := Finset.exists_mem_ne c x
  apply g x hx y hy n.symm
  rw [e]
  exact left_mem_affineSpan_pair ℝ p y

theorem gc {S : Finset (E d)} {p : E d} {h h' : E d →ₗ[ℝ] ℝ} {a b : ℕ}
    {P : Finset (Finset (E d))} (z : ∀ x ∈ S, h (x - p) ≠ 0)
    (s : ∀ x ∈ S, (0 < h (x - p) → 0 < h' (x - p)) ∧ (h (x - p) < 0 → h' (x - p) < 0))
    (g : Gd S p h a b P) : Gd S p h' a b P := by
  have e1 : Nn S h' p = Nn S h p := by
    ext x
    rw [ne, ne]
    refine and_congr_right fun hx => ⟨fun l => ?_, (s x hx).2⟩
    by_contra q
    exact lt_asymm l ((s x hx).1 (lt_of_le_of_ne (not_lt.1 q) (z x hx).symm))
  have e2 : Po S h' p = Po S h p := by
    ext x
    rw [po, po]
    refine and_congr_right fun hx => ⟨fun l => ?_, (s x hx).1⟩
    by_contra q
    exact lt_asymm l ((s x hx).2 (lt_of_le_of_ne (not_lt.1 q) (z x hx)))
  obtain ⟨N, R, n, n', r, r', e⟩ := g
  exact ⟨N, R, by rw [e1]; exact n, n', by rw [e2]; exact r, r', e⟩

def L2 (h h' : E d →ₗ[ℝ] ℝ) : E d →ₗ[ℝ] E 2 := LinearMap.pi ![h, h']

def pj {r : ℕ} (i : Fin r) : E r →ₗ[ℝ] ℝ := LinearMap.proj i

theorem pl {S : Finset (E (d + 1))} {k : ℕ} {p : E (d + 1)}
    {P Q : Finset (Finset (E (d + 1)))} (t : P84) (k2 : 2 ≤ k) (ks : k < S.card) (g : Gn S p)
    (c : ∀ a, 1 ≤ a → a < k → Cn d a) (u : Gs S k p P) (v : Gs S k p Q) : Rp S k p P Q := by
  obtain ⟨h, a, b, z, a1, b1, e, u⟩ := u
  obtain ⟨f, a', b', y, a1', b1', e', v⟩ := v
  obtain ⟨f', m, q⟩ := pq S p (S.image fun x => ((x - p, 0) : E (d + 1) × ℝ)) g h f z
  have m' : ∀ x ∈ S, (0 < f (x - p) → 0 < f' (x - p)) ∧ (f (x - p) < 0 → f' (x - p) < 0) :=
    fun x hx => m _ (Finset.mem_image_of_mem (fun x => ((x - p, 0) : E (d + 1) × ℝ)) hx)
  have v' := gc y m' v
  have y' : ∀ x ∈ S, f' (x - p) ≠ 0 := fun x hx => by
    rcases lt_or_gt_of_ne (y x hx) with l | l
    · exact ((m' x hx).2 l).ne
    · exact ((m' x hx).1 l).ne'
  obtain ⟨i, G⟩ := gt (L := L2 h f') (c := pj 0) (c' := pj 1) (S := S) (p := p) q
  obtain ⟨σ, l⟩ := iv i
  obtain ⟨R, r1, r2, r3⟩ := gl (r := 1) (L := L2 h f') (c := pj 0) l z G a1 b1 (ct u).1 (ct u).2
  obtain ⟨R', r1', r2', r3'⟩ :=
    gl (r := 1) (L := L2 h f') (c := pj 1) l y' G a1' b1' (ct v').1 (ct v').2
  rw [e] at r1
  rw [e'] at r1'
  have w : Rp (S.image fun x => L2 h f' (x - p)) k 0 R R' := by
    refine ⟨r1, r1', r2, r2', ?_⟩
    refine (t k k2 _ 0 ?_ G).preconnected _ _
    rw [Finset.card_image_of_injOn fun x hx y hy e => i x hx y hy e]
    exact ks
  have w' := lr (p := p) (iv_j l) (sq l) w
  rw [iv_i l] at w'
  have s := sl g z a1 b1 (c a a1 (by omega)) (c b b1 (by omega)) u r3
  have s' := sl g y' a1' b1' (c a' a1' (by omega)) (c b' b1' (by omega)) v' r3'
  rw [e] at s
  rw [e'] at s'
  exact (s.t w').t s'.s

theorem nv {S : Finset (E d)} {k : ℕ} {p : E d} (t : P84) (k2 : 2 ≤ k) (ks : k < S.card)
    (g : Gn S p) : ∃ P, Cf S k P ∧ Rd p P := by
  obtain ⟨h, _, z⟩ := pz S p (ob g (by omega)) 0
  obtain ⟨f, _, q⟩ := pq S p ∅ g h 0 z
  obtain ⟨i, G⟩ := gt (L := L2 h f) (c := pj 0) (c' := pj 1) (S := S) (p := p) q
  obtain ⟨σ, l⟩ := iv i
  obtain ⟨⟨⟨R, r⟩, r'⟩⟩ := (t k k2 _ 0 (by
    rw [Finset.card_image_of_injOn fun x hx y hy e => i x hx y hy e]
    exact ks) G).nonempty
  have y := vr (p := p) (iv_j l) r fun A a B b n =>
    sq l A B (cf_s r a) (cf_s r b) (r' A a B b n)
  rw [iv_i l] at y
  exact ⟨_, y⟩

theorem uf {S : Finset (E (d + 1))} {k : ℕ} {p : E (d + 1)} (t : P84) (k2 : 2 ≤ k)
    (ks : k < S.card) (g : Gn S p) (c : ∀ a, 1 ≤ a → a < k → Cn d a)
    (r : ∀ P, Cf S k P → Rd p P → ∃ Q, Rp S k p P Q ∧ Gs S k p Q) : (Gp S k p).Connected := by
  obtain ⟨N, n, n'⟩ := nv t k2 ks g
  have : Nonempty {P : Vx S k | Rd p P.1} := ⟨⟨⟨N, n⟩, n'⟩⟩
  refine ⟨fun P Q => ?_⟩
  obtain ⟨P', a, a'⟩ := r P.1.1 P.1.2 P.2
  obtain ⟨Q', b, b'⟩ := r Q.1.1 Q.1.2 Q.2
  obtain ⟨_, _, _, _, w⟩ := (a.t (pl t k2 ks g c a' b')).t b.s
  exact w

theorem o1 {S A D : Finset (E d)} {p : E d} {h : E d →ₗ[ℝ] ℝ} (g : Gn S p)
    (z : ∀ x ∈ S, h (x - p) ≠ 0) (hA : A ⊆ S) (hD : D ⊆ S) (s : Sc p D A)
    (a : ∀ x ∈ A, 0 < h (x - p)) (n : ∃ x ∈ D, 0 < h (x - p)) :
    ∃ x ∈ D, 0 < h (x - p) ∧ Sc p (D.erase x) (insert x A) := by
  obtain ⟨f0, u0, v0⟩ := s
  obtain ⟨f, m, q⟩ := pq S p (S.image fun x => ((x - p, 0) : E d × ℝ)) g h f0 z
  have m' : ∀ x ∈ S, (0 < f0 (x - p) → 0 < f (x - p)) ∧ (f0 (x - p) < 0 → f (x - p) < 0) :=
    fun x hx => m _ (Finset.mem_image_of_mem (fun x => ((x - p, 0) : E d × ℝ)) hx)
  have u : ∀ x ∈ D, 0 < f (x - p) := fun x hx => (m' x (hD hx)).1 (u0 x hx)
  have v : ∀ x ∈ A, f (x - p) < 0 := fun x hx => (m' x (hA hx)).2 (v0 x hx)
  have Dn : (D.filter fun x => 0 < h (x - p)).Nonempty := by
    obtain ⟨x, hx, l⟩ := n
    exact ⟨x, Finset.mem_filter.2 ⟨hx, l⟩⟩
  obtain ⟨w, hw, mw⟩ := Finset.exists_min_image (D.filter fun x => 0 < h (x - p))
    (fun x => f (x - p) / h (x - p)) Dn
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = f (w - p) / h (w - p) := ⟨_, rfl⟩
  have tp : 0 < t := by
    rw [ht]
    exact div_pos (u w hw'.1) hw'.2
  have tw : t * h (w - p) = f (w - p) := by
    rw [ht]
    exact div_mul_cancel₀ _ hw'.2.ne'
  obtain ⟨e, e0, k⟩ := pr S (fun x => f (x - p) - t * h (x - p)) fun x => -h (x - p)
  have k' := k e e0 le_rfl
  have F : ∀ x, (f - (t + e) • h) (x - p) = f (x - p) - t * h (x - p) + e * -h (x - p) := by
    intro x
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨w, hw'.1, hw'.2, f - (t + e) • h, fun x hx => ?_, fun x hx => ?_⟩
  · have hx' := Finset.mem_erase.1 hx
    rw [F]
    apply (k' x (hD hx'.2)).1
    have fx := u x hx'.2
    rcases lt_or_gt_of_ne (z x (hD hx'.2)) with l | l
    · have := mul_neg_of_pos_of_neg tp l
      linarith
    · have r : t ≤ f (x - p) / h (x - p) := by
        rw [ht]
        exact mw x (Finset.mem_filter.2 ⟨hx'.2, l⟩)
      rw [le_div_iff₀ l] at r
      refine lt_of_le_of_ne (by linarith) fun r' => ?_
      apply q x (hD hx'.2) w (hD hw'.1) hx'.1
      have r2 : f (x - p) = t * h (x - p) := by linarith
      rw [← tw, r2]
      ring
  · rw [F]
    rcases Finset.mem_insert.1 hx with r | r
    · rw [r, tw]
      have := mul_pos e0 hw'.2
      linarith
    · apply (k' x (hA r)).2
      have := mul_pos tp (a x r)
      have := v x r
      linarith

theorem Sc.p {p : E d} {A B : Finset (E d)} (h : Sc p A B) : Sp A B := hb h.d

theorem ww {S : Finset (E d)} {k : ℕ} {p : E d} {h : E d →ₗ[ℝ] ℝ} (g : Gn S p)
    (z : ∀ x ∈ S, h (x - p) ≠ 0) : ∀ (n : ℕ) (P : Finset (Finset (E d))) (A D : Finset (E d)),
    (D.filter fun x => 0 < h (x - p)).card = n → Cf S k P → Rd p P → A ∈ P → D ∈ P → D ≠ A →
    (∀ x ∈ A, 0 < h (x - p)) → (∃ x ∈ D, h (x - p) < 0) →
    (∀ C ∈ P, C ≠ A → C ≠ D → ∀ x ∈ C, h (x - p) < 0) →
    ∃ Q, Rp S k p P Q ∧ Gs S k p Q := by
  intro n
  induction n with
  | zero =>
    intro P A D e c r hA hD n a _ q
    have f : ∀ x ∈ D, h (x - p) < 0 := by
      intro x hx
      rcases lt_or_gt_of_ne (z x (cf_s c hD hx)) with l | l
      · exact l
      · have m : x ∈ D.filter fun x => 0 < h (x - p) := Finset.mem_filter.2 ⟨hx, l⟩
        rw [Finset.card_eq_zero.1 e] at m
        exact absurd m (Finset.notMem_empty x)
    refine ⟨P, rp_r c r, ?_⟩
    obtain ⟨a', b', u⟩ := pu c r (fun C hC => by
      by_cases y : C = A
      · rw [y]
        exact Or.inl a
      · by_cases y' : C = D
        · rw [y']
          exact Or.inr f
        · exact Or.inr (q C hC y y')) ⟨A, hA, a⟩ ⟨D, hD, f⟩
    exact ⟨h, a', b', z, u⟩
  | succ n ih =>
    intro P A D e c r hA hD g' a v q
    obtain ⟨x, xD, xh, s⟩ := o1 g z (cf_s c hA) (cf_s c hD) (r D hD A hA g') a (by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (D.filter fun x => 0 < h (x - p)).card)
      exact ⟨x, Finset.mem_filter.1 hx⟩)
    obtain ⟨R, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ds c hD hA g'
    have RP : ∀ C ∈ R, C ∈ P ∧ C ≠ A ∧ C ≠ D := fun C hC => by
      refine ⟨?_, fun e => r3 (by rw [← e]; exact hC), fun e => r2 (by rw [← e]; exact hC)⟩
      rw [r1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC)
    have Rn : ∀ C ∈ R, ∀ x ∈ C, h (x - p) < 0 := fun C hC =>
      q C (RP C hC).1 (RP C hC).2.1 (RP C hC).2.2
    have a' : ∀ y ∈ insert x A, 0 < h (y - p) := by
      intro y hy
      rcases Finset.mem_insert.1 hy with u | u
      · rw [u]
        exact xh
      · exact a y u
    have xA : x ∉ A := fun m => g' (cf_q c hD hA xD m)
    obtain ⟨w, wD, wh⟩ := v
    have wx : w ≠ x := fun e => by
      rw [e] at wh
      exact lt_asymm wh xh
    have wE : w ∈ D.erase x := Finset.mem_erase.2 ⟨wx, wD⟩
    have t1 : ∀ C ∈ R, Sc p C (D.erase x) := fun C hC =>
      Sc.m (r C (RP C hC).1 D hD (RP C hC).2.2) (Finset.Subset.refl _) (Finset.erase_subset _ _)
    have t2 : ∀ C ∈ R, Sc p C (insert x A) := fun C hC => Sc.s ⟨h, a', Rn C hC⟩
    have s' : S = D.erase x ∪ (insert x A ∪ R.biUnion id) := by
      rw [r9]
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
          exact Or.inl xD
        · exact Or.inr (Or.inl u)
        · exact Or.inr (Or.inr u)
    have c' : Cf S k (insert (D.erase x) (insert (insert x A) R)) :=
      mk2 ⟨w, wE⟩ (Finset.insert_nonempty x A) s.p r5 (fun C hC => (t1 C hC).p)
        (fun C hC => (t2 C hC).p) r8 s' r4
    have r' : Rd p (insert (D.erase x) (insert (insert x A) R)) := by
      intro X hX Y hY m
      rcases Finset.mem_insert.1 hX with u | u
      · rcases Finset.mem_insert.1 hY with v | v
        · exact absurd (u.trans v.symm) m
        · rcases Finset.mem_insert.1 v with v | v
          · rw [u, v]
            exact s
          · rw [u]
            exact (t1 Y v).s
      · rcases Finset.mem_insert.1 u with u | u
        · rcases Finset.mem_insert.1 hY with v | v
          · rw [u, v]
            exact s.s
          · rcases Finset.mem_insert.1 v with v | v
            · exact absurd (u.trans v.symm) m
            · rw [u]
              exact (t2 Y v).s
        · rcases Finset.mem_insert.1 hY with v | v
          · rw [v]
            exact t1 X u
          · rcases Finset.mem_insert.1 v with v | v
            · rw [v]
              exact t2 X u
            · exact r X (RP X u).1 Y (RP Y v).1 m
    have mv : Mv P (insert (D.erase x) (insert (insert x A) R)) :=
      ⟨R, D.erase x, A, x, Finset.notMem_erase x D, xA, by rw [Finset.insert_erase xD, r1], rfl⟩
    have e' : ((D.erase x).filter fun y => 0 < h (y - p)).card = n := by
      have o : x ∈ D.filter fun y => 0 < h (y - p) := Finset.mem_filter.2 ⟨xD, xh⟩
      have v := Finset.card_erase_of_mem o
      rw [Finset.filter_erase]
      omega
    obtain ⟨Q, y, y'⟩ := ih _ (insert x A) (D.erase x) e' c' r'
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
      (fun e => Finset.notMem_erase x D (by rw [e]; exact Finset.mem_insert_self _ _)) a'
      ⟨w, wE, wh⟩ (fun C hC n1 n2 => by
        rcases Finset.mem_insert.1 hC with u | u
        · exact absurd u n2
        · rcases Finset.mem_insert.1 u with u | u
          · exact absurd u n1
          · exact Rn C u)
    exact ⟨Q, (rp_m c c' r r' mv).t y, y'⟩

theorem wt {S : Finset (E d)} {k : ℕ} {p : E d} {h : E d →ₗ[ℝ] ℝ} (g : Gn S p)
    (z : ∀ x ∈ S, h (x - p) ≠ 0) {P : Finset (Finset (E d))} {A D : Finset (E d)}
    (c : Cf S k P) (r : Rd p P) (hA : A ∈ P) (hD : D ∈ P) (a : ∀ x ∈ A, 0 < h (x - p))
    (n : ∃ C ∈ P, ∀ x ∈ C, h (x - p) < 0)
    (q : ∀ C ∈ P, C ≠ A → C ≠ D → ∀ x ∈ C, h (x - p) < 0) :
    ∃ Q, Rp S k p P Q ∧ Gs S k p Q := by
  by_cases v : ∃ x ∈ D, h (x - p) < 0
  · refine ww g z _ P A D rfl c r hA hD (fun e => ?_) a v q
    obtain ⟨x, hx, l⟩ := v
    rw [e] at hx
    exact lt_asymm l (a x hx)
  · refine ⟨P, rp_r c r, ?_⟩
    obtain ⟨a', b', u⟩ := pu c r (fun C hC => by
      by_cases y : C = A
      · rw [y]
        exact Or.inl a
      · by_cases y' : C = D
        · refine Or.inl fun x hx => ?_
          rcases lt_or_gt_of_ne (z x (cf_s c hC hx)) with l | l
          · rw [y'] at hx
            exact absurd ⟨x, hx, l⟩ v
          · exact l
        · exact Or.inr (q C hC y y')) ⟨A, hA, a⟩ n
    exact ⟨h, a', b', z, u⟩

end

end PG.Ra
