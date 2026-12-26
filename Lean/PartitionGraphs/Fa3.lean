import PartitionGraphs.Fa2

namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

abbrev Dq (i j k l : Fin 4) : Prop := i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

theorem dq4 : ∀ i j k l : Fin 4, Dq i j k l → ∀ m, m ≠ i → m ≠ j → m = k ∨ m = l := by
  decide

theorem nn {f p0 p1 p2 p3 q0 q1 q2 q3 F g0 g1 g2 g3 G : ℝ} (hf : 0 ≤ f) (h0 : 0 ≤ p0)
    (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (h3 : 0 ≤ p3) (k0 : 0 ≤ q0) (k1 : 0 ≤ q1) (k2 : 0 ≤ q2)
    (k3 : 0 ≤ q3) (z2 : p2 * q2 = 0) (z3 : p3 * q3 = 0) (hF : 0 < F) (a0 : 0 < g0)
    (a1 : 0 < g1) (hG : G < 0) (u : G = p0 * g0 + p1 * g1 + p2 * g2 + p3 * g3)
    (v : f * F + (q0 * g0 + q1 * g1 + q2 * g2 + q3 * g3) = G) : g2 < 0 ∧ g3 < 0 := by
  have b0 := mul_nonneg h0 a0.le
  have b1 := mul_nonneg h1 a1.le
  have c0 := mul_nonneg k0 a0.le
  have c1 := mul_nonneg k1 a1.le
  have cf := mul_nonneg hf hF.le
  constructor
  · by_contra n
    have n' := not_lt.1 n
    have b2 := mul_nonneg h2 n'
    have c2 := mul_nonneg k2 n'
    have w : p3 * g3 < 0 := by linarith
    have p3n : p3 ≠ 0 := fun r => by
      rw [r, zero_mul] at w
      exact lt_irrefl _ w
    have q3z : q3 = 0 := (mul_eq_zero.1 z3).resolve_left p3n
    rw [q3z, zero_mul] at v
    linarith
  · by_contra n
    have n' := not_lt.1 n
    have b2 := mul_nonneg h3 n'
    have c2 := mul_nonneg k3 n'
    have w : p2 * g2 < 0 := by linarith
    have p3n : p2 ≠ 0 := fun r => by
      rw [r, zero_mul] at w
      exact lt_irrefl _ w
    have q3z : q2 = 0 := (mul_eq_zero.1 z2).resolve_left p3n
    rw [q3z, zero_mul] at v
    linarith

section A

variable {V W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℝ W]

structure Hs (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (L : Fin 4 → Fin 4 → W) (c : V → Fin 4) :
    Prop where
  a : An L
  s : Sj S c
  t : ∃ T : W →ₗ[ℝ] W, Re e S (fun a b => T (L a b)) c

variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {L : Fin 4 → Fin 4 → W} {c : V → Fin 4}
  {i j k l : Fin 4}

theorem ant {M : Fin 4 → Fin 4 → W} (h : An M) (T : W →ₗ[ℝ] W) : An fun a b => T (M a b) :=
  fun i j n => by
    show T (M j i) = -T (M i j)
    rw [h i j n, map_neg]

theorem Hs.o (h : Hs e S L c) : Ok e S c := by
  obtain ⟨T, r⟩ := h.t
  exact ⟨h.s, _, ant h.a T, r⟩

theorem wn (h1 : H1 e S) (s : Sj S c) : ∃ w : W, ∀ x ∈ S, e w x ≠ 0 := by
  have := Module.Dual.exists_forall_ne_zero_of_forall_exists (K := ℝ) (M := W)
    (fun i : S => (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) (i : V)).comp e) (by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy, n⟩ : ∃ y ∈ S, x ≠ y := by
        obtain ⟨y, hy, u⟩ := s 0
        obtain ⟨z, hz, v⟩ := s 1
        by_cases q : x = y
        · refine ⟨z, hz, fun r => ?_⟩
          rw [← q, r, v] at u
          exact absurd u (by decide)
        · exact ⟨y, hy, q⟩
      obtain ⟨H, u, _⟩ := h1 x hx y hy n
      exact ⟨H, u⟩)
  obtain ⟨w, k⟩ := this
  exact ⟨w, fun x hx => k ⟨x, hx⟩⟩

theorem rp (h1 : H1 e S) (h : Hs e S L c) (d : Dq i j k l)
    {f p0 p1 p2 p3 q0 q1 q2 q3 : ℝ} {U : W} (hf : 0 ≤ f) (hp : 0 ≤ p0 ∧ 0 ≤ p1 ∧ 0 ≤ p2 ∧ 0 ≤ p3)
    (hq : 0 ≤ q0 ∧ 0 ≤ q1 ∧ 0 ≤ q2 ∧ 0 ≤ q3)
    (z : p0 * q0 = 0 ∧ p1 * q1 = 0 ∧ p2 * q2 = 0 ∧ p3 * q3 = 0)
    (hu : U = p0 • L i k + p1 • L i l + p2 • L k j + p3 • L l j)
    (hv : f • L i j + (q0 • L i k + q1 • L i l + q2 • L k j + q3 • L l j) = U) (u : U ≠ 0) :
    ∃ T : W →ₗ[ℝ] W, Re e S (fun a b => T (L a b)) c ∧ ∃ m ≤ (mm e S (T U) i j c).card,
      (∃ c', Pt e S m c c' ∧ F1 S c') ∨ ∃ c', Pt e S m c c' ∧
        Re e S (fun a b => T (up L i j U a b)) c' ∧
          ∀ x, c' x ≠ c x → (c x = i ∨ c x = j) ∧ (c' x = i ∨ c' x = j) := by
  classical
  obtain ⟨w, hw⟩ := wn h1 h.s
  obtain ⟨T, r⟩ := h.t
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ W, φ U ≠ 0 := by
    by_contra q
    push Not at q
    exact u ((Module.forall_dual_apply_eq_zero_iff ℝ U).1 q)
  obtain ⟨t, _, tz, tp⟩ := sm ((S ×ˢ (Finset.univ : Finset (Fin 4))).filter fun a => a.2 ≠ c a.1)
    (fun a => e (T (L (c a.1) a.2)) a.1) (fun a => φ (L (c a.1) a.2) * e w a.1)
    (fun a ha => by
      obtain ⟨g, g'⟩ := Finset.mem_filter.1 ha
      exact r a.1 (Finset.mem_product.1 g).1 a.2 g')
    (S.image fun x => -(e (T U) x) / (φ U * e w x))
  obtain ⟨T', hT⟩ : ∃ T' : W →ₗ[ℝ] W, T' = T + t • φ.smulRight w := ⟨_, rfl⟩
  have tx : ∀ H x, e (T' H) x = e (T H) x + t * (φ H * e w x) := fun H x => by
    rw [hT, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, adx, smx, smx]
  have r' : Re e S (fun a b => T' (L a b)) c := by
    intro x hx b hb
    show 0 < e (T' (L (c x) b)) x
    rw [tx]
    exact tp (x, b) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩, hb⟩)
  have a' := ant h.a T'
  have ex : ∀ x, e (T' U) x = p0 * e (T' (L i k)) x + p1 * e (T' (L i l)) x +
      p2 * e (T' (L k j)) x + p3 * e (T' (L l j)) x := fun x => by
    rw [hu]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ey : ∀ x, f * e (T' (L i j)) x + (q0 * e (T' (L i k)) x + q1 * e (T' (L i l)) x +
      q2 * e (T' (L k j)) x + q3 * e (T' (L l j)) x) = e (T' U) x := fun x => by
    rw [← hv]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := d
  have H : Hp e S (fun a b => T' (L a b)) c i j (T' U) := by
    refine ⟨n1, a', h.s, r', fun x hx _ g => ?_, fun x hx g gl m u v => ?_,
      fun x hx g gl m u v => ?_⟩
    · apply tz
      refine Finset.mem_image.2 ⟨x, hx, ?_⟩
      show -(e (T U) x) / (φ U * e w x) = t
      rw [div_eq_iff (mul_ne_zero hφ (hw x hx))]
      rw [tx] at g
      linarith
    · have b1 : 0 < e (T' (L i j)) x := by
        have := r' x hx j (by rw [g]; exact n1.symm)
        rwa [g] at this
      have b2 : 0 < e (T' (L i k)) x := by
        have := r' x hx k (by rw [g]; exact n2.symm)
        rwa [g] at this
      have b3 : 0 < e (T' (L i l)) x := by
        have := r' x hx l (by rw [g]; exact n3.symm)
        rwa [g] at this
      obtain ⟨g1, g2⟩ := nn hf hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
        z.2.2.1 z.2.2.2 b1 b2 b3 gl (ex x) (ey x)
      show 0 < e (T' (L j m)) x
      rcases dq4 i j k l ⟨n1, n2, n3, n4, n5, n6⟩ m u v with q | q
      · rw [q, h.a k j n4.symm, map_neg, ngx]
        linarith
      · rw [q, h.a l j n5.symm, map_neg, ngx]
        linarith
    · have b1 : e (T' (L i j)) x < 0 := by
        have := r'.n a' hx (j := i) (by rw [g]; exact n1)
        rwa [g] at this
      have b2 : e (T' (L k j)) x < 0 := by
        have := r'.n a' hx (j := k) (by rw [g]; exact n4.symm)
        rwa [g] at this
      have b3 : e (T' (L l j)) x < 0 := by
        have := r'.n a' hx (j := l) (by rw [g]; exact n5.symm)
        rwa [g] at this
      obtain ⟨g1, g2⟩ := nn (F := -e (T' (L i j)) x) (g0 := -e (T' (L k j)) x)
        (g1 := -e (T' (L l j)) x) (g2 := -e (T' (L i k)) x) (g3 := -e (T' (L i l)) x)
        (G := -e (T' U) x) hf hp.2.2.1 hp.2.2.2 hp.1 hp.2.1 hq.2.2.1 hq.2.2.2 hq.1 hq.2.1
        z.1 z.2.1 (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [ex]; ring) (by rw [← ey]; ring)
      show 0 < e (T' (L i m)) x
      rcases dq4 i j k l ⟨n1, n2, n3, n4, n5, n6⟩ m u v with q | q
      · rw [q]
        linarith
      · rw [q]
        linarith
  refine ⟨T', r', ?_⟩
  rcases sw h1 _ _ _ _ _ _ H rfl with ⟨m, l, c', p, q⟩ | ⟨c', p, q, o⟩
  · exact ⟨m, l, Or.inl ⟨c', p, q⟩⟩
  · refine ⟨_, le_rfl, Or.inr ⟨c', p, ?_, o⟩⟩
    rw [upm]
    exact q

theorem cl2 (s : Sj S c) (n : ¬F1 S c) (t : Fin 4) : 2 ≤ (S.filter fun x => c x = t).card := by
  obtain ⟨x, hx, hc⟩ := s t
  have : ¬∀ y ∈ S, c y = c x → y = x := fun q => n ⟨x, hx, q⟩
  push Not at this
  obtain ⟨y, hy, g, q⟩ := this
  exact Finset.one_lt_card.2 ⟨y, Finset.mem_filter.2 ⟨hy, g.trans hc⟩, x,
    Finset.mem_filter.2 ⟨hx, hc⟩, q⟩

theorem cd (s : Sj S c) (n : ¬F1 S c) (q : k ≠ l) {A : Finset V}
    (h : ∀ x ∈ A, x ∈ S ∧ c x ≠ k ∧ c x ≠ l) : A.card ≤ S.card - 4 := by
  have a := cl2 s n k
  have b := cl2 s n l
  have d1 : Disjoint (S.filter fun x => c x = k) (S.filter fun x => c x = l) :=
    Finset.disjoint_left.2 fun x u v =>
      q ((Finset.mem_filter.1 u).2.symm.trans (Finset.mem_filter.1 v).2)
  have d2 : Disjoint A ((S.filter fun x => c x = k) ∪ (S.filter fun x => c x = l)) :=
    Finset.disjoint_left.2 fun x u v => by
      rcases Finset.mem_union.1 v with v | v
      · exact (h x u).2.1 (Finset.mem_filter.1 v).2
      · exact (h x u).2.2 (Finset.mem_filter.1 v).2
  have t : (A ∪ ((S.filter fun x => c x = k) ∪ (S.filter fun x => c x = l))).card ≤ S.card := by
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.1 hx with v | v
    · exact (h x v).1
    · rcases Finset.mem_union.1 v with v | v
      · exact (Finset.mem_filter.1 v).1
      · exact (Finset.mem_filter.1 v).1
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1] at t
  omega

theorem gl1 (o : Ok e S c) (h : F1 S c) (n : ℕ) : Gl e S n c :=
  ⟨0, Nat.zero_le _, c, Pt.z o, Or.inl h⟩

theorem mms' {G : W} {x : V} (h : x ∈ mm e S G i j c) : x ∈ S ∧ (c x = i ∨ c x = j) := by
  obtain ⟨a, b⟩ := Finset.mem_filter.1 h
  exact ⟨a, b.imp And.left And.left⟩

theorem rp1 (h1 : H1 e S) (h : Hs e S L c) (d : Dq i j k l)
    {f p0 p1 p2 p3 q0 q1 q2 q3 : ℝ} {U : W} (hf : 0 ≤ f) (hp : 0 ≤ p0 ∧ 0 ≤ p1 ∧ 0 ≤ p2 ∧ 0 ≤ p3)
    (hq : 0 ≤ q0 ∧ 0 ≤ q1 ∧ 0 ≤ q2 ∧ 0 ≤ q3)
    (z : p0 * q0 = 0 ∧ p1 * q1 = 0 ∧ p2 * q2 = 0 ∧ p3 * q3 = 0)
    (hu : U = p0 • L i k + p1 • L i l + p2 • L k j + p3 • L l j)
    (hv : f • L i j + (q0 • L i k + q1 • L i l + q2 • L k j + q3 • L l j) = U) (u : U ≠ 0)
    {n : ℕ} (g : ∀ c', Hs e S (up L i j U) c' → Gl e S n c') : Gl e S (S.card - 4 + n) c := by
  by_cases o : F1 S c
  · exact gl1 h.o o _
  obtain ⟨T, _, m, lm, r⟩ := rp h1 h d hf hp hq z hu hv u
  have l' : m ≤ S.card - 4 := by
    refine lm.trans (cd h.s o d.2.2.2.2.2 fun x hx => ?_)
    obtain ⟨xS, v | v⟩ := mms' hx
    · rw [v]
      exact ⟨xS, d.2.1, d.2.2.1⟩
    · rw [v]
      exact ⟨xS, d.2.2.2.1, d.2.2.2.2.1⟩
  rcases r with ⟨c', p, q⟩ | ⟨c', p, q, _⟩
  · exact ⟨m, by omega, c', p, Or.inl q⟩
  · exact (Gl.t p (g c' ⟨upa h.a U d.1, p.b.1, T, q⟩)).w (by omega)

theorem pe (h : Hs e S L c) (n1 : i ≠ j) (n2 : i ≠ k) (n3 : j ≠ k) {p : ℝ} (hp : 0 < p)
    (r : L i j = p • L i k) (n : ℕ) : Gl e S n c := by
  refine ⟨0, Nat.zero_le _, c, Pt.z h.o, Or.inr (Or.inl ⟨i, j, k, n1, n2, n3, ?_⟩)⟩
  obtain ⟨T, t⟩ := h.t
  have a := ant h.a T
  have q : ∀ x, e (T (L i j)) x = p * e (T (L i k)) x := fun x => by rw [r, map_smul, smx]
  refine ⟨T (L i j), fun x hx => ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩⟩
  · have := t x hx j (by rw [g]; exact n1.symm)
    rwa [g] at this
  · have := t.n a hx (j := i) (by rw [g]; exact n1)
    rwa [g] at this
  · have := t.n a hx (j := i) (by rw [g]; exact n2)
    rw [g] at this
    rw [q]
    exact mul_neg_of_pos_of_neg hp this

theorem Hs.nz (h : Hs e S L c) (n : i ≠ j) : L i j ≠ 0 := by
  obtain ⟨T, t⟩ := h.t
  obtain ⟨x, hx, g⟩ := h.s i
  intro q
  have := t x hx j (by rw [g]; exact n.symm)
  rw [g] at this
  simp [q] at this

theorem op (h1 : H1 e S) (h : Hs e S L c) (d : Dq i j k l) {f p q r s : ℝ} (hf : 0 ≤ f)
    (hp : 0 < p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (w : f • L i j + q • L i l + r • L k j + s • L l j = p • L i k) :
    Gl e S (S.card - 4) c := by
  have := rp1 (n := 0) (U := p • L i k) h1 h d (f := f) (p0 := p) (p1 := 0) (p2 := 0) (p3 := 0)
    (q0 := 0) (q1 := q) (q2 := r) (q3 := s) hf ⟨hp.le, le_rfl, le_rfl, le_rfl⟩
    ⟨le_rfl, hq, hr, hs⟩ ⟨mul_zero _, zero_mul _, zero_mul _, zero_mul _⟩ (by module)
    (by rw [← w]; module) (smul_ne_zero hp.ne' (h.nz d.2.1)) (fun c' h' => by
      refine pe h' d.1 d.2.1 d.2.2.2.1 hp ?_ 0
      rw [up1, up3]
      · exact fun q => d.2.2.2.1 q.2.symm
      · exact fun q => d.1 q.1)
  exact this

end A

end

end PG.Fa
