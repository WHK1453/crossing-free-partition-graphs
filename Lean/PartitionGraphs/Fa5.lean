import PartitionGraphs.Fa4

namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℝ W]
variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {L : Fin 4 → Fin 4 → W} {c : V → Fin 4}
  {i j k l : Fin 4} {p q r s A B C H : ℝ}

theorem ct (h1 : H1 e S) (h : Hs e S L c) (d : Dq i j k l) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : L i j = a • L i k + b • L k j)
    (y : L k l = A • L i k + B • L i l + C • L k j + H • L l j) (zA : A ≠ 0) (zB : B ≠ 0)
    (zC : C ≠ 0) (zH : H ≠ 0) (w : C * a ≠ A * b) :
    Gl e S (S.card - 4 + (S.card - 4)) c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := d
  have a0 := ha.ne'
  have b0 := hb.ne'
  have g := (h.sc n2 ha).sc n4.symm hb
  have u1 : up L i k (a • L i k) k j = L k j :=
    up3 _ _ (fun z => n2 z.1.symm) fun z => n1 z.2.symm
  rw [u1] at g
  have t : Tr (up (up L i k (a • L i k)) k j (b • L k j)) i j k l (a • L i k) (-(b • L k j)) 0
      B (-H) (-1) (A / a) (-(C / b)) (C / b - A / a) := by
    refine ⟨⟨n1, n2, n3, n4, n5, n6⟩, ?_, ?_, ?_, ?_, by ring⟩
    · rw [up3, up3, x]
      · module
      all_goals tauto
    · rw [up3, up1]
      · module
      all_goals tauto
    · rw [up2 _ _ n4.symm]
      module
    · rw [up3 (a := i), up3 (a := i), up3 (a := j), up3 (a := j), up3 (a := k), up3 (a := k),
        h.a _ _ n5.symm, y]
      · have e1 : (A / a) • a • L i k = A • L i k := by
          rw [smul_smul, div_mul_cancel₀ _ a0]
        have e2 : (-(C / b)) • -(b • L k j) = C • L k j := by
          rw [neg_smul_neg, smul_smul, div_mul_cancel₀ _ b0]
        rw [e1, e2]
        module
      all_goals tauto
  refine t6 h1 g t zB (neg_ne_zero.2 zH) (by norm_num) (div_ne_zero zA a0)
    (neg_ne_zero.2 (div_ne_zero zC b0)) fun z => w ?_
  have := sub_eq_zero.1 z
  rwa [div_eq_div_iff b0 a0] at this

structure Mx (L : Fin 4 → Fin 4 → W) (i j k l : Fin 4) (p q r s A B C H : ℝ) : Prop where
  d : Dq i j k l
  x : L i j = p • L i k + q • L i l + r • L k j + s • L l j
  y : L k l = A • L i k + B • L i l + C • L k j + H • L l j
  a : A ≠ 0
  b : B ≠ 0
  c : C ≠ 0
  h : H ≠ 0
  m : C * p ≠ A * r
  n : H * q ≠ B * s
  o : B * p ≠ A * q
  t : H * r ≠ C * s

theorem Mx.u (t : Mx L i j k l p q r s A B C H) (a : An L) :
    Mx L i j l k q p s r (-B) (-A) (-H) (-C) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  refine ⟨⟨n1, n3, n2, n5, n4, n6.symm⟩, ?_, ?_, neg_ne_zero.2 t.b, neg_ne_zero.2 t.a,
    neg_ne_zero.2 t.h, neg_ne_zero.2 t.c, fun z => t.n (by linarith), fun z => t.m (by linarith),
    fun z => t.o (by linarith), fun z => t.t (by linarith)⟩
  · rw [t.x]
    module
  · rw [a _ _ n6, t.y]
    module

theorem Mx.v (t : Mx L i j k l p q r s A B C H) (a : An L) :
    Mx L j i k l r s p q (-C) (-H) (-A) (-B) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  refine ⟨⟨n1.symm, n4, n5, n2, n3, n6⟩, ?_, ?_, neg_ne_zero.2 t.c, neg_ne_zero.2 t.h,
    neg_ne_zero.2 t.a, neg_ne_zero.2 t.b, fun z => t.m (by linarith), fun z => t.n (by linarith),
    fun z => t.t (by linarith), fun z => t.o (by linarith)⟩
  · rw [a _ _ n1, a _ _ n4.symm, a _ _ n5.symm, a _ _ n2, a _ _ n3, t.x]
    module
  · rw [a _ _ n4.symm, a _ _ n5.symm, a _ _ n2, a _ _ n3, t.y]
    module

theorem w1 (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H) (hp : 0 < p)
    (hq : 0 < q) (hr : r < 0) (hs : s < 0) : Gl e S (S.card - 4 + (S.card - 4)) c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  refine rp1 (f := 1) (U := p • L i k + q • L i l) (p0 := p) (p1 := q) (p2 := 0) (p3 := 0)
    (q0 := 0) (q1 := 0) (q2 := -r) (q3 := -s) h1 h t.d zero_le_one ⟨hp.le, hq.le, le_rfl, le_rfl⟩
    ⟨le_rfl, le_rfl, by linarith, by linarith⟩
    ⟨mul_zero _, mul_zero _, zero_mul _, zero_mul _⟩ (by module)
    (by rw [t.x]; module) (h.n2 n2 n3 hp hq) fun c' h' => ?_
  refine op (i := i) (j := k) (k := j) (l := l) (p := 1) (q := q) (r := 0) (s := 0) h1 h'
    ⟨n2, n1, n3, n4.symm, n6, n5⟩ hp.le one_pos hq.le le_rfl le_rfl ?_
  rw [up1, up3 (a := i) (b := k), up3 (a := i) (b := l)]
  · module
  all_goals tauto

theorem w2 (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H) (hp : 0 < p)
    (hq : q < 0) (hr : r < 0) (hs : 0 < s) : Gl e S (S.card - 4 + (S.card - 4)) c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  by_cases o : p • L i k + s • L l j = 0
  · refine ⟨0, Nat.zero_le _, c, Pt.z h.o, Or.inr (Or.inl ⟨i, k, l, n2, n3, n6, ?_⟩)⟩
    obtain ⟨T, g⟩ := h.t
    have z : ∀ x, p * e (T (L i k)) x + s * e (T (L l j)) x = 0 := fun x => by
      have := congrArg (fun w => e (T w) x) o
      simpa only [map_add, map_smul, adx, smx, map_zero, Pi.zero_apply] using this
    refine ⟨T (L i k), fun x hx => ⟨fun y => h.p g hx y n2, fun y => h.m g hx y n2, fun y => ?_⟩⟩
    have a := mul_pos hs (h.p g hx y n5.symm)
    have b := z x
    by_contra u
    have := mul_nonneg hp.le (not_lt.1 u)
    linarith
  refine rp1 (f := 1) (U := p • L i k + s • L l j) (p0 := p) (p1 := 0) (p2 := 0) (p3 := s)
    (q0 := 0) (q1 := -q) (q2 := -r) (q3 := 0) h1 h t.d zero_le_one ⟨hp.le, le_rfl, le_rfl, hs.le⟩
    ⟨le_rfl, by linarith, by linarith, le_rfl⟩
    ⟨mul_zero _, zero_mul _, zero_mul _, mul_zero _⟩ (by module)
    (by rw [t.x]; module) o fun c' h' => ?_
  refine rp1 (n := 0) (i := i) (j := l) (k := j) (l := k) (f := 0) (U := p • L i k)
    (p0 := 0) (p1 := p) (p2 := 0) (p3 := 0) (q0 := 1) (q1 := 0) (q2 := s) (q3 := 0) h1 h'
    ⟨n3, n1, n2, n5.symm, n6.symm, n4⟩ le_rfl ⟨le_rfl, hp.le, le_rfl, le_rfl⟩
    ⟨zero_le_one, le_rfl, hs.le, le_rfl⟩ ⟨zero_mul _, mul_zero _, zero_mul _, mul_zero _⟩
    ?_ ?_ (smul_ne_zero hp.ne' (h.nz n2)) fun c2 h2 => ?_
  · rw [up3 (a := i) (b := k)]
    · module
    all_goals tauto
  · rw [up1, up3 (a := j) (b := l), h.a _ _ n5.symm]
    · module
    all_goals tauto
  · refine pe h2 n3 n2 n6.symm hp ?_ 0
    rw [up1, up3, up3]
    all_goals tauto

theorem w3 (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H) (hp : 0 < p)
    (hq : q ≤ 0) (hr : 0 < r) (hs : s ≤ 0) :
    Gl e S (S.card - 4 + (S.card - 4 + (S.card - 4))) c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  by_cases o : p • L i k + r • L k j = 0
  · refine pe h n2.symm n4.symm n1 (div_pos hr hp) ?_ _
    apply smul_right_injective W hp.ne'
    show p • L k i = p • (r / p) • L k j
    rw [smul_smul, mul_div_cancel₀ _ hp.ne', h.a _ _ n2, smul_neg]
    exact (eq_neg_of_add_eq_zero_right o).symm
  refine rp1 (f := 1) (U := p • L i k + r • L k j) (p0 := p) (p1 := 0) (p2 := r) (p3 := 0)
    (q0 := 0) (q1 := -q) (q2 := 0) (q3 := -s) h1 h t.d zero_le_one ⟨hp.le, le_rfl, hr.le, le_rfl⟩
    ⟨le_rfl, by linarith, le_rfl, by linarith⟩
    ⟨mul_zero _, zero_mul _, mul_zero _, zero_mul _⟩ (by module)
    (by rw [t.x]; module) o fun c' h' => ?_
  refine ct h1 h' t.d hp hr ?_ ?_ t.a t.b t.c t.h t.m
  · rw [up1, up3 (a := i) (b := k), up3 (a := k) (b := j)]
    all_goals tauto
  · rw [up3 (a := k) (b := l), up3 (a := i) (b := k), up3 (a := i) (b := l),
      up3 (a := k) (b := j), up3 (a := l) (b := j)]
    · exact t.y
    all_goals tauto

theorem w4 (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hs : s < 0) :
    Gl e S (S.card - 4 + (S.card - 4 + (S.card - 4))) c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  by_cases o : F1 S c
  · exact gl1 h.o o _
  obtain ⟨U, hU⟩ : ∃ U, U = p • L i k + q • L i l + r • L k j := ⟨_, rfl⟩
  have xU : U = L i j + (-s) • L l j := by rw [hU, t.x]; module
  have U0 : U ≠ 0 := by
    obtain ⟨T, g⟩ := h.t
    obtain ⟨x, hx, y⟩ := h.s j
    intro z
    have a := h.m g hx y n1
    have b := mul_neg_of_pos_of_neg (show 0 < -s by linarith) (h.m g hx y n5.symm)
    have w : e (T U) x = 0 := by rw [z]; simp
    rw [xU, map_add, map_smul, adx, smx] at w
    linarith
  obtain ⟨T, g, m, lm, z⟩ := rp (f := 1) (U := U) (p0 := p) (p1 := q) (p2 := r) (p3 := 0)
    (q0 := 0) (q1 := 0) (q2 := 0) (q3 := -s) h1 h t.d zero_le_one ⟨hp.le, hq.le, hr.le, le_rfl⟩
    ⟨le_rfl, le_rfl, le_rfl, by linarith⟩
    ⟨mul_zero _, mul_zero _, mul_zero _, zero_mul _⟩ (by rw [hU]; module)
    (by rw [xU]; module) U0
  have M1 : ∀ x ∈ mm e S (T U) i j c, x ∈ S ∧ c x = i := by
    intro x hx
    obtain ⟨xS, y | y⟩ := Finset.mem_filter.1 hx
    · exact ⟨xS, y.1⟩
    · exfalso
      have a := h.m g xS y.1 n1
      have b := mul_neg_of_pos_of_neg (show 0 < -s by linarith) (h.m g xS y.1 n5.symm)
      have w := y.2
      rw [xU, map_add, map_smul, adx, smx] at w
      linarith
  rcases z with ⟨c', P, f⟩ | ⟨c1, P, g1, f⟩
  · have := cd (c := c) h.s o n5 (A := mm e S (T U) i j c) fun x hx => by
      obtain ⟨u, v⟩ := M1 x hx
      rw [v]
      exact ⟨u, n1, n3⟩
    exact ⟨m, by omega, c', P, Or.inl f⟩
  have h' : Hs e S (up L i j U) c1 := ⟨upa h.a U n1, P.b.1, T, g1⟩
  have a1 : ∀ m n, ¬(m = i ∧ n = j) → ¬(m = j ∧ n = i) → up L i j U m n = L m n :=
    fun m n x y => up3 _ _ x y
  have e1 := a1 i k (by tauto) (by tauto)
  have e2 := a1 i l (by tauto) (by tauto)
  have e3 := a1 k j (by tauto) (by tauto)
  have e4 := a1 l j (by tauto) (by tauto)
  have e5 := a1 k l (by tauto) (by tauto)
  have e6 := a1 j k (by tauto) (by tauto)
  have e0 := up1 L i j U
  obtain ⟨X, hX⟩ : ∃ X, X = p • L i k + q • L i l := ⟨_, rfl⟩
  have X0 : X ≠ 0 := by
    rw [hX]
    exact h.n2 n2 n3 hp hq
  obtain ⟨T2, g2, m2, lm2, z⟩ := rp (i := i) (j := k) (k := j) (l := l) (f := p) (U := X)
    (p0 := 1) (p1 := 0) (p2 := r) (p3 := 0) (q0 := 0) (q1 := q) (q2 := 0) (q3 := 0) h1 h'
    ⟨n2, n1, n3, n4.symm, n6, n5⟩ hp.le ⟨zero_le_one, le_rfl, hr.le, le_rfl⟩
    ⟨le_rfl, hq.le, le_rfl, le_rfl⟩ ⟨mul_zero _, zero_mul _, mul_zero _, mul_zero _⟩
    (by rw [e0, e6, h.a _ _ n4.symm, hX, hU]; module) (by rw [e1, e2, hX]; module) X0
  have M2 : ∀ x ∈ mm e S (T2 X) i k c1, x ∈ S ∧ c x = k := by
    intro x hx
    obtain ⟨xS, y | y⟩ := Finset.mem_filter.1 hx
    · exfalso
      have a := h'.p g2 xS y.1 n2
      have b := h'.p g2 xS y.1 n3
      rw [e1] at a
      rw [e2] at b
      have a' := mul_pos hp a
      have b' := mul_pos hq b
      have w := y.2
      rw [hX, map_add, map_smul, map_smul, adx, smx, smx] at w
      linarith
    · refine ⟨xS, ?_⟩
      by_contra n
      have w := (f x (by rw [y.1]; exact fun z => n z.symm)).2
      rw [y.1] at w
      rcases w with w | w
      · exact n2 w.symm
      · exact n4 w.symm
  have cc : (mm e S (T U) i j c).card + (mm e S (T2 X) i k c1).card ≤ S.card - 4 := by
    rw [← Finset.card_union_of_disjoint]
    · refine cd (c := c) h.s o n5 fun x hx => ?_
      rcases Finset.mem_union.1 hx with y | y
      · obtain ⟨u, v⟩ := M1 x y
        rw [v]
        exact ⟨u, n1, n3⟩
      · obtain ⟨u, v⟩ := M2 x y
        rw [v]
        exact ⟨u, n4.symm, n6⟩
    · refine Finset.disjoint_left.2 fun x u v => n2 ?_
      rw [← (M1 x u).2, ← (M2 x v).2]
  rcases z with ⟨c', P2, f⟩ | ⟨c2, P2, g3, _⟩
  · exact ⟨m + m2, by omega, c', P.t P2, Or.inl f⟩
  have h2 : Hs e S (up (up L i j U) i k X) c2 := ⟨upa h'.a X n2, P2.b.1, T2, g3⟩
  have b1 : ∀ m n, ¬(m = i ∧ n = k) → ¬(m = k ∧ n = i) →
      up (up L i j U) i k X m n = up L i j U m n := fun m n x y => up3 _ _ x y
  have p0 := hp.ne'
  have t2 : Gl e S (S.card - 4 + (S.card - 4)) c2 := by
    refine ct (A := A / p) (B := B - A * q / p) (C := C) (H := H) h1 h2 t.d one_pos hr ?_ ?_
      (div_ne_zero t.a p0) (fun z => t.o ?_) t.c t.h (fun z => t.m ?_)
    · rw [up1, b1 i j (by tauto) (by tauto), b1 k j (by tauto) (by tauto), e0, e3, hX, hU]
      module
    · rw [up1, b1 k l (by tauto) (by tauto), b1 i l (by tauto) (by tauto),
        b1 k j (by tauto) (by tauto), b1 l j (by tauto) (by tauto), e2, e3, e4, e5, t.y, hX,
        smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ p0]
      have : A / p * q = A * q / p := by ring
      rw [this]
      module
    · have := sub_eq_zero.1 z
      rw [this]
      exact div_mul_cancel₀ _ p0
    · rw [mul_one] at z
      rw [z]
      field_simp
  exact (Gl.t (P.t P2) t2).w (by omega)

theorem w5 (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H) (hp : 0 < p)
    (hs : s < 0) (q0 : q ≠ 0) (r0 : r ≠ 0) :
    Gl e S (S.card - 4 + (S.card - 4 + (S.card - 4))) c := by
  rcases lt_or_gt_of_ne q0 with hq | hq
  · rcases lt_or_gt_of_ne r0 with hr | hr
    · refine (op (f := 1) (p := p) (q := -q) (r := -r) (s := -s) h1 h t.d zero_le_one hp
        (by linarith) (by linarith) (by linarith) ?_).w (by omega)
      rw [t.x]
      module
    · exact w3 h1 h t hp hq.le hr hs.le
  · rcases lt_or_gt_of_ne r0 with hr | hr
    · exact (w1 h1 h t hp hq hr hs).w (by omega)
    · exact w4 h1 h t hp hq hr hs

theorem w6 (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H) (p0 : p ≠ 0)
    (q0 : q ≠ 0) (r0 : r ≠ 0) (s0 : s ≠ 0) (n : ¬(0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s))
    (n' : ¬(p < 0 ∧ q < 0 ∧ r < 0 ∧ s < 0)) :
    Gl e S (S.card - 4 + (S.card - 4 + (S.card - 4))) c := by
  have a := h.a
  rcases lt_or_gt_of_ne p0 with hp | hp
  · rcases lt_or_gt_of_ne s0 with hs | hs
    · rcases lt_or_gt_of_ne q0 with hq | hq
      · rcases lt_or_gt_of_ne r0 with hr | hr
        · exact absurd ⟨hp, hq, hr, hs⟩ n'
        · exact w5 h1 h (t.v a) hr hq s0 p0
      · rcases lt_or_gt_of_ne r0 with hr | hr
        · exact w5 h1 h (t.u a) hq hr p0 s0
        · exact (w2 h1 h (t.u a) hq hp hs hr).w (by omega)
    · exact w5 h1 h ((t.u a).v a) hs hp r0 q0
  · rcases lt_or_gt_of_ne s0 with hs | hs
    · exact w5 h1 h t hp hs q0 r0
    · rcases lt_or_gt_of_ne q0 with hq | hq
      · rcases lt_or_gt_of_ne r0 with hr | hr
        · exact (w2 h1 h t hp hq hr hs).w (by omega)
        · exact w5 h1 h (t.v a) hr hq s0 p0
      · rcases lt_or_gt_of_ne r0 with hr | hr
        · exact w5 h1 h (t.u a) hq hr p0 s0
        · exact absurd ⟨hp, hq, hr, hs⟩ n

end A

end

end PG.Fa
