import PartitionGraphs.Fa3

namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℝ W]
variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {L : Fin 4 → Fin 4 → W} {c : V → Fin 4}
  {i j k l : Fin 4}

theorem Hs.p (_h : Hs e S L c) {T : W →ₗ[ℝ] W} (t : Re e S (fun a b => T (L a b)) c) {x : V}
    (hx : x ∈ S) (g : c x = i) (n : i ≠ j) : 0 < e (T (L i j)) x := by
  have := t x hx j (by rw [g]; exact n.symm)
  rwa [g] at this

theorem Hs.m (h : Hs e S L c) {T : W →ₗ[ℝ] W} (t : Re e S (fun a b => T (L a b)) c) {x : V}
    (hx : x ∈ S) (g : c x = j) (n : i ≠ j) : e (T (L i j)) x < 0 := by
  have := t.n (ant h.a T) hx (j := i) (by rw [g]; exact n)
  rwa [g] at this

theorem Hs.n2 (h : Hs e S L c) (n : i ≠ j) (m : i ≠ k) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p • L i j + q • L i k ≠ 0 := by
  obtain ⟨T, t⟩ := h.t
  obtain ⟨x, hx, g⟩ := h.s i
  intro z
  have a := mul_pos hp (h.p t hx g n)
  have b := mul_pos hq (h.p t hx g m)
  have w : e (T (p • L i j + q • L i k)) x = 0 := by rw [z]; simp
  rw [map_add, map_smul, map_smul, adx, smx, smx] at w
  linarith

theorem Hs.sc (h : Hs e S L c) (n : i ≠ j) {r : ℝ} (hr : 0 < r) :
    Hs e S (up L i j (r • L i j)) c := by
  obtain ⟨T, t⟩ := h.t
  refine ⟨upa h.a _ n, h.s, T, fun x hx m hm => ?_⟩
  show 0 < e (T (up L i j (r • L i j) (c x) m)) x
  have g := t x hx m hm
  by_cases q : c x = i ∧ m = j
  · rw [q.1, q.2] at g ⊢
    rw [up1, map_smul, smx]
    exact mul_pos hr g
  · by_cases q' : c x = j ∧ m = i
    · rw [q'.1, q'.2] at g ⊢
      rw [up2 _ _ n, ← smul_neg, ← h.a _ _ n, map_smul, smx]
      exact mul_pos hr g
    · rw [up3 _ _ q q']
      exact g

theorem sf (h : Hs e S L c) (d : Dq i j k l) (a : Fin 4 → W)
    (g : ∀ m n, (m = i ∧ n = j) ∨ (m = i ∧ n = k) ∨ (m = i ∧ n = l) ∨ (m = j ∧ n = k) ∨
      (m = j ∧ n = l) ∨ (m = k ∧ n = l) → ∃ r : ℝ, 0 < r ∧ a m - a n = r • L m n) :
    F3 e S c := by
  have g' : ∀ m n, m ≠ n → ∃ r : ℝ, 0 < r ∧ a m - a n = r • L m n := by
    intro m n q
    have dd : ∀ i j k l : Fin 4, Dq i j k l → ∀ m n, m ≠ n →
        ((m = i ∧ n = j) ∨ (m = i ∧ n = k) ∨ (m = i ∧ n = l) ∨ (m = j ∧ n = k) ∨
          (m = j ∧ n = l) ∨ (m = k ∧ n = l)) ∨ ((n = i ∧ m = j) ∨ (n = i ∧ m = k) ∨
          (n = i ∧ m = l) ∨ (n = j ∧ m = k) ∨ (n = j ∧ m = l) ∨ (n = k ∧ m = l)) := by
      decide
    rcases dd i j k l d m n q with w | w
    · exact g m n w
    · obtain ⟨r, r0, u⟩ := g n m w
      refine ⟨r, r0, ?_⟩
      rw [h.a n m q.symm, smul_neg, ← u, neg_sub]
  obtain ⟨T, t⟩ := h.t
  refine ⟨fun m => T (a m), fun x hx m hm => ?_⟩
  obtain ⟨r, r0, u⟩ := g' (c x) m hm.symm
  have w := mul_pos r0 (t x hx m hm)
  rw [← smx, ← map_smul, ← u, map_sub, sub_eq_add_neg, adx, ngx] at w
  linarith

structure Tr (L : Fin 4 → Fin 4 → W) (i j k l : Fin 4) (A B C : W) (u v w p q r : ℝ) : Prop where
  d : Dq i j k l
  x : L i j = A - B
  y : L i k = A - C
  z : L j k = B - C
  g : u • L i l + v • L j l + w • L k l + p • A + q • B + r • C = 0
  s : p + q + r = 0

variable {A B C : W} {u v w p q r : ℝ}

theorem Tr.n (t : Tr L i j k l A B C u v w p q r) :
    Tr L i j k l A B C (-u) (-v) (-w) (-p) (-q) (-r) := by
  refine ⟨t.d, t.x, t.y, t.z, ?_, by linarith [t.s]⟩
  have := t.g
  linear_combination (norm := module) (-1 : ℝ) • this

theorem Tr.x' (t : Tr L i j k l A B C u v w p q r) (a : An L) :
    Tr L j i k l B A C v u w q p r := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  refine ⟨⟨n1.symm, n4, n5, n2, n3, n6⟩, ?_, t.z, t.y, ?_, by linarith [t.s]⟩
  · rw [a _ _ n1, t.x, neg_sub]
  · rw [← t.g]
    abel

theorem Tr.y' (t : Tr L i j k l A B C u v w p q r) (a : An L) :
    Tr L i k j l A C B u w v p r q := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  refine ⟨⟨n2, n1, n3, n4.symm, n6, n5⟩, t.y, t.x, ?_, ?_, by linarith [t.s]⟩
  · rw [a _ _ n4, t.z, neg_sub]
  · rw [← t.g]
    abel

theorem t1 (h1 : H1 e S) (h : Hs e S L c) (t : Tr L i j k l A B C u v w p q r) (hu : 0 < u)
    (hv : 0 < v) (hw : 0 < w) (hq : 0 < q) (hr : r < 0) : Gl e S (S.card - 4) c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  refine op (i := i) (j := l) (k := j) (l := k) h1 h
    ⟨n3, n1, n2, n5.symm, n6.symm, n4⟩ hu.le hq (q := -r) (r := v) (s := w)
    (by linarith) hv.le hw.le ?_
  have e1 := t.g
  have e2 : p = -q - r := by linarith [t.s]
  rw [t.x, t.y]
  rw [e2] at e1
  linear_combination (norm := module) e1

theorem t2 (h1 : H1 e S) (h : Hs e S L c) (t : Tr L i j k l A B C u v w p q r) (hu : 0 < u)
    (hv : 0 < v) (hw : w < 0) (hq : q < 0) (hr : r < 0) : Gl e S (S.card - 4) c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  refine op (i := l) (j := i) (k := k) (l := j) (p := -w) h1 h
    ⟨n3.symm, n6.symm, n5.symm, n2, n1, n4.symm⟩ hu.le (by linarith) (q := v) (r := -r) (s := -q)
    hv.le (by linarith) (by linarith) ?_
  have e1 := t.g
  have e2 : p = -q - r := by linarith [t.s]
  rw [h.a _ _ n3, h.a _ _ n5, h.a _ _ n2, h.a _ _ n1, h.a _ _ n6, t.x, t.y]
  rw [e2] at e1
  linear_combination (norm := module) (-1 : ℝ) • e1

theorem t3 (h1 : H1 e S) (h : Hs e S L c) (t : Tr L i j k l A B C u v w p q r) (hu : 0 < u)
    (hv : 0 < v) (hw : w < 0) (hp : 0 < p) (hq : 0 < q) :
    Gl e S (S.card - 4 + (S.card - 4)) c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  have e1 := t.g
  have e2 : r = -p - q := by linarith [t.s]
  rw [e2] at e1
  refine rp1 (i := k) (j := l) (k := i) (l := j) (f := -w) (U := u • L i l + v • L j l)
    (p0 := 0) (p1 := 0) (p2 := u) (p3 := v) (q0 := p) (q1 := q) (q2 := 0) (q3 := 0) h1 h
    ⟨n6, n2.symm, n4.symm, n3.symm, n5.symm, n1⟩ (by linarith) ⟨le_rfl, le_rfl, hu.le, hv.le⟩
    ⟨hp.le, hq.le, le_rfl, le_rfl⟩ ⟨zero_mul _, zero_mul _, mul_zero _, mul_zero _⟩ (by module)
    ?_ ?_ fun c' h' => ?_
  · rw [h.a _ _ n2, h.a _ _ n4, t.y, t.z]
    linear_combination (norm := module) (-1 : ℝ) • e1
  · have := h.n2 n3.symm n5.symm hu hv
    intro z
    apply this
    rw [h.a _ _ n3, h.a _ _ n5]
    linear_combination (norm := module) (-1 : ℝ) • z
  · refine op (i := l) (j := i) (k := k) (l := j) (p := 1) h1 h'
      ⟨n3.symm, n6.symm, n5.symm, n2, n1, n4.symm⟩ hu.le one_pos (q := v) (r := 0) (s := 0)
      hv.le le_rfl le_rfl ?_
    rw [up2 _ _ n6, up3 (a := l) (b := i), up3 (a := l) (b := j), h.a _ _ n3, h.a _ _ n5]
    · module
    · exact fun z => n6 z.1.symm
    · exact fun z => n4 z.2
    · exact fun z => n6 z.1.symm
    · exact fun z => n2 z.2

theorem t4 (h1 : H1 e S) (h : Hs e S L c) (t : Tr L i j k l A B C u v w p q r) (hu : 0 < u)
    (hv : 0 < v) (hw : w < 0) (hq : q < 0) (hr : 0 < r) :
    Gl e S (S.card - 4 + (S.card - 4)) c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  have e1 := t.g
  have e2 : p = -q - r := by linarith [t.s]
  rw [e2] at e1
  have ps : 0 < -w / r := div_pos (by linarith) hr
  have z1 : ∀ X : W, r • X + (-w) • L k l = 0 → -X = (-w / r) • L k l := by
    intro X hX
    have r0 := hr.ne'
    have : X = -((-w / r) • L k l) := by
      apply smul_right_injective W r0
      show r • X = r • -((-w / r) • L k l)
      rw [smul_neg, smul_smul, mul_div_cancel₀ _ r0]
      exact eq_neg_of_add_eq_zero_left hX
    rw [this, neg_neg]
  by_cases o1 : r • L i k + (-w) • L k l = 0
  · refine pe h n2.symm n6 n3 ps ?_ _
    rw [h.a _ _ n2]
    exact z1 _ o1
  by_cases o2 : r • L j k + (-w) • L k l = 0
  · refine pe h n4.symm n6 n5 ps ?_ _
    rw [h.a _ _ n4]
    exact z1 _ o2
  refine rp1 (i := i) (j := l) (k := j) (l := k) (f := u) (U := r • L i k + (-w) • L k l)
    (p0 := 0) (p1 := r) (p2 := 0) (p3 := -w) (q0 := -q) (q1 := 0) (q2 := v) (q3 := 0) h1 h
    ⟨n3, n1, n2, n5.symm, n6.symm, n4⟩ hu.le ⟨le_rfl, hr.le, le_rfl, by linarith⟩
    ⟨by linarith, le_rfl, hv.le, le_rfl⟩ ⟨zero_mul _, mul_zero _, zero_mul _, mul_zero _⟩
    (by module) ?_ o1 fun c1 g1 => ?_
  · rw [t.x, t.y]
    linear_combination (norm := module) e1
  have a1 : ∀ m n, ¬(m = i ∧ n = l) → ¬(m = l ∧ n = i) →
      up L i l (r • L i k + -w • L k l) m n = L m n := fun m n x y => up3 _ _ x y
  refine rp1 (n := 0) (i := j) (j := l) (k := i) (l := k) (f := 0)
    (U := r • L j k + (-w) • L k l)
    (p0 := 0) (p1 := r) (p2 := 0) (p3 := -w) (q0 := r) (q1 := 0) (q2 := 1) (q3 := 0) h1 g1
    ⟨n5, n1.symm, n4, n3.symm, n6.symm, n2⟩ le_rfl ⟨le_rfl, hr.le, le_rfl, by linarith⟩
    ⟨hr.le, le_rfl, zero_le_one, le_rfl⟩ ⟨zero_mul _, mul_zero _, zero_mul _, mul_zero _⟩
    ?_ ?_ o2 fun c2 g2 => ?_
  · rw [up1, a1 j i (fun x => n3 x.2) (fun x => n5 x.1),
      a1 j k (fun x => n6 x.2) (fun x => n5 x.1), a1 k l (fun x => n2 x.1.symm) (fun x => n6 x.1)]
    module
  · rw [up1, a1 j i (fun x => n3 x.2) (fun x => n5 x.1),
      a1 j k (fun x => n6 x.2) (fun x => n5 x.1), a1 k l (fun x => n2 x.1.symm) (fun x => n6 x.1),
      h.a _ _ n1, t.x, t.y, t.z]
    module
  · refine ⟨0, le_rfl, c2, Pt.z g2.o, Or.inr (Or.inr ?_)⟩
    refine sf g2 t.d (fun m => if m = i then r • A else if m = j then r • B else
      if m = k then r • C else r • C + w • L k l) ?_
    rintro m n (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨r, hr, ?_⟩
      rw [up3, up3]
      · simp only [n1.symm, ite_true, ite_false, t.x]
        module
      all_goals tauto
    · refine ⟨r, hr, ?_⟩
      rw [up3, up3]
      · simp only [n2.symm, n4.symm, ite_true, ite_false, t.y]
        module
      all_goals tauto
    · refine ⟨1, one_pos, ?_⟩
      rw [up3, up1]
      · simp only [n3.symm, n5.symm, n6.symm, ite_true, ite_false, t.y]
        module
      all_goals tauto
    · refine ⟨r, hr, ?_⟩
      rw [up3, up3]
      · simp only [n1.symm, n2.symm, n4.symm, ite_true, ite_false, t.z]
        module
      all_goals tauto
    · refine ⟨1, one_pos, ?_⟩
      rw [up1]
      simp only [n1.symm, n3.symm, n5.symm, n6.symm, ite_true, ite_false, t.z]
      module
    · refine ⟨-w, by linarith, ?_⟩
      rw [up3, up3]
      · simp only [n2.symm, n3.symm, n4.symm, n5.symm, n6.symm, ite_true, ite_false]
        module
      all_goals tauto

theorem t5 (h1 : H1 e S) (h : Hs e S L c) (t : Tr L i j k l A B C u v w p q r) (hu : 0 < u)
    (hv : 0 < v) (hw : w ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Gl e S (S.card - 4 + (S.card - 4)) c := by
  have s := t.s
  have a := h.a
  have le : S.card - 4 ≤ S.card - 4 + (S.card - 4) := Nat.le_add_right _ _
  rcases lt_or_gt_of_ne hw with w0 | w0
  · rcases lt_or_gt_of_ne hr with r0 | r0
    · rcases lt_or_gt_of_ne hp with p0 | p0
      · exact (t2 h1 h (t.x' a) hv hu w0 p0 r0).w le
      · rcases lt_or_gt_of_ne hq with q0 | q0
        · exact (t2 h1 h t hu hv w0 q0 r0).w le
        · exact t3 h1 h t hu hv w0 p0 q0
    · rcases lt_or_gt_of_ne hq with q0 | q0
      · exact t4 h1 h t hu hv w0 q0 r0
      · exact t4 h1 h (t.x' a) hv hu w0 (by linarith) r0
  · rcases lt_or_gt_of_ne hq with q0 | q0
    · rcases lt_or_gt_of_ne hr with r0 | r0
      · exact (t1 h1 h ((t.y' a).x' a) w0 hu hv (by linarith) q0).w le
      · exact (t1 h1 h (t.y' a) hu w0 hv r0 q0).w le
    · rcases lt_or_gt_of_ne hr with r0 | r0
      · exact (t1 h1 h t hu hv w0 q0 r0).w le
      · exact (t1 h1 h ((t.x' a).y' a) hv w0 hu r0 (by linarith)).w le

theorem t6 (h1 : H1 e S) (h : Hs e S L c) (t : Tr L i j k l A B C u v w p q r) (hu : u ≠ 0)
    (hv : v ≠ 0) (hw : w ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Gl e S (S.card - 4 + (S.card - 4)) c := by
  have a := h.a
  have nz : ∀ {x : ℝ}, x ≠ 0 → -x ≠ 0 := fun h => neg_ne_zero.2 h
  have nn : ∀ {x : ℝ}, x < 0 → 0 < -x := fun h => neg_pos.2 h
  rcases lt_or_gt_of_ne hu with u0 | u0
  · rcases lt_or_gt_of_ne hv with v0 | v0
    · exact t5 h1 h t.n (nn u0) (nn v0) (nz hw) (nz hp) (nz hq) (nz hr)
    · rcases lt_or_gt_of_ne hw with w0 | w0
      · exact t5 h1 h (t.n.y' a) (nn u0) (nn w0) (nz hv) (nz hp) (nz hr) (nz hq)
      · exact t5 h1 h ((t.x' a).y' a) v0 w0 hu hq hr hp
  · rcases lt_or_gt_of_ne hv with v0 | v0
    · rcases lt_or_gt_of_ne hw with w0 | w0
      · exact t5 h1 h ((t.n.x' a).y' a) (nn v0) (nn w0) (nz hu) (nz hq) (nz hr) (nz hp)
      · exact t5 h1 h (t.y' a) u0 w0 hv hp hr hq
    · exact t5 h1 h t u0 v0 hw hp hq hr

end A

end

end PG.Fa
