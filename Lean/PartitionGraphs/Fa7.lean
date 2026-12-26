import PartitionGraphs.Fa6

namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℝ W]
variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {L : Fin 4 → Fin 4 → W} {c : V → Fin 4}
  {i j k l : Fin 4} {p q r s A B C H : ℝ}

def N4 (p q r s : ℝ) : Prop := p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0

def Sm (p q r s : ℝ) : Prop := (0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s) ∨ (p < 0 ∧ q < 0 ∧ r < 0 ∧ s < 0)

theorem mxm (d : Module.finrank ℝ W = 4) (g : Gd L) (o : Dq i j k l) :
    ∃ p q r s A B C H, Mx L i j k l p q r s A B C H ∧ N4 p q r s := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, m1, m2, m3, m4, m5, m6⟩ := nd i j k l o
  have b := f4 g (a1 := i) (b1 := k) (a2 := i) (b2 := l) (a3 := k) (b3 := j) (a4 := l) (b4 := j)
    ⟨m1, m2, m3, m4, m5, m6⟩
  obtain ⟨p, q, r, s, x⟩ := f6 d b (L i j)
  obtain ⟨A, B, C, H, y⟩ := f6 d b (L k l)
  have p0 : p ≠ 0 := fun z => one_ne_zero (f5 (f4 g (a1 := i) (b1 := j) (a2 := i) (b2 := l)
    (a3 := k) (b3 := j) (a4 := l) (b4 := j) ⟨n3, n4, n5, m4, m5, m6⟩)
    (x := (1 : ℝ)) (y := -q) (z := -r) (w := -s) (by rw [x, z]; module)).1
  have q0 : q ≠ 0 := fun z => one_ne_zero (f5 (f4 g (a1 := i) (b1 := j) (a2 := i) (b2 := k)
    (a3 := k) (b3 := j) (a4 := l) (b4 := j) ⟨n2, n4, n5, m2, m3, m6⟩)
    (x := (1 : ℝ)) (y := -p) (z := -r) (w := -s) (by rw [x, z]; module)).1
  have r0 : r ≠ 0 := fun z => one_ne_zero (f5 (f4 g (a1 := i) (b1 := j) (a2 := i) (b2 := k)
    (a3 := i) (b3 := l) (a4 := l) (b4 := j) ⟨n2, n3, n5, m1, m3, m5⟩)
    (x := (1 : ℝ)) (y := -p) (z := -q) (w := -s) (by rw [x, z]; module)).1
  have s0 : s ≠ 0 := fun z => one_ne_zero (f5 (f4 g (a1 := i) (b1 := j) (a2 := i) (b2 := k)
    (a3 := i) (b3 := l) (a4 := k) (b4 := j) ⟨n2, n3, n4, m1, m2, m4⟩)
    (x := (1 : ℝ)) (y := -p) (z := -q) (w := -r) (by rw [x, z]; module)).1
  refine ⟨p, q, r, s, A, B, C, H, ⟨o, x, y, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩, p0, q0, r0, s0⟩
  · exact one_ne_zero (f5 (f4 g (a1 := k) (b1 := l) (a2 := i) (b2 := l)
      (a3 := k) (b3 := j) (a4 := l) (b4 := j) ⟨n7, n8, n9, m4, m5, m6⟩)
      (x := (1 : ℝ)) (y := -B) (z := -C) (w := -H) (by rw [y, z]; module)).1
  · exact one_ne_zero (f5 (f4 g (a1 := k) (b1 := l) (a2 := i) (b2 := k)
      (a3 := k) (b3 := j) (a4 := l) (b4 := j) ⟨n6, n8, n9, m2, m3, m6⟩)
      (x := (1 : ℝ)) (y := -A) (z := -C) (w := -H) (by rw [y, z]; module)).1
  · exact one_ne_zero (f5 (f4 g (a1 := k) (b1 := l) (a2 := i) (b2 := k)
      (a3 := i) (b3 := l) (a4 := l) (b4 := j) ⟨n6, n7, n9, m1, m3, m5⟩)
      (x := (1 : ℝ)) (y := -A) (z := -B) (w := -H) (by rw [y, z]; module)).1
  · exact one_ne_zero (f5 (f4 g (a1 := k) (b1 := l) (a2 := i) (b2 := k)
      (a3 := i) (b3 := l) (a4 := k) (b4 := j) ⟨n6, n7, n8, m1, m2, m4⟩)
      (x := (1 : ℝ)) (y := -A) (z := -B) (w := -C) (by rw [y, z]; module)).1
  · refine p0 (neg_eq_zero.1 (f5 (f4 g (a1 := i) (b1 := j) (a2 := k) (b2 := l) (a3 := i) (b3 := l)
      (a4 := l) (b4 := j) ⟨n1, n3, n5, n7, n9, m5⟩) (x := A) (y := -p) (z := B * p - A * q)
      (w := H * p - A * s) ?_).2.1)
    rw [x, y]
    linear_combination (norm := module) -z • L k j
  · refine q0 (neg_eq_zero.1 (f5 (f4 g (a1 := i) (b1 := j) (a2 := k) (b2 := l) (a3 := i) (b3 := k)
      (a4 := k) (b4 := j) ⟨n1, n2, n4, n6, n8, m2⟩) (x := B) (y := -q) (z := A * q - B * p)
      (w := C * q - B * r) ?_).2.1)
    rw [x, y]
    linear_combination (norm := module) -z • L l j
  · refine p0 (neg_eq_zero.1 (f5 (f4 g (a1 := i) (b1 := j) (a2 := k) (b2 := l) (a3 := k) (b3 := j)
      (a4 := l) (b4 := j) ⟨n1, n4, n5, n8, n9, m6⟩) (x := A) (y := -p) (z := C * p - A * r)
      (w := H * p - A * s) ?_).2.1)
    rw [x, y]
    linear_combination (norm := module) -z • L i l
  · refine r0 (neg_eq_zero.1 (f5 (f4 g (a1 := i) (b1 := j) (a2 := k) (b2 := l) (a3 := i) (b3 := k)
      (a4 := i) (b4 := l) ⟨n1, n2, n3, n6, n7, m1⟩) (x := C) (y := -r) (z := A * r - C * p)
      (w := B * r - C * q) ?_).2.1)
    rw [x, y]
    linear_combination (norm := module) -z • L l j

theorem Mx.z (t : Mx L i j k l p q r s A B C H) (n : N4 p q r s) (a : An L) :
    Mx L k l i j (-A) C B (-H) (-p) r q (-s) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := t.d
  refine ⟨⟨n6, n2.symm, n4.symm, n3.symm, n5.symm, n1⟩, ?_, ?_, neg_ne_zero.2 n.1, n.2.2.1, n.2.1,
    neg_ne_zero.2 n.2.2.2, fun z => t.o (by linarith), fun z => t.t (by linarith),
    fun z => t.m (by linarith), fun z => t.n (by linarith)⟩
  · rw [a _ _ n2, a _ _ n5.symm, t.y]
    module
  · rw [a _ _ n2, a _ _ n5.symm, t.x]
    module

theorem sg {p q r s A B C H p' q' r' s' : ℝ} (h1 : Sm p q r s) (h2 : Sm (-A) C B (-H))
    (h3 : Sm p' q' r' s') (e1 : p' * q + q' = s' * B) (e2 : p' * r = r' + s' * C)
    (e3 : p' * s = s' * H) : False := by
  rcases h1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
  rcases h2 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
  rcases h3 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
  · nlinarith [mul_pos c1 a4, mul_pos c4 b4]
  · nlinarith [mul_pos_of_neg_of_neg c1 (neg_lt_zero.2 a4), mul_neg_of_neg_of_pos c4 b4,
      mul_neg_of_neg_of_pos c1 a4]
  · nlinarith [mul_neg_of_pos_of_neg c4 b3, mul_pos c1 a2]
  · nlinarith [mul_neg_of_neg_of_pos c1 a3, mul_pos_of_neg_of_neg c4 b2]
  · nlinarith [mul_neg_of_pos_of_neg c1 a3, mul_pos c4 b2]
  · nlinarith [mul_pos_of_neg_of_neg c1 a2, mul_neg_of_neg_of_pos c4 b3]
  · nlinarith [mul_neg_of_pos_of_neg c1 a4, mul_neg_of_pos_of_neg c4 b4]
  · nlinarith [mul_pos_of_neg_of_neg c1 a4, mul_pos_of_neg_of_neg c4 b4]

theorem w7 (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H) (n : N4 p q r s)
    (o : ¬Sm p q r s) : Gl e S (S.card - 4 + (S.card - 4 + (S.card - 4))) c :=
  w6 h1 h t n.1 n.2.1 n.2.2.1 n.2.2.2 (fun z => o (Or.inl z)) fun z => o (Or.inr z)

theorem w8 (d : Module.finrank ℝ W = 4) (h1 : H1 e S) (h : Hs e S L c) (g : Gd L) :
    Gl e S (S.card - 4 + (S.card - 4 + (S.card - 4))) c := by
  have d1 : Dq 0 1 2 3 := by decide
  have d2 : Dq 0 2 1 3 := by decide
  obtain ⟨p, q, r, s, A, B, C, H, t, n⟩ := mxm d g d1
  by_cases o1 : Sm p q r s
  swap
  · exact w7 h1 h t n o1
  by_cases o2 : Sm (-A) C B (-H)
  swap
  · exact w7 h1 h (t.z n h.a) ⟨neg_ne_zero.2 t.a, t.c, t.b, neg_ne_zero.2 t.h⟩ o2
  obtain ⟨p', q', r', s', A', B', C', H', t', n'⟩ := mxm d g d2
  by_cases o3 : Sm p' q' r' s'
  swap
  · exact w7 h1 h t' n' o3
  exfalso
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, m1, m2, m3, m4, m5, m6⟩ := nd 0 1 2 3 d1
  have b := f4 g (a1 := 0) (b1 := 2) (a2 := 0) (b2 := 3) (a3 := 2) (b3 := 1) (a4 := 3) (b4 := 1)
    ⟨m1, m2, m3, m4, m5, m6⟩
  have x := t'.x
  rw [h.a 2 1 (by decide), h.a 2 3 (by decide), t.x, t.y] at x
  obtain ⟨_, y1, y2, y3⟩ := f5 b (x := p' * p - s' * A - 1) (y := p' * q + q' - s' * B)
    (z := p' * r - r' - s' * C) (w := p' * s - s' * H) (by
      linear_combination (norm := module) (-1 : ℝ) • x)
  exact sg o1 o2 o3 (by linarith) (by linarith) (by linarith)

theorem w9 (d : Module.finrank ℝ W = 4) (h1 : H1 e S) (h : Ok e S c) :
    Gl e S (3 * (S.card - 4)) c := by
  obtain ⟨L, a, b⟩ := ge d h
  exact (w8 d h1 a b).w (by omega)

end A

end

end PG.Fa
