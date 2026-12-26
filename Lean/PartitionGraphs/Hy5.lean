import PartitionGraphs.Hy4

namespace PG.Hy

noncomputable section

variable {W : Type} [AddCommGroup W] [Module ℝ W]

theorem tr {u x y z w : W} {D m a b c e k l n o : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hn : 0 < n) (ho : 0 < o) (hD : D ≠ 0)
    (h : D • (m • u) = a • (k • x) + b • (l • y) + c • (n • z) + e • (o • w))
    (F : ∀ c : Fin 4 → ℝ, u = c 0 • x + c 1 • y + c 2 • z + c 3 • w →
      (Finset.univ.filter fun t => 0 < c t).card ≠ 1 ∧
      (Finset.univ.filter fun t => 0 < c t).card ≠ 2) :
    (0 < D → Nn a b c e) ∧ (D < 0 → Nn (-a) (-b) (-c) (-e)) := by
  have hq : D * m ≠ 0 := mul_ne_zero hD hm.ne'
  have g : u = (a * k / (D * m)) • x + (b * l / (D * m)) • y + (c * n / (D * m)) • z +
      (e * o / (D * m)) • w := by
    apply smul_right_injective W hq
    show (D * m) • u = (D * m) • _
    have q : ∀ r : ℝ, D * m * (r / (D * m)) = r := fun r => by field_simp
    rw [mul_smul, h]
    simp only [smul_add, smul_smul, q]
  have r := nn_o (F ![a * k / (D * m), b * l / (D * m), c * n / (D * m), e * o / (D * m)] g)
  have p : 0 < D → ∀ a k : ℝ, 0 < k → (0 < a * k / (D * m) ↔ 0 < a) := fun d a k hk => by
    rw [div_pos_iff_of_pos_right (mul_pos d hm), mul_pos_iff_of_pos_right hk]
  have p' : D < 0 → ∀ a k : ℝ, 0 < k → (0 < a * k / (D * m) ↔ 0 < -a) := fun d a k hk => by
    have v : a * k / (D * m) = -a * k / (-D * m) := by
      rw [neg_mul, neg_mul, neg_div_neg_eq]
    rw [v, div_pos_iff_of_pos_right (mul_pos (by linarith) hm), mul_pos_iff_of_pos_right hk]
  exact ⟨fun d => nn_c r (p d a k hk) (p d b l hl) (p d c n hn) (p d e o ho),
    fun d => nn_c r (p' d a k hk) (p' d b l hl) (p' d c n hn) (p' d e o ho)⟩

def nm (e : Fin 4 × Fin 4) : Fin 4 × Fin 4 := if e.1 < e.2 then e else (e.2, e.1)

def Ok (s : Fin 4 → Fin 4 × Fin 4) : Prop :=
  (∀ t, (s t).1 ≠ (s t).2) ∧ Function.Injective fun t => nm (s t)

instance (s : Fin 4 → Fin 4 × Fin 4) : Decidable (Ok s) := by
  unfold Ok
  infer_instance

theorem li {L : Fin 4 → Fin 4 → W} (n : ∀ i j, L j i = -L i j)
    (I : ∀ s : Fin 4 → Fin 4 × Fin 4, (∀ t, (s t).1 < (s t).2) → Function.Injective s →
      LinearIndependent ℝ fun t => L (s t).1 (s t).2) {s : Fin 4 → Fin 4 × Fin 4}
    (h : Ok s) : LinearIndependent ℝ fun t => L (s t).1 (s t).2 := by
  have a := I (fun t => nm (s t)) (fun t => by
    show (nm (s t)).1 < (nm (s t)).2
    unfold nm
    split_ifs with c
    · exact c
    · exact lt_of_le_of_ne (not_lt.1 c) (h.1 t).symm) h.2
  have b := a.units_smul fun t => if (s t).1 < (s t).2 then 1 else -1
  convert b using 1
  funext t
  show L (s t).1 (s t).2 = (if (s t).1 < (s t).2 then (1 : ℝˣ) else -1) •
    L (nm (s t)).1 (nm (s t)).2
  unfold nm
  split_ifs with c
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact n _ _

theorem rl {L : Fin 4 → Fin 4 → W} (n : ∀ i j, L j i = -L i j)
    (I : ∀ s : Fin 4 → Fin 4 × Fin 4, (∀ t, (s t).1 < (s t).2) → Function.Injective s →
      LinearIndependent ℝ fun t => L (s t).1 (s t).2) (s : Fin 4 → Fin 4 × Fin 4)
    (h : Ok s) (a b c e : ℝ) (z : a • L (s 0).1 (s 0).2 + b • L (s 1).1 (s 1).2 +
      c • L (s 2).1 (s 2).2 + e • L (s 3).1 (s 3).2 = 0) : a = 0 := by
  have q := Fintype.linearIndependent_iff.1 (li n I h) ![a, b, c, e]
    (by rw [Fin.sum_univ_four]; exact z) 0
  exact q

theorem ok : ∀ i j a b : Fin 4, i ≠ j → a ≠ i → a ≠ j → b ≠ i → b ≠ j → a ≠ b →
    Ok ![(i, a), (i, b), (a, j), (b, j)] ∧ Ok ![(i, j), (i, b), (a, j), (b, j)] ∧
    Ok ![(i, j), (i, a), (a, j), (b, j)] ∧ Ok ![(i, j), (i, a), (i, b), (b, j)] ∧
    Ok ![(i, j), (i, a), (i, b), (a, j)] ∧ Ok ![(a, b), (i, j), (i, b), (a, j)] ∧
    Ok ![(a, b), (i, j), (i, a), (b, j)] ∧ Ok ![(a, b), (i, j), (i, b), (b, j)] ∧
    Ok ![(a, b), (i, j), (i, a), (a, j)] := by decide +kernel

theorem ky {L : Fin 4 → Fin 4 → W} (n : ∀ i j, L j i = -L i j)
    (I : ∀ s : Fin 4 → Fin 4 × Fin 4, (∀ t, (s t).1 < (s t).2) → Function.Injective s →
      LinearIndependent ℝ fun t => L (s t).1 (s t).2)
    (F : ∀ i j a b : Fin 4, i ≠ j → a ≠ i → a ≠ j → b ≠ i → b ≠ j → a ≠ b → ∀ c : Fin 4 → ℝ,
      L i j = c 0 • L i a + c 1 • L i b + c 2 • L a j + c 3 • L b j →
      (Finset.univ.filter fun t => 0 < c t).card ≠ 1 ∧
      (Finset.univ.filter fun t => 0 < c t).card ≠ 2)
    {i j a b : Fin 4} (ij : i ≠ j) (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j)
    (ab : a ≠ b) {A B C H s k l m o : ℝ} (hs : s = 1 ∨ s = -1) (hk : 0 < k) (hl : 0 < l)
    (hm : 0 < m) (ho : 0 < o)
    (hx : L i j = s • (k • L i a + l • L i b + m • L a j + o • L b j))
    (hy : L a b = A • (k • L i a) + B • (l • L i b) + C • (m • L a j) + H • (o • L b j)) :
    False := by
  obtain ⟨-, -, -, -, -, o1, o2, o3, o4⟩ := ok i j a b ij ai aj bi bj ab
  have ss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have es : ∀ (t : ℝ) (v : W), (-(s * t)) • (s • v) = (-t) • v := fun t v => by
    rw [smul_smul, show -(s * t) * s = -(s * s * t) by ring, ss, one_mul]
  have ah : A ≠ H := by
    intro h
    refine one_ne_zero (rl n I _ o1 1 (-(s * A)) ((A - B) * l) ((A - C) * m) ?_)
    show (1 : ℝ) • L a b + (-(s * A)) • L i j + ((A - B) * l) • L i b + ((A - C) * m) • L a j = 0
    rw [hx, hy, es, ← h]
    module
  have bc : B ≠ C := by
    intro h
    refine one_ne_zero (rl n I _ o2 1 (-(s * B)) ((B - A) * k) ((B - H) * o) ?_)
    show (1 : ℝ) • L a b + (-(s * B)) • L i j + ((B - A) * k) • L i a + ((B - H) * o) • L b j = 0
    rw [hx, hy, es, ← h]
    module
  have ac : A ≠ C := by
    intro h
    refine one_ne_zero (rl n I _ o3 1 (-(s * A)) ((A - B) * l) ((A - H) * o) ?_)
    show (1 : ℝ) • L a b + (-(s * A)) • L i j + ((A - B) * l) • L i b + ((A - H) * o) • L b j = 0
    rw [hx, hy, es, ← h]
    module
  have bh : B ≠ H := by
    intro h
    refine one_ne_zero (rl n I _ o4 1 (-(s * B)) ((B - A) * k) ((B - C) * m) ?_)
    show (1 : ℝ) • L a b + (-(s * B)) • L i j + ((B - A) * k) • L i a + ((B - C) * m) • L a j = 0
    rw [hx, hy, es, ← h]
    module
  have h1 := tr hk one_pos hl hm one_pos (sub_ne_zero.2 ah) (a := -(s * H)) (b := H - B)
    (c := C - H) (e := -1) (by
      rw [n a j, n a b, smul_neg, one_smul, one_smul, hx, hy]
      exact r1 _ _ _ _ A B C H s ss) (F i a j b ai.symm ij.symm aj.symm bi ab.symm bj.symm)
  have h2 := tr hl one_pos hk ho one_pos (sub_ne_zero.2 bc) (a := -(s * C)) (b := C - A)
    (c := H - C) (e := 1) (by
      rw [n b j, smul_neg, one_smul, one_smul, one_smul, hx, hy]
      exact r2 _ _ _ _ A B C H s ss) (F i b j a bi.symm ij.symm bj.symm ai ab aj.symm)
  have h3 := tr hm hk one_pos one_pos ho (sub_ne_zero.2 bc.symm) (a := A - B) (b := 1)
    (c := -(s * B)) (e := B - H) (by
      rw [n i a, smul_neg, one_smul, one_smul, one_smul, hx, hy,
        r3 (k • L i a) (l • L i b) (m • L a j) (o • L b j) A B C H s ss]
      module) (F a j i b aj ai.symm ij ab.symm bj bi.symm)
  have h4 := tr ho hl one_pos one_pos hm (sub_ne_zero.2 ah.symm) (a := B - A) (b := -1)
    (c := -(s * A)) (e := A - C) (by
      rw [n i b, n a b, smul_neg, one_smul, one_smul, hx, hy,
        r4 (k • L i a) (l • L i b) (m • L a j) (o • L b j) A B C H s ss]
      module) (F b j i a bj bi.symm ij ab aj ai.symm)
  have h5 := (tr one_pos hk hm hl ho one_ne_zero (a := -A) (b := C) (c := B) (e := -H) (by
      rw [n i a, n b j, one_smul, one_smul, hy]
      module) (F a b i j ab ai.symm bi.symm aj.symm bj.symm ij)).1 one_pos
  exact pl hs ah bc ac bh h1 h2 h3 h4 h5

end

end PG.Hy

theorem PG.p41 : PG.P41 := by
  intro W _ _ L fr n I F i j a b ij ai aj bi bj ab c hc
  obtain ⟨o0, o1, o2, o3, o4, -⟩ := PG.Hy.ok i j a b ij ai aj bi bj ab
  have c0 : c 0 ≠ 0 := by
    intro h
    refine one_ne_zero (PG.Hy.rl n I _ o1 1 (-c 1) (-c 2) (-c 3) ?_)
    show (1 : ℝ) • L i j + (-c 1) • L i b + (-c 2) • L a j + (-c 3) • L b j = 0
    rw [hc, h]
    module
  have c1 : c 1 ≠ 0 := by
    intro h
    refine one_ne_zero (PG.Hy.rl n I _ o2 1 (-c 0) (-c 2) (-c 3) ?_)
    show (1 : ℝ) • L i j + (-c 0) • L i a + (-c 2) • L a j + (-c 3) • L b j = 0
    rw [hc, h]
    module
  have c2 : c 2 ≠ 0 := by
    intro h
    refine one_ne_zero (PG.Hy.rl n I _ o3 1 (-c 0) (-c 1) (-c 3) ?_)
    show (1 : ℝ) • L i j + (-c 0) • L i a + (-c 1) • L i b + (-c 3) • L b j = 0
    rw [hc, h]
    module
  have c3 : c 3 ≠ 0 := by
    intro h
    refine one_ne_zero (PG.Hy.rl n I _ o4 1 (-c 0) (-c 1) (-c 2) ?_)
    show (1 : ℝ) • L i j + (-c 0) • L i a + (-c 1) • L i b + (-c 2) • L a j = 0
    rw [hc, h]
    module
  have sp := (PG.Hy.li n I o0).span_eq_top_of_card_eq_finrank (by rw [fr, Fintype.card_fin])
  have hy : L a b ∈ Submodule.span ℝ (Set.range fun t : Fin 4 =>
      L ((![(i, a), (i, b), (a, j), (b, j)] : Fin 4 → Fin 4 × Fin 4) t).1
        ((![(i, a), (i, b), (a, j), (b, j)] : Fin 4 → Fin 4 × Fin 4) t).2) := by
    rw [sp]
    exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  rw [Fin.sum_univ_four] at hg
  have hg' : g 0 • L i a + g 1 • L i b + g 2 • L a j + g 3 • L b j = L a b := hg
  have z : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * c 0 → 0 < s * c 1 → 0 < s * c 2 →
      0 < s * c 3 → False := by
    intro s hs p0 p1 p2 p3
    have ss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have q : ∀ u v : ℝ, 0 < s * v → u / (s * v) * (s * v) = u := fun u v h =>
      div_mul_cancel₀ u h.ne'
    refine PG.Hy.ky n I F ij ai aj bi bj ab (A := g 0 / (s * c 0)) (B := g 1 / (s * c 1))
      (C := g 2 / (s * c 2)) (H := g 3 / (s * c 3)) hs p0 p1 p2 p3 ?_ ?_
    · simp only [smul_add, smul_smul, ← mul_assoc, ss, one_mul]
      exact hc
    · rw [smul_smul, smul_smul, smul_smul, smul_smul, q _ _ p0, q _ _ p1, q _ _ p2, q _ _ p3]
      exact hg'.symm
  have f := PG.Hy.nn_o (F i j a b ij ai aj bi bj ab c hc)
  rw [PG.Hy.cd]
  have t1 : ¬(0 < c 0 ∧ 0 < c 1 ∧ 0 < c 2 ∧ 0 < c 3) := fun h =>
    z 1 (Or.inl rfl) (by linarith [h.1]) (by linarith [h.2.1]) (by linarith [h.2.2.1])
      (by linarith [h.2.2.2])
  have t2 : ¬(¬0 < c 0 ∧ ¬0 < c 1 ∧ ¬0 < c 2 ∧ ¬0 < c 3) := by
    rintro ⟨h0, h1, h2, h3⟩
    have k0 := lt_of_le_of_ne (not_lt.1 h0) c0
    have k1 := lt_of_le_of_ne (not_lt.1 h1) c1
    have k2 := lt_of_le_of_ne (not_lt.1 h2) c2
    have k3 := lt_of_le_of_ne (not_lt.1 h3) c3
    exact z (-1) (Or.inr rfl) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [PG.Hy.Nn] at f
  by_cases a0 : 0 < c 0 <;> by_cases a1 : 0 < c 1 <;> by_cases a2 : 0 < c 2 <;>
    by_cases a3 : 0 < c 3 <;> simp [a0, a1, a2, a3] at f t1 t2 ⊢

