import PartitionGraphs.Gc2

namespace PG.Gc

noncomputable section

abbrev V3 := Fin 3 → ℝ

def cc : Fin 3 → ℝ → V3
  | 0, x => ![x, 0, 0]
  | 1, x => ![0, x, 0]
  | 2, x => ![0, 0, x]

def uu : Fin 3 → ℝ → V3
  | 0, x => ![0, 1, 2 * x]
  | 1, x => ![2 * x, 0, 1]
  | 2, x => ![1, 2 * x, 0]

def ee : Fin 3 → V3
  | 0 => ![0, 0, 1]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]

def oo (h : ℝ) : V3 := ![h, h, h]

def sg : V3 →ₗ[ℝ] V3 where
  toFun v := ![v 2, v 0, v 1]
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' r v := by ext i; fin_cases i <;> rfl

theorem sg3 (v : V3) : sg (sg (sg v)) = v := by ext i; fin_cases i <;> rfl

theorem sgc (a : Fin 3) (x : ℝ) : sg (cc a x) = cc (a + 1) x := by
  fin_cases a <;> (ext i; fin_cases i <;> rfl)

theorem sgu (a : Fin 3) (x : ℝ) : sg (uu a x) = uu (a + 1) x := by
  fin_cases a <;> (ext i; fin_cases i <;> rfl)

theorem sge (a : Fin 3) : sg (ee a) = ee (a + 1) := by
  fin_cases a <;> (ext i; fin_cases i <;> rfl)

theorem sgo (h : ℝ) : sg (oo h) = oo h := by
  ext i; fin_cases i <;> rfl

theorem ve {v w : V3} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i; fin_cases i <;> assumption

def Tr (p q r : V3) : Prop := ∀ v : V3, ∃ A B C : ℝ, v = A • p + B • q + C • r

theorem Tr.g {p q r : V3} (h : Tr p q r) : Tr (sg p) (sg q) (sg r) := by
  intro v
  obtain ⟨A, B, C, e⟩ := h (sg (sg v))
  refine ⟨A, B, C, ?_⟩
  rw [← sg3 v, e]
  simp only [map_add, map_smul]

theorem td {p q r : V3} (D : p 0 * (q 1 * r 2 - q 2 * r 1) - q 0 * (p 1 * r 2 - p 2 * r 1) +
    r 0 * (p 1 * q 2 - p 2 * q 1) ≠ 0) : Tr p q r := by
  intro v
  refine ⟨(v 0 * (q 1 * r 2 - q 2 * r 1) - q 0 * (v 1 * r 2 - v 2 * r 1) +
    r 0 * (v 1 * q 2 - v 2 * q 1)) / (p 0 * (q 1 * r 2 - q 2 * r 1) -
    q 0 * (p 1 * r 2 - p 2 * r 1) + r 0 * (p 1 * q 2 - p 2 * q 1)),
    (p 0 * (v 1 * r 2 - v 2 * r 1) - v 0 * (p 1 * r 2 - p 2 * r 1) +
    r 0 * (p 1 * v 2 - p 2 * v 1)) / (p 0 * (q 1 * r 2 - q 2 * r 1) -
    q 0 * (p 1 * r 2 - p 2 * r 1) + r 0 * (p 1 * q 2 - p 2 * q 1)),
    (p 0 * (q 1 * v 2 - q 2 * v 1) - q 0 * (p 1 * v 2 - p 2 * v 1) +
    v 0 * (p 1 * q 2 - p 2 * q 1)) / (p 0 * (q 1 * r 2 - q 2 * r 1) -
    q 0 * (p 1 * r 2 - p 2 * r 1) + r 0 * (p 1 * q 2 - p 2 * q 1)), ?_⟩
  apply ve <;>
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      eq_div_iff D]
    ring

def Pl (a a' : Fin 3) (x x' t : ℝ) : Prop :=
  ∃ (b : Fin 3) (y : ℝ), (y = 1 ∨ y = -1) ∧ (b ≠ a ∨ y ≠ x) ∧ (b ≠ a' ∨ y ≠ x') ∧
    (∃ r p q : ℝ, 0 < r ∧
      cc a' x' + r • (t • uu a x) + p • uu a' x' = cc b y + q • uu b y) ∧
    Tr (t • uu a x) (uu a' x') (uu b y)

theorem Pl.g {a a' : Fin 3} {x x' t : ℝ} (h : Pl a a' x x' t) : Pl (a + 1) (a' + 1) x x' t := by
  obtain ⟨b, y, h1, h2, h3, ⟨r, p, q, r0, e⟩, h4⟩ := h
  refine ⟨b + 1, y, h1, h2.imp_left fun n z => n (add_right_cancel z),
    h3.imp_left fun n z => n (add_right_cancel z), ⟨r, p, q, r0, ?_⟩, ?_⟩
  · have := congrArg sg e
    simpa only [map_add, map_smul, sgc, sgu] using this
  · simpa only [map_smul, sgu] using h4.g

theorem sn {A C t : ℝ} (a : A ≠ 0) (c : C ≠ 0) (h : t ≠ 0) :
    ∃ y : ℝ, (y = 1 ∨ y = -1) ∧ ∃ r, 0 < r ∧ A * (r * t) = C * y := by
  have n : C / (A * t) ≠ 0 := div_ne_zero c (mul_ne_zero a h)
  rcases lt_or_gt_of_ne n with p | p
  · exact ⟨-1, Or.inr rfl, -(C / (A * t)), by linarith, by field_simp⟩
  · exact ⟨1, Or.inl rfl, C / (A * t), p, by field_simp⟩

theorem ab {x : ℝ} (h : 1 ≤ |x|) : 1 ≤ x ∨ x ≤ -1 := by
  rcases le_abs.1 h with p | p
  · exact Or.inl p
  · exact Or.inr (by linarith)

theorem p0 {x x' t : ℝ} (h' : 1 ≤ |x'|) (n : x ≠ x') (t0 : t ≠ 0) : Pl 0 0 x x' t := by
  have x0 : x' ≠ 0 := by rintro rfl; norm_num at h'
  obtain ⟨y, y1, r, r0, e⟩ := sn (A := 2 * (x - x')) (C := -(3 / 2) * x')
    (mul_ne_zero two_ne_zero (sub_ne_zero.2 n)) (mul_ne_zero (by norm_num) x0) t0
  refine ⟨1, y, y1, Or.inl (by decide), Or.inl (by decide),
    ⟨r, y - r * t, y * x' / 2, r0, ?_⟩, td ?_⟩
  · apply ve
    · rcases y1 with rfl | rfl <;> simp [cc, uu]
    · simp [cc, uu]
    · rcases y1 with rfl | rfl <;> simp [cc, uu] <;> linarith
  · have y0 : y ≠ 0 := by rcases y1 with rfl | rfl <;> norm_num
    have k : 2 * y * t * (2 * (x' - x)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero y0) t0)
        (mul_ne_zero two_ne_zero (sub_ne_zero.2 n.symm))
    convert k using 1
    simp [uu]
    ring

theorem ay {y : ℝ} (h : y = 1 ∨ y = -1) : |y| = 1 ∧ y * y = 1 := by
  rcases h with rfl | rfl <;> norm_num

theorem q0 {x x' t y : ℝ} (h : 1 ≤ |x|) (h' : 1 ≤ |x'|) (t0 : t ≠ 0) (hy : y = 1 ∨ y = -1)
    (p : 0 < y * x * t) : 0 < x' * ((1 + 8 * x' * x * y) * t) := by
  have a : y * x * t = |x| * |t| := by
    rw [← abs_of_pos p, abs_mul, abs_mul, (ay hy).1, one_mul]
  have b : -(|x'| * |t|) ≤ x' * t := by
    rw [← abs_mul]
    exact neg_abs_le _
  have c : 0 < |t| := abs_pos.2 t0
  have d : |x'| * |x'| = x' * x' := abs_mul_abs_self x'
  have e : x' * ((1 + 8 * x' * x * y) * t) = x' * t + 8 * (x' * x') * (y * x * t) := by ring
  rw [e, a, ← d]
  have f : |x'| * |t| ≤ |x'| * |x'| * (|x| * |t|) := by
    calc |x'| * |t| = |x'| * 1 * (1 * |t|) := by ring
      _ ≤ |x'| * |x'| * (|x| * |t|) := by gcongr
  have g : 0 < |x'| * |t| := mul_pos (by linarith) c
  linarith

theorem q1 {A C t : ℝ} (h : 0 < C * (A * t)) : ∃ r, 0 < r ∧ A * (r * t) = C ∧ A ≠ 0 := by
  have a : A ≠ 0 := by rintro rfl; simp at h
  have b : t ≠ 0 := by rintro rfl; simp at h
  have c : C ≠ 0 := by rintro rfl; simp at h
  refine ⟨C / (A * t), ?_, by field_simp, a⟩
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨u, v⟩ | ⟨u, v⟩
  · exact div_pos u v
  · exact div_pos_of_neg_of_neg u v

theorem sy {q : ℝ} (h : q ≠ 0) : ∃ y : ℝ, (y = 1 ∨ y = -1) ∧ 0 < y * q := by
  rcases lt_or_gt_of_ne h with p | p
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

theorem n0 {x : ℝ} (h : 1 ≤ |x|) : x ≠ 0 := by rintro rfl; norm_num at h

theorem p2 {x x' t : ℝ} (h : 1 ≤ |x|) (h' : 1 ≤ |x'|) (t0 : t ≠ 0) : Pl 2 0 x x' t := by
  obtain ⟨y, y1, y2⟩ := sy (mul_ne_zero (n0 h) t0)
  have w := q0 h h' t0 y1 (by linarith)
  obtain ⟨r, r0, e, d⟩ := q1 (A := 1 + 8 * x' * x * y) (C := 3 * x') (t := t) (by linarith)
  refine ⟨1, y, y1, Or.inl (by decide), Or.inl (by decide),
    ⟨r, y - 2 * x * (r * t), y * (x' + r * t) / 2, r0, ?_⟩, td ?_⟩
  · apply ve
    · rcases y1 with rfl | rfl <;> simp [cc, uu]
    · simp [cc, uu]; ring
    · rcases y1 with rfl | rfl <;> simp [cc, uu] <;> linarith
  · convert mul_ne_zero t0 d using 1
    simp [uu]
    ring

theorem p1 {x x' t : ℝ} (h : 1 ≤ |x|) (h' : 1 ≤ |x'|) (t0 : t ≠ 0) : Pl 1 0 x x' t := by
  have m := mul_ne_zero (mul_ne_zero (n0 h') (n0 h)) t0
  rcases lt_or_gt_of_ne m with p | p
  · have k : 1 ≤ |x' * x| := by
      rw [abs_mul]
      nlinarith
    have k1 : 1 ≤ x' ^ 2 := by
      have := sq_abs x'
      nlinarith
    have k2 : 0 < (1 - 4 * x' ^ 2) * ((1 + 8 * x' * x) * t) := by
      have k3 : (1 + 8 * x' * x) * t < 0 := by
        rcases ab k with a | a
        · have : t < 0 := by by_contra c; push Not at c; nlinarith
          exact mul_neg_of_pos_of_neg (by linarith) this
        · have : 0 < t := by by_contra c; push Not at c; nlinarith
          exact mul_neg_of_neg_of_pos (by linarith) this
      exact mul_pos_of_neg_of_neg (by linarith) k3
    obtain ⟨r, r0, e, d⟩ := q1 k2
    refine ⟨2, 1, Or.inl rfl, Or.inl (by decide), Or.inl (by decide),
      ⟨r, 2 * (x' + 2 * x * (r * t)), x' + 2 * x * (r * t), r0, ?_⟩, td ?_⟩
    · apply ve
      · simp [cc, uu]; ring
      · simp [cc, uu]; ring
      · simp [cc, uu]; linarith
    · convert neg_ne_zero.2 (mul_ne_zero t0 d) using 1
      simp [uu]
      ring
  · obtain ⟨y, y1, y2, y3⟩ : ∃ y : ℝ, (y = 1 ∨ y = -1) ∧ y ≠ x ∧
        0 < 3 * x' * (2 * (x - y) * t) := by
      rcases ab h with a | a
      · have b : 0 < x' * t := by by_contra c; push Not at c; nlinarith
        exact ⟨-1, Or.inr rfl, by intro c; linarith, by nlinarith⟩
      · have b : x' * t < 0 := by by_contra c; push Not at c; nlinarith
        exact ⟨1, Or.inl rfl, by intro c; linarith, by nlinarith⟩
    obtain ⟨r, r0, e, d⟩ := q1 y3
    refine ⟨1, y, y1, Or.inr y2, Or.inl (by decide),
      ⟨r, y, r * t + 2 * x' * y, r0, ?_⟩, td ?_⟩
    · apply ve
      · have := (ay y1).2
        simp [cc, uu]
        linear_combination e - 4 * x' * this
      · simp [cc, uu]
      · simp [cc, uu]; ring
    · convert mul_ne_zero t0 d using 1
      simp [uu]
      ring

theorem pl {a a' : Fin 3} {x x' t : ℝ} (h : 1 ≤ |x|) (h' : 1 ≤ |x'|) (n : a ≠ a' ∨ x ≠ x')
    (t0 : t ≠ 0) : Pl a a' x x' t := by
  have k : ∀ b, (b ≠ 0 ∨ x ≠ x') → Pl b 0 x x' t := by
    intro b m
    fin_cases b
    · exact p0 h' (m.resolve_left fun c => c rfl) t0
    · exact p1 h h' t0
    · exact p2 h h' t0
  have e : (a - a' ≠ 0 ∨ x ≠ x') := n.imp_left sub_ne_zero.2
  have q := k _ e
  have j : ∀ a a' : Fin 3, (a' = 0 ∧ a - a' = a) ∨ (0 + 1 = a' ∧ a - a' + 1 = a) ∨
      (0 + 1 + 1 = a' ∧ a - a' + 1 + 1 = a) := by decide
  rcases j a a' with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
  · rw [v] at q
    rwa [u]
  · have q := q.g
    rwa [u, v] at q
  · have q := q.g.g
    rwa [u, v] at q

end

end PG.Gc
