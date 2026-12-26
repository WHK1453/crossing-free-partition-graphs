import PartitionGraphs.Com

namespace PG.Pl

structure Vd (T : ℤ → Prop) (n k : ℤ) (b : ℤ → ℤ) : Prop where
  p : ∀ i, b (i + k) = b i + 2 * n
  w : ∀ i s t, T s → T t → b i < s → s ≤ t → t ≤ b (i + 1) → t < s + n
  e : ∀ i, ∃ t, T t ∧ b i < t ∧ t ≤ b (i + 1)

open Classical in
noncomputable def up (k : ℤ) (b : ℤ → ℤ) (i : ℤ) : ℤ → ℤ := fun j => if k ∣ j - i then b j + 1 else b j

variable {T : ℤ → Prop} {n k : ℤ} {b c : ℤ → ℤ}

theorem Vd.m (h : Vd T n k b) : StrictMono b := by
  refine strictMono_int_of_lt_succ fun i => ?_
  obtain ⟨t, _, x, y⟩ := h.e i
  omega

theorem pm (h : ∀ i, b (i + k) = b i + 2 * n) (i : ℤ) (q : ℤ) : b (i + q * k) = b i + q * (2 * n) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    have := h (i + q * k)
    rw [show i + ((q : ℤ) + 1) * k = i + q * k + k by ring, this, ih]
    ring
  | pred q ih =>
    have := h (i + (-(q : ℤ) - 1) * k)
    rw [show i + (-(q : ℤ) - 1) * k + k = i + -(q : ℤ) * k by ring, ih] at this
    linarith

def Ga (T : ℤ → Prop) (n : ℤ) : Prop := ∀ m, ∃ t, T t ∧ m < t ∧ t ≤ m + n

def Al (T : ℤ → Prop) (n : ℤ) (b : ℤ → ℤ) : Prop :=
  Ga T n ∨ ((∀ t, 0 ≤ t → t < n → T t) ∧ b 0 = -1)

theorem tq (t1 : ∀ t, T (t + n) ↔ ¬T t) (t q : ℤ) : T (t + q * (2 * n)) ↔ T t := by
  have e : ∀ s, T (s + 2 * n) ↔ T s := by
    intro s
    rw [show s + 2 * n = s + n + n by ring, t1, t1, not_not]
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show t + ((q : ℤ) + 1) * (2 * n) = t + q * (2 * n) + 2 * n by ring, e]
    exact ih
  | pred q ih =>
    refine Iff.trans ?_ ih
    rw [show t + -(q : ℤ) * (2 * n) = t + (-(q : ℤ) - 1) * (2 * n) + 2 * n by ring, e]

theorem fb (n1 : 1 ≤ n) (t1 : ∀ t, T (t + n) ↔ ¬T t) (h : Vd T n k b) (h' : Vd T n k c)
    (g : Al T n b) (g' : Al T n c) {i : ℤ} (d : b (i + 1) < c (i + 1))
    (f : ∀ t, T t → b i < t → t ≤ b (i + 1) → t ≤ b i + 1)
    (l : ∃ t, T t ∧ b i < t ∧ t + n ≤ b (i + 1) + 1) (l' : T (b (i + 1) + 1)) : False := by
  obtain ⟨t, u, v, w⟩ := l
  have v' : t = b i + 1 := by
    have := f t u v (by omega)
    omega
  have z : ∀ s, T s → t < s → s ≤ t + n → False := by
    intro s x y y'
    rcases eq_or_lt_of_le y' with e | e
    · rw [e, t1] at x
      exact x u
    · have := f s x (by omega) (by omega)
      omega
  rcases g with g | ⟨g, g0⟩
  · obtain ⟨s, x, y, y'⟩ := g t
    exact z s x y y'
  rcases g' with g' | ⟨_, g1⟩
  · obtain ⟨s, x, y, y'⟩ := g' t
    exact z s x y y'
  have r0 := Int.emod_nonneg t (show 2 * n ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos t (show 0 < 2 * n by omega)
  have r2 := Int.emod_add_mul_ediv t (2 * n)
  set r := t % (2 * n) with hr
  set q := t / (2 * n) with hq
  have r3 : t = r + q * (2 * n) := by linarith
  have r4 : T r := by
    rw [← tq t1 r q, ← r3]
    exact u
  have r5 : r < n := by
    by_contra x
    have a := g (r - n) (by omega) (by omega)
    have b := (t1 (r - n)).1 (by rw [sub_add_cancel]; exact r4)
    exact b a
  have r6 : r = n - 1 := by
    by_contra x
    refine z (t + 1) ?_ (by omega) (by omega)
    rw [show t + 1 = r + 1 + q * (2 * n) by omega, tq t1]
    exact g _ (by omega) (by omega)
  have w0 : T ((q + 1) * (2 * n)) := by
    have := (tq t1 0 (q + 1)).2 (g 0 le_rfl (by omega))
    rwa [zero_add] at this
  have e1 : (q + 1) * (2 * n) = t + n + 1 := by
    rw [r3, r6]
    ring
  have e2 : b (i + 1) + 1 = t + n + 1 := by
    apply le_antisymm
    · by_contra x
      have := f _ w0 (by omega) (by omega)
      omega
    · by_contra x
      exact z _ l' (by omega) (by omega)
  have e3 := pm h.p 0 (q + 1)
  have e4 := pm h'.p 0 (q + 1)
  rw [g0, e1] at e3
  rw [g1, e1] at e4
  have e5 : i + 1 = 0 + (q + 1) * k := h.m.injective (by omega)
  rw [← e5] at e4
  omega

theorem st (n1 : 1 ≤ n) (k2 : 2 ≤ k) (t1 : ∀ t, T (t + n) ↔ ¬T t) (h : Vd T n k b)
    (h' : Vd T n k c) (g : Al T n b) (g' : Al T n c)
    (d : ∃ i, b i < c i) (w : ∃ i s t, T s ∧ T t ∧ b i < s ∧ s < t ∧ t ≤ b (i + 1)) :
    ∃ i, b i < c i ∧ (∃ t, T t ∧ b i + 1 < t ∧ t ≤ b (i + 1)) ∧
      ∀ t, T t → b (i - 1) < t → T (b i + 1) → b i + 1 < t + n := by
  by_contra N
  have F : ∀ i, b i < c i → (∀ t, T t → b i < t → t ≤ b (i + 1) → t ≤ b i + 1) →
      b (i + 1) < c (i + 1) := by
    intro i x y
    by_contra z
    obtain ⟨t, u, v, w⟩ := h'.e i
    have := y t u (by omega) (by omega)
    omega
  have X : ∀ i, b i < c i → (∀ t, T t → b i < t → t ≤ b (i + 1) → t ≤ b i + 1) ∨
      ((∃ t, T t ∧ b (i - 1) < t ∧ t + n ≤ b i + 1) ∧ T (b i + 1)) := by
    intro i x
    by_contra z
    push Not at z
    obtain ⟨⟨t, u, v, w, w'⟩, z⟩ := z
    refine N ⟨i, x, ⟨t, u, w', w⟩, fun s y y' o => ?_⟩
    by_contra r
    exact z ⟨s, y, y', by omega⟩ o
  have B : ∀ i, b i < c i → (∃ t, T t ∧ b (i - 1) < t ∧ t + n ≤ b i + 1) → T (b i + 1) →
      b (i - 1) < c (i - 1) := by
    rintro i x ⟨t, u, v, w⟩ y
    by_contra z
    have := h'.w (i - 1) t (b i + 1) u y (by omega) (by omega) (by rw [sub_add_cancel]; omega)
    omega
  obtain ⟨i, d⟩ := d
  have A : ∀ i, b i < c i → ¬∀ t, T t → b i < t → t ≤ b (i + 1) → t ≤ b i + 1 := by
    intro i d f
    have r : ∀ m : ℕ, b (i + m) < c (i + m) ∧
        ∀ t, T t → b (i + m) < t → t ≤ b (i + m + 1) → t ≤ b (i + m) + 1 := by
      intro m
      induction m with
      | zero => simpa using ⟨d, f⟩
      | succ m ih =>
        have x := F _ ih.1 ih.2
        rw [show i + ((m + 1 : ℕ) : ℤ) = i + m + 1 by push_cast; ring]
        refine ⟨x, ?_⟩
        rcases X _ x with y | ⟨y, y'⟩
        · exact y
        · rw [add_sub_cancel_right] at y
          exact (fb n1 t1 h h' g g' x ih.2 y y').elim
    obtain ⟨j, s, t, s1, s2, s3, s4, s5⟩ := w
    obtain ⟨m, q, e⟩ : ∃ (m : ℕ) (q : ℤ), i + m = j + q * k := by
      refine ⟨(j + (|i| + |j|) * k - i).toNat, |i| + |j|, ?_⟩
      have a1 := abs_nonneg i
      have a2 := abs_nonneg j
      have a3 := neg_abs_le j
      have a4 := le_abs_self i
      have a5 : (|i| + |j|) * 1 ≤ (|i| + |j|) * k := by
        apply mul_le_mul_of_nonneg_left <;> omega
      omega
    have z := (r m).2 (t + q * (2 * n)) ((tq t1 _ _).2 s2)
    have e' := pm h.p (j + 1) q
    rw [e, pm h.p, show j + q * k + 1 = j + 1 + q * k by ring, e'] at z
    have := z (by omega) (by omega)
    omega
  have x1 := (X i d).resolve_left (A i d)
  have d1 := B i d x1.1 x1.2
  have x2 := (X _ d1).resolve_left (A _ d1)
  obtain ⟨⟨t, u1, u2, u3⟩, u4⟩ := x1
  obtain ⟨⟨s, v1, v2, v3⟩, v4⟩ := x2
  have y := h.p (i - 1 - 1)
  have y' : i - 1 - 1 + k ≤ i := h.m.le_iff_le.1 (by omega)
  have y2 : k = 2 := by omega
  rw [y2, show i - 1 - 1 + 2 = i by ring] at y
  have y3 : b i + 1 = t + n := by omega
  rw [y3, t1] at u4
  exact u4 u1

theorem uv (k2 : 2 ≤ k) (h : Vd T n k b) {i : ℤ}
    (x : ∃ t, T t ∧ b i + 1 < t ∧ t ≤ b (i + 1))
    (y : ∀ t, T t → b (i - 1) < t → T (b i + 1) → b i + 1 < t + n) (t1 : ∀ t, T (t + n) ↔ ¬T t) :
    Vd T n k (up k b i) := by
  have e : ∀ j, k ∣ j - i → ¬k ∣ j + 1 - i := by
    intro j u v
    have := Int.dvd_sub v u
    rw [show j + 1 - i - (j - i) = 1 by ring] at this
    have := Int.le_of_dvd one_pos this
    omega
  refine ⟨fun j => ?_, fun j s t s1 t2 u v w => ?_, fun j => ?_⟩
  · have r : k ∣ j + k - i ↔ k ∣ j - i := by
      rw [show j + k - i = j - i + k by ring]
      exact dvd_add_self_right
    simp only [up, r, h.p]
    split_ifs <;> ring
  · simp only [up] at u w
    by_cases r : k ∣ j + 1 - i
    · have r' : ¬k ∣ j - i := fun z => e j z r
      rw [ite_eq_left r] at w
      rw [ite_eq_right r'] at u
      rcases eq_or_lt_of_le w with w | w
      · obtain ⟨q, hq⟩ := r
        have o1 : j + 1 = i + q * k := by linarith
        have o2 : j = i - 1 + q * k := by linarith
        rw [o1, pm h.p] at w
        rw [o2, pm h.p] at u
        have o3 := y (s + (-q) * (2 * n)) ((tq t1 _ _).2 s1) (by linarith) (by
          rw [show b i + 1 = t + (-q) * (2 * n) by linarith]
          exact (tq t1 _ _).2 t2)
        linarith
      · exact h.w j s t s1 t2 u v (by omega)
    · rw [ite_eq_right r] at w
      refine h.w j s t s1 t2 ?_ v w
      split_ifs at u <;> omega
  · simp only [up]
    by_cases r : k ∣ j - i
    · rw [ite_eq_left r, ite_eq_right (e j r)]
      obtain ⟨q, hq⟩ := r
      obtain ⟨t, z1, z2, z3⟩ := x
      refine ⟨t + q * (2 * n), (tq t1 _ _).2 z1, ?_, ?_⟩
      · rw [show j = i + q * k by linarith, pm h.p]
        linarith
      · rw [show j + 1 = i + 1 + q * k by linarith, pm h.p]
        linarith
    · obtain ⟨t, z1, z2, z3⟩ := h.e j
      rw [ite_eq_right r]
      refine ⟨t, z1, z2, ?_⟩
      split_ifs <;> omega

theorem ch (n1 : 1 ≤ n) (k2 : 2 ≤ k) (t1 : ∀ t, T (t + n) ↔ ¬T t) (h' : Vd T n k c)
    (g' : Al T n c)
    (w : ∀ b, Vd T n k b → ∃ i s t, T s ∧ T t ∧ b i < s ∧ s < t ∧ t ≤ b (i + 1))
    (D : (ℤ → ℤ) → Prop) (D0 : D c)
    (D1 : ∀ b i, Vd T n k b → Vd T n k (up k b i) → D (up k b i) → D b) :
    ∀ (m : ℕ) (b : ℤ → ℤ), (∑ i ∈ Finset.Ico 0 k, (c i - b i)).toNat = m → Vd T n k b →
      Al T n b → (∀ i, b i ≤ c i) → D b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro b e h g l
    by_cases d : ∃ i, b i < c i
    · obtain ⟨i, x, y, z⟩ := st n1 k2 t1 h h' g g' d (w b h)
      have v := uv k2 h y z t1
      have o : ∀ j, k ∣ j - i → b j < c j := by
        rintro j ⟨q, hq⟩
        rw [show j = i + q * k by linarith, pm h.p, pm h'.p]
        omega
      have l' : ∀ j, up k b i j ≤ c j := by
        intro j
        simp only [up]
        split_ifs with r
        · exact o j r
        · exact l j
      have l2 : ∀ j, b j ≤ up k b i j := by
        intro j
        simp only [up]
        split_ifs <;> omega
      refine D1 b i h v (ih _ ?_ _ rfl v ?_ l')
      · have s1 : ∑ j ∈ Finset.Ico 0 k, (c j - up k b i j) < ∑ j ∈ Finset.Ico 0 k, (c j - b j) := by
          refine Finset.sum_lt_sum (fun j _ => by have := l2 j; omega) ⟨i % k, ?_, ?_⟩
          · exact Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
          · have r : k ∣ i % k - i := by
              have := Int.emod_add_mul_ediv i k
              exact ⟨-(i / k), by linarith⟩
            simp only [up, ite_eq_left r]
            omega
        have s2 : 0 ≤ ∑ j ∈ Finset.Ico 0 k, (c j - up k b i j) :=
          Finset.sum_nonneg fun j _ => by have := l' j; omega
        omega
      · rcases g with g | ⟨g, g0⟩
        · exact Or.inl g
        · rcases g' with g' | ⟨_, g1⟩
          · exact Or.inl g'
          · refine Or.inr ⟨g, ?_⟩
            have a1 := l' 0
            have a2 := l2 0
            omega
    · have : b = c := by
        funext i
        by_contra x
        exact d ⟨i, lt_of_le_of_ne (l i) x⟩
      rw [this]
      exact D0

theorem mx (h : Vd T n k b) (h' : Vd T n k c) : Vd T n k fun i => max (b i) (c i) := by
  refine ⟨fun i => ?_, fun i s t x y u v w => ?_, fun i => ?_⟩
  · have := h.p i
    have := h'.p i
    show max (b (i + k)) (c (i + k)) = max (b i) (c i) + 2 * n
    omega
  · have u1 : b i < s := lt_of_le_of_lt (le_max_left _ _) u
    have u2 : c i < s := lt_of_le_of_lt (le_max_right _ _) u
    rcases le_max_iff.1 w with w | w
    · exact h.w i s t x y u1 v w
    · exact h'.w i s t x y u2 v w
  · rcases le_total (b i) (c i) with l | l
    · obtain ⟨t, x, y, z⟩ := h'.e i
      exact ⟨t, x, max_lt (by omega) y, z.trans (le_max_right _ _)⟩
    · obtain ⟨t, x, y, z⟩ := h.e i
      exact ⟨t, x, max_lt y (by omega), z.trans (le_max_left _ _)⟩

end PG.Pl
