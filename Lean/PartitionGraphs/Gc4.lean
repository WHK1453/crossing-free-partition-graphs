import PartitionGraphs.Gc3

namespace PG.Gc

noncomputable section

def dd (a b c : ℝ) : V3 →ₗ[ℝ] ℝ :=
  a • LinearMap.proj 0 + b • LinearMap.proj 1 + c • LinearMap.proj 2

theorem ddv (a b c : ℝ) (v : V3) : dd a b c v = a * v 0 + b * v 1 + c * v 2 := rfl

theorem j3 (a a' : Fin 3) : (a' = 0 ∧ a - a' = a) ∨ (0 + 1 = a' ∧ a - a' + 1 = a) ∨
    (0 + 1 + 1 = a' ∧ a - a' + 1 + 1 = a) := by revert a a'; decide

theorem shi {P : Fin 3 → Fin 3 → Prop} (h : ∀ a, P a 0) (g : ∀ a a', P a a' → P (a + 1) (a' + 1))
    (a a' : Fin 3) : P a a' := by
  have q := h (a - a')
  rcases j3 a a' with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
  · rw [v] at q
    rwa [u]
  · have q := g _ _ q
    rwa [u, v] at q
  · have q := g _ _ (g _ _ q)
    rwa [u, v] at q

theorem sl {x x' : ℝ} (h : 1 ≤ |x|) (h' : 1 ≤ |x'|) (a a' : Fin 3) :
    (a ≠ a' ∨ x ≠ x') → ∃ f : V3 →ₗ[ℝ] ℝ, f (uu a x) = 0 ∧ f (uu a' x') = 0 ∧
      f (cc a x) ≠ f (cc a' x') := by
  refine shi (P := fun a a' => (a ≠ a' ∨ x ≠ x') → ∃ f : V3 →ₗ[ℝ] ℝ, f (uu a x) = 0 ∧
    f (uu a' x') = 0 ∧ f (cc a x) ≠ f (cc a' x')) ?_ ?_ a a'
  · intro a n
    have k : 1 ≤ x ^ 2 := by
      have := sq_abs x
      nlinarith
    have k' : 1 ≤ x' ^ 2 := by
      have := sq_abs x'
      nlinarith
    fin_cases a
    · refine ⟨dd 1 0 0, by simp [ddv, uu], by simp [ddv, uu], ?_⟩
      simpa [ddv, cc] using n
    · refine ⟨dd 1 (4 * x' * x) (-2 * x), by simp [ddv, uu], by simp [ddv, uu]; ring, ?_⟩
      intro z
      have z' : x' * (4 * x ^ 2 - 1) = 0 := by
        simp [ddv, cc] at z
        linarith
      rcases mul_eq_zero.1 z' with c | c
      · exact n0 h' c
      · linarith
    · refine ⟨dd (4 * x' * x) (-2 * x') 1, by simp [ddv, uu]; ring, by simp [ddv, uu], ?_⟩
      intro z
      have z' : x * (4 * x' ^ 2 - 1) = 0 := by
        simp [ddv, cc] at z
        linarith
      rcases mul_eq_zero.1 z' with c | c
      · exact n0 h c
      · linarith
  · intro a a' q n
    obtain ⟨f, f1, f2, f3⟩ := q (n.imp_left fun z c => z (by rw [c]))
    refine ⟨f ∘ₗ sg ∘ₗ sg, ?_, ?_, ?_⟩
    · simp only [LinearMap.comp_apply, ← sgu, sg3, f1]
    · simp only [LinearMap.comp_apply, ← sgu, sg3, f2]
    · simpa only [LinearMap.comp_apply, ← sgc, sg3] using f3

def Lo (f : V3 →ₗ[ℝ] ℝ) (r : ℝ) (a : Fin 3) (x : ℝ) : Prop :=
  ∀ e : ℝ, |e| ≤ 9 / 10 → f (cc a x + e • ee a) < r

def Hi (f : V3 →ₗ[ℝ] ℝ) (r : ℝ) (a : Fin 3) (x : ℝ) : Prop :=
  ∀ e : ℝ, |e| ≤ 9 / 10 → r < f (cc a x + e • ee a)

theorem sb {x x' : ℝ} (h : x = 1 ∨ x = -1) (h' : x' = 1 ∨ x' = -1) (a a' : Fin 3) :
    (a ≠ a' ∨ x ≠ x') → ∃ (f : V3 →ₗ[ℝ] ℝ) (r : ℝ), f (uu a x) = 0 ∧ f (uu a' x') = 0 ∧
      (Lo f r a x ∧ Hi f r a' x' ∨ Lo f r a' x' ∧ Hi f r a x) := by
  refine shi (P := fun a a' => (a ≠ a' ∨ x ≠ x') → ∃ (f : V3 →ₗ[ℝ] ℝ) (r : ℝ),
    f (uu a x) = 0 ∧ f (uu a' x') = 0 ∧
      (Lo f r a x ∧ Hi f r a' x' ∨ Lo f r a' x' ∧ Hi f r a x)) ?_ ?_ a a'
  · intro a n
    fin_cases a
    · refine ⟨dd 1 0 0, 0, by simp [ddv, uu], by simp [ddv, uu], ?_⟩
      replace n : x ≠ x' := n.resolve_left fun c => c rfl
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      · exact absurd rfl n
      · exact Or.inr ⟨fun e _ => by simp [ddv, cc, ee], fun e _ => by simp [ddv, cc, ee]⟩
      · exact Or.inl ⟨fun e _ => by simp [ddv, cc, ee], fun e _ => by simp [ddv, cc, ee]⟩
      · exact absurd rfl n
    · refine ⟨dd 1 (4 * x' * x) (-2 * x), 295 / 100 * x', by simp [ddv, uu],
        by simp [ddv, uu]; ring, ?_⟩
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> first
        | exact Or.inl ⟨fun e k => by simp [ddv, cc, ee]; linarith [abs_le.1 k],
            fun e k => by simp [ddv, cc, ee]; linarith [abs_le.1 k]⟩
        | exact Or.inr ⟨fun e k => by simp [ddv, cc, ee]; linarith [abs_le.1 k],
            fun e k => by simp [ddv, cc, ee]; linarith [abs_le.1 k]⟩
    · refine ⟨dd (4 * x' * x) (-2 * x') 1, 295 / 100 * x, by simp [ddv, uu]; ring,
        by simp [ddv, uu], ?_⟩
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> first
        | exact Or.inl ⟨fun e k => by simp [ddv, cc, ee]; linarith [abs_le.1 k],
            fun e k => by simp [ddv, cc, ee]; linarith [abs_le.1 k]⟩
        | exact Or.inr ⟨fun e k => by simp [ddv, cc, ee]; linarith [abs_le.1 k],
            fun e k => by simp [ddv, cc, ee]; linarith [abs_le.1 k]⟩
  · intro a a' q n
    obtain ⟨f, r, f1, f2, f3⟩ := q (n.imp_left fun z c => z (by rw [c]))
    have w : ∀ (b : Fin 3) (y e : ℝ), (f ∘ₗ sg ∘ₗ sg) (cc (b + 1) y + e • ee (b + 1)) =
        f (cc b y + e • ee b) := by
      intro b y e
      rw [← sgc, ← sge, ← map_smul, ← map_add]
      simp only [LinearMap.comp_apply, sg3]
    refine ⟨f ∘ₗ sg ∘ₗ sg, r, ?_, ?_, ?_⟩
    · simp only [LinearMap.comp_apply, ← sgu, sg3, f1]
    · simp only [LinearMap.comp_apply, ← sgu, sg3, f2]
    · simpa only [Lo, Hi, w] using f3

theorem so (x : ℝ) (a : Fin 3) : ∃ f : V3 →ₗ[ℝ] ℝ, f (uu a x) = 0 ∧
    (∀ e : ℝ, f (cc a x + e • ee a) = x) ∧ ∀ q, f (oo q) = q := by
  fin_cases a
  · exact ⟨dd 1 0 0, by simp [ddv, uu], fun e => by simp [ddv, cc, ee],
      fun e => by simp [ddv, oo]⟩
  · exact ⟨dd 0 1 0, by simp [ddv, uu], fun e => by simp [ddv, cc, ee],
      fun e => by simp [ddv, oo]⟩
  · exact ⟨dd 0 0 1, by simp [ddv, uu], fun e => by simp [ddv, cc, ee],
      fun e => by simp [ddv, oo]⟩

theorem qs {x t q : ℝ} (h : x = 1 ∨ x = -1) (t0 : t ≠ 0) (q0 : 0 < q) (q1 : q ≤ 1 / 40)
    (a : Fin 3) : ∃ y : ℝ, (y = 1 ∨ y = -1) ∧ (∃ r p s : ℝ, 0 < r ∧ |p| < 3 / 5 ∧
      oo q + r • (t • uu a x) = cc (a + 2) y + p • ee (a + 2) + s • uu (a + 2) y) ∧
      Tr (t • uu a x) (uu (a + 2) y) (ee (a + 2)) := by
  have g : ∀ a, (∃ y : ℝ, (y = 1 ∨ y = -1) ∧ (∃ r p s : ℝ, 0 < r ∧ |p| < 3 / 5 ∧
    oo q + r • (t • uu a x) = cc (a + 2) y + p • ee (a + 2) + s • uu (a + 2) y) ∧
    Tr (t • uu a x) (uu (a + 2) y) (ee (a + 2))) → ∃ y : ℝ, (y = 1 ∨ y = -1) ∧
    (∃ r p s : ℝ, 0 < r ∧ |p| < 3 / 5 ∧ oo q + r • (t • uu (a + 1) x) =
      cc (a + 1 + 2) y + p • ee (a + 1 + 2) + s • uu (a + 1 + 2) y) ∧
    Tr (t • uu (a + 1) x) (uu (a + 1 + 2) y) (ee (a + 1 + 2)) := by
    rintro a ⟨y, h1, ⟨r, p, s, r0, p0, e⟩, h2⟩
    have w : a + 1 + 2 = a + 2 + 1 := add_right_comm a 1 2
    refine ⟨y, h1, ⟨r, p, s, r0, p0, ?_⟩, ?_⟩
    · have := congrArg sg e
      simpa only [map_add, map_smul, sgc, sgu, sge, sgo, w] using this
    · simpa only [map_smul, sgu, sge, w] using h2.g
  have z : ∃ y : ℝ, (y = 1 ∨ y = -1) ∧ (∃ r p s : ℝ, 0 < r ∧ |p| < 3 / 5 ∧
    oo q + r • (t • uu 0 x) = cc (0 + 2) y + p • ee (0 + 2) + s • uu (0 + 2) y) ∧
    Tr (t • uu 0 x) (uu (0 + 2) y) (ee (0 + 2)) := by
    have x0 : x ≠ 0 := by rcases h with rfl | rfl <;> norm_num
    obtain ⟨y, y1, y2⟩ := sy (mul_ne_zero x0 t0)
    obtain ⟨r, r0, e, d⟩ := PG.Gc.q1 (A := 2 * x) (C := y - q) (t := t) (by
      rcases y1 with rfl | rfl <;> nlinarith)
    refine ⟨y, y1, ⟨r, q + r * t - 2 * y * q, q, r0, ?_, ?_⟩, td ?_⟩
    · rw [abs_lt]
      rcases h with rfl | rfl <;> rcases y1 with rfl | rfl <;> constructor <;> linarith
    · show oo q + r • (t • uu 0 x) = cc 2 y + (q + r * t - 2 * y * q) • ee 2 + q • uu 2 y
      apply ve
      · simp [cc, uu, oo, ee]
      · simp [cc, uu, oo, ee]; ring
      · simp [cc, uu, oo, ee]; linarith
    · show (t • uu 0 x) 0 * (uu 2 y 1 * ee 2 2 - uu 2 y 2 * ee 2 1) -
        uu 2 y 0 * ((t • uu 0 x) 1 * ee 2 2 - (t • uu 0 x) 2 * ee 2 1) +
        ee 2 0 * ((t • uu 0 x) 1 * uu 2 y 2 - (t • uu 0 x) 2 * uu 2 y 1) ≠ 0
      convert mul_ne_zero t0 d using 1
      simp [uu, ee]
  fin_cases a
  · exact z
  · exact g 0 z
  · exact g 1 (g 0 z)

end

end PG.Gc
