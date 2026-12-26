import PartitionGraphs.Vi2

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [DecidableEq I] {d : ℕ}

theorem sm {a b e : ℝ} (α γ : ℝ) (ha : 0 < a) (hb : 0 < b) (he : 0 < e) :
    ∃ t : ℝ, 0 < t ∧ t ≤ e ∧ 0 < a + t * α ∧ 0 < b + t * γ := by
  have p : 0 < 1 + |α| := by linarith [abs_nonneg α]
  have q : 0 < 1 + |γ| := by linarith [abs_nonneg γ]
  have t0 : 0 < min e (min (a / (1 + |α|)) (b / (1 + |γ|))) :=
    lt_min he (lt_min (div_pos ha p) (div_pos hb q))
  have t1 := (le_div_iff₀ p).1 ((min_le_right e _).trans (min_le_left (a / (1 + |α|)) (b / (1 + |γ|))))
  have t2 := (le_div_iff₀ q).1 ((min_le_right e _).trans (min_le_right (a / (1 + |α|)) (b / (1 + |γ|))))
  refine ⟨_, t0, min_le_left _ _, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (neg_abs_le α) t0.le
    linarith
  · have := mul_le_mul_of_nonneg_left (neg_abs_le γ) t0.le
    linarith

theorem v1 {Z : Set (E d)} {c u w y : E d} {s α β γ e : ℝ} (s0 : 0 < s) (s1 : s < 1)
    (H1 : ∀ a b g : ℝ, 0 < a → 0 < b → 0 < g → a • c + b • u + g • w ∉ Z)
    (H2 : ∀ a g : ℝ, 0 < a → 0 < g → g < s * (a + g) → a • c + g • w ∉ Z)
    (e0 : 0 < e) (hy : y = α • c + β • u + γ • w)
    (m : ∀ t : ℝ, 0 < t → t ≤ e → (1 - s) • c + s • w + t • y ∈ Z) :
    β ≤ 0 ∧ (β = 0 → s * (α + γ) ≤ γ) := by
  obtain ⟨t, t0, t1, a, b⟩ := sm α γ (a := 1 - s) (by linarith) s0 e0
  have k := m t t0 t1
  constructor
  · by_contra n
    apply H1 _ (t * β) _ a (mul_pos t0 (not_le.1 n)) b
    convert k using 1
    rw [hy]
    module
  · intro z
    by_contra n
    apply H2 _ _ a b
    · have := mul_lt_mul_of_pos_left (not_le.1 n) t0
      linarith
    · convert k using 1
      rw [hy, z]
      module

theorem v2 {v : I → E 3} {U : Finset I} {h f : E 3 →ₗ[ℝ] ℝ} {c u w : E 3} {s : ℝ}
    (s0 : 0 < s) (s1 : s < 1) (fc : f c ≠ 0) (fu : f u = 0) (fw : f w = 0) (hc : h c = 1)
    (hu : h u = 1) (hw : h w = 1) (n : u ≠ w)
    (H1 : ∀ a b g : ℝ, 0 < a → 0 < b → 0 < g → a • c + b • u + g • w ∉ K v U)
    (H2 : ∀ a g : ℝ, 0 < a → 0 < g → g < s * (a + g) → a • c + g • w ∉ K v U)
    {x : I} (hx : x ∈ U) {e : ℝ} (e0 : 0 < e)
    (m : (1 - s) • c + s • w - e • v x ∈ K v U) :
    v x = h (v x) • ((1 - s) • c + s • w) := by
  obtain ⟨α, β, γ, y⟩ := ba fc fu fw hu hw n (v x)
  have q : h (v x) = α + β + γ := by
    rw [y]
    simp only [map_add, map_smul, hc, hu, hw, smul_eq_mul, mul_one]
  have a := v1 s0 s1 H1 H2 e0 y (fun t t0 t1 => by
    have := ka m (ks (add_nonneg e0.le t0.le) (ki hx))
    convert this using 1
    module)
  have b := v1 (α := -α) (β := -β) (γ := -γ) (y := -v x) s0 s1 H1 H2 e0 (by rw [y]; module)
    (fun t t0 t1 => by
      have := ka m (ks (sub_nonneg.2 t1) (ki hx))
      convert this using 1
      module)
  have β0 : β = 0 := le_antisymm a.1 (by linarith [b.1])
  have a2 := a.2 β0
  have b2 := b.2 (by rw [β0, neg_zero])
  have g : γ = s * (α + γ) := by linarith
  have g' : α = (1 - s) * (α + γ) := by linarith
  rw [q, β0, add_zero, smul_add, smul_smul, smul_smul, mul_comm (α + γ), mul_comm (α + γ), ← g,
    ← g', y, β0]
  module

theorem v3 {v : I → E 3} {U : Finset I} {h f : E 3 →ₗ[ℝ] ℝ} {c u w : E 3} {s : ℝ}
    (s0 : 0 < s) (s1 : s < 1) (fc : f c ≠ 0) (fu : f u = 0) (fw : f w = 0) (hc : h c = 1)
    (hu : h u = 1) (hw : h w = 1) (n : u ≠ w)
    (np : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ c : ℝ, v x ≠ c • v y)
    (H1 : ∀ a b g : ℝ, 0 < a → 0 < b → 0 < g → a • c + b • u + g • w ∉ K v U)
    (H2 : ∀ a g : ℝ, 0 < a → 0 < g → g < s * (a + g) → a • c + g • w ∉ K v U)
    (m : (1 - s) • c + s • w ∈ K v U) :
    ∃ x ∈ U, 0 < h (v x) ∧ v x = h (v x) • ((1 - s) • c + s • w) ∧ v x ∉ K v (U.erase x) := by
  have k : 0 < h ((1 - s) • c + s • w) := by
    simp only [map_add, map_smul, hc, hw, smul_eq_mul, mul_one]
    linarith
  obtain ⟨x, hx, p, e, e0, r⟩ := kb h m k
  have g := v2 s0 s1 fc fu fw hc hu hw n H1 H2 hx e0 r
  refine ⟨x, hx, p, g, fun z => ?_⟩
  have z' : (1 - s) • c + s • w ∈ K v (U.erase x) := by
    have := ks (inv_nonneg.2 p.le) z
    rw [g, smul_smul, ← g, inv_mul_cancel₀ p.ne', one_smul] at this
    exact this
  obtain ⟨y, hy, p', e', e0', r'⟩ := kb h z' k
  obtain ⟨yx, yU⟩ := Finset.mem_erase.1 hy
  have g' := v2 s0 s1 fc fu fw hc hu hw n H1 H2 yU e0' (km (Finset.erase_subset _ _) r')
  apply np y yU x hx yx (h (v y) * (h (v x))⁻¹)
  rw [mul_smul]
  nth_rewrite 2 [g]
  rw [smul_smul _ (h (v x)), inv_mul_cancel₀ p.ne', one_smul]
  exact g'

end

end PG.Vi
