import PartitionGraphs.Vi3

open scoped Pointwise

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [DecidableEq I] {d : ℕ} {v : I → E d}

theorem nr {A : Finset I} {h : E d →ₗ[ℝ] ℝ} {y : E d} (p : 0 < h y) (a : y ∈ K v A) :
    (h y)⁻¹ • y ∈ K v A ∧ h ((h y)⁻¹ • y) = 1 :=
  ⟨ks (inv_nonneg.2 p.le) a, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ p.ne']⟩

theorem st {A : Finset I} {D : Finset (Finset I)} {h : E d →ₗ[ℝ] ℝ} (nA : A.Nonempty)
    (hA : ∀ x ∈ A, 0 < h (v x)) (hU : ∀ U ∈ D, Sc v A U)
    (hD : ∀ U ∈ D, ∀ U' ∈ D, U ≠ U' → Sc v U U') (e : ∃ U ∈ D, ∃ x ∈ U, 0 < h (v x)) :
    ∃ U ∈ D, ∃ (u : E d) (f : E d →ₗ[ℝ] ℝ), u ∈ K v U ∧ h u = 1 ∧ f u = 0 ∧
      (∀ x ∈ A, f (v x) < 0) ∧ (∀ x ∈ U, 0 ≤ f (v x)) ∧
      ∀ U' ∈ D, U' ≠ U → ∀ q ∈ K v U', h q = 1 → q ∉ T v A u := by
  classical
  let C : Set (E d) := K v A ∩ {y | h y = 1}
  let O : Finset I → Set (E d) := fun U => K v U ∩ {y | h y = 1}
  let N : Set (E d) := ⋃ U ∈ D, O U
  have cC : IsCompact C := by
    have := (cp h hA 1).inter_right (isClosed_eq (lc h) (continuous_const (y := (1 : ℝ))))
    refine this.of_isClosed_subset ?_ fun y hy => ⟨⟨hy.1, le_of_eq hy.2⟩, hy.2⟩
    exact (kl h hA).inter (isClosed_eq (lc h) continuous_const)
  have nC : ∀ x ∈ A, (h (v x))⁻¹ • v x ∈ C := fun x hx => nr (hA x hx) (ki hx)
  have vC : Convex ℝ C := by
    intro x hx y hy a b ha hb e
    refine ⟨kc A hx.1 hy.1 ha hb e, ?_⟩
    have h1 : h x = 1 := hx.2
    have h2 : h y = 1 := hy.2
    show h (a • x + b • y) = 1
    rw [map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, e]
  have cN : IsClosed N := by
    refine isClosed_biUnion_finset fun U hU' => ?_
    obtain ⟨g, _, b⟩ := hU U hU'
    exact (kl (-g) fun x hx => by
      rw [LinearMap.neg_apply]
      linarith [b x hx]).inter (isClosed_eq (lc h) continuous_const)
  have nN : N.Nonempty := by
    obtain ⟨U, hU', x, hx, p⟩ := e
    exact ⟨_, Set.mem_biUnion hU' (nr p (ki hx))⟩
  obtain ⟨a0, ha0⟩ := nA
  obtain ⟨c, hc, mc⟩ := cC.exists_isMinOn ⟨_, nC a0 ha0⟩
    (Metric.continuous_infDist_pt (s := N)).continuousOn
  obtain ⟨u, hu, eu⟩ := cN.exists_infDist_eq_dist nN c
  have mn : ∀ c' ∈ C, ∀ q ∈ N, dist c u ≤ dist c' q := fun c' h1 q h2 => by
    rw [← eu]
    exact (mc h1).trans (Metric.infDist_le_dist_of_mem h2)
  obtain ⟨U, hUD, uU, u1⟩ := Set.mem_iUnion₂.1 hu
  have u1 : h u = 1 := u1
  have c1 : h c = 1 := hc.2
  have cu : c ≠ u := fun z => by
    have := sk (hU U hUD) hc.1 (by rw [z]; exact uU)
    rw [this, map_zero] at c1
    exact zero_ne_one c1
  have δ : 0 < dist c u := dist_pos.2 cu
  have dj : Disjoint (C + Metric.ball (0 : E d) (dist c u)) (O U) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨c', h1, z, h2, rfl⟩ h3
    have t := mn c' h1 (c' + z) (Set.mem_biUnion hUD h3)
    rw [dist_eq_norm c'] at t
    have h2' : ‖z‖ < dist c u := by simpa using h2
    simp at t
    linarith
  have vO : Convex ℝ (O U) := by
    intro x hx y hy a b ha hb e
    refine ⟨kc U hx.1 hy.1 ha hb e, ?_⟩
    have h1 : h x = 1 := hx.2
    have h2 : h y = 1 := hy.2
    show h (a • x + b • y) = 1
    rw [map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, e]
  obtain ⟨φ, r, p1, p2⟩ := geometric_hahn_banach_open (vC.add (convex_ball _ _))
    (Metric.isOpen_ball.add_left) vO dj
  have p3 : ∀ y ∈ C, φ y < r := fun y hy =>
    p1 y ⟨y, hy, 0, Metric.mem_ball_self δ, add_zero y⟩
  have ur : φ u = r := by
    refine le_antisymm ?_ (p2 u ⟨uU, u1⟩)
    by_contra n
    obtain ⟨t, t0, t1, k, _⟩ := sm (φ c - φ u) 0 (sub_pos.2 (not_le.1 n)) one_pos one_pos
    have := p1 (c + (1 - t) • (u - c)) ⟨c, hc, (1 - t) • (u - c), by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm,
        dist_comm u c]
      nlinarith, rfl⟩
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at this
    linarith
  let f : E d →ₗ[ℝ] ℝ := φ.toLinearMap - r • h
  have fe : ∀ y, f y = φ y - r * h y := fun y => rfl
  have fu : f u = 0 := by rw [fe, ur, u1, mul_one, sub_self]
  refine ⟨U, hUD, u, f, uU, u1, fu, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have p := hA x hx
    have t := p3 _ (nC x hx)
    rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ p] at t
    rw [fe]
    linarith
  · obtain ⟨t, t0, _, k, _⟩ := sm (h (v x)) 0 one_pos one_pos one_pos
    have m : u + t • v x ∈ K v U := ka uU (ks t0.le (ki hx))
    have k' : h (u + t • v x) = 1 + t * h (v x) := by
      rw [map_add, map_smul, u1, smul_eq_mul]
    have q := p2 _ (nr (h := h) (by rw [k']; exact k) m)
    rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ (by rw [k']; exact k), k', map_add, map_smul, ur,
      smul_eq_mul] at q
    have z : 0 ≤ t * f (v x) := by
      rw [fe]
      linarith
    exact nonneg_of_mul_nonneg_right z t0
  · rintro U' h1 n q h2 h3 ⟨a, ha, s, s0, e⟩
    have hs : h a + s = 1 := by
      rw [e, map_add, map_smul, u1, smul_eq_mul, mul_one] at h3
      exact h3
    by_cases z : 0 < h a
    · obtain ⟨n1, n2⟩ := nr z ha
      have n3 : h a • (h a)⁻¹ • a + s • c ∈ C := vC ⟨n1, n2⟩ hc z.le s0 hs
      have t := mn _ n3 q (Set.mem_biUnion h1 ⟨h2, h3⟩)
      rw [smul_smul, mul_inv_cancel₀ z.ne', one_smul, e, dist_add_left, dist_smul₀,
        Real.norm_of_nonneg s0] at t
      nlinarith
    · have a0 := kz h hA ha (not_lt.1 z)
      rw [a0, map_zero, zero_add] at hs
      rw [a0, hs, one_smul, zero_add] at e
      rw [e] at h2
      have := sk (hD U' h1 U hUD n) h2 uU
      rw [this, map_zero] at u1
      exact zero_ne_one u1

end

end PG.Vi
