import PartitionGraphs.Vi1

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [DecidableEq I] {d : ℕ} {v : I → E d}

def T (v : I → E d) (A : Finset I) (u : E d) : Set (E d) :=
  {q | ∃ a ∈ K v A, ∃ s : ℝ, 0 ≤ s ∧ q = a + s • u}

theorem tr (A : Finset I) (u : E d) : u ∈ T v A u := ⟨0, k0 A, 1, zero_le_one, by simp⟩

theorem tt {A : Finset I} {q u w : E d} (a : q ∈ T v A u) (b : u ∈ T v A w) : q ∈ T v A w := by
  obtain ⟨a, ha, s, hs, rfl⟩ := a
  obtain ⟨b, hb, t, ht, rfl⟩ := b
  exact ⟨a + s • b, ka ha (ks hs hb), s * t, mul_nonneg hs ht, by module⟩

theorem ta {A : Finset I} {h : E d →ₗ[ℝ] ℝ} (hA : ∀ x ∈ A, 0 < h (v x)) {q u : E d}
    (hq : h q = 1) (hu : h u = 1) (a : q ∈ T v A u) (b : u ∈ T v A q) (n : q ∉ K v A) :
    q = u := by
  obtain ⟨a, ha, s, hs, e⟩ := a
  obtain ⟨b, hb, t, ht, g⟩ := b
  have a0 := kg h (fun x hx => (hA x hx).le) ha
  have b0 := kg h (fun x hx => (hA x hx).le) hb
  have e1 : 1 = h a + s := by
    have := congrArg h e
    rw [map_add, map_smul, hq, hu, smul_eq_mul, mul_one] at this
    exact this
  have g1 : 1 = h b + t := by
    have := congrArg h g
    rw [map_add, map_smul, hq, hu, smul_eq_mul, mul_one] at this
    exact this
  by_cases s1 : s = 1
  · have : a = 0 := kz h hA ha (by linarith)
    rw [e, this, s1]
    simp
  · exfalso
    apply n
    have s2 : s < 1 := lt_of_le_of_ne (by linarith) s1
    have p : 0 < 1 - s * t := by nlinarith
    have r : q = (1 - s * t)⁻¹ • (a + s • b) := by
      rw [eq_inv_smul_iff₀ p.ne']
      calc (1 - s * t) • q = q - s • (t • q) := by module
        _ = a + s • u - s • (t • q) := by rw [← e]
        _ = a + s • (b + t • q) - s • (t • q) := by rw [← g]
        _ = a + s • b := by module
    rw [r]
    exact ks (inv_nonneg.2 p.le) (ka ha (ks hs hb))

theorem vx {U : Finset I} {h g f : E d →ₗ[ℝ] ℝ} (hg : ∀ x ∈ U, 0 < g (v x))
    (hf : ∀ x ∈ U, 0 ≤ f (v x)) (np : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ c : ℝ, v x ≠ c • v y)
    (h0 : ∀ x ∈ U, h (v x) ≠ 0) (e : ∃ x ∈ U, 0 < h (v x) ∧ f (v x) = 0) :
    ∃ x ∈ U, 0 < h (v x) ∧ f (v x) = 0 ∧ v x ∉ K v (U.erase x) := by
  classical
  let n : I → E d := fun x => (g (v x))⁻¹ • v x
  obtain ⟨H, ⟨φ, r, k⟩, s, _, i⟩ := ij (U.image n) (F := fun y => h y)
    ⟨h, 0, fun x => (sub_zero _).symm⟩
  obtain ⟨z, hz, hz1, hz2⟩ := e
  obtain ⟨x, hx, m⟩ := Finset.exists_max_image (U.filter fun x => f (v x) = 0) (fun x => H (n x))
    ⟨z, Finset.mem_filter.2 ⟨hz, hz2⟩⟩
  obtain ⟨xU, xf⟩ := Finset.mem_filter.1 hx
  have q : ∀ y ∈ U, h (n y) = (g (v y))⁻¹ * h (v y) := fun y _ => by
    simp only [n, map_smul, smul_eq_mul]
  have H1 : 0 < H (n x) := by
    refine lt_of_lt_of_le ?_ (m z (Finset.mem_filter.2 ⟨hz, hz2⟩))
    refine (s _ (Finset.mem_image_of_mem n hz)).1 ?_
    show 0 < h (n z)
    rw [q z hz]
    exact mul_pos (inv_pos.2 (hg z hz)) hz1
  have hx1 : 0 < h (v x) := by
    by_contra c
    have c' : h (v x) < 0 := lt_of_le_of_ne (not_lt.1 c) (h0 x xU)
    have := (s _ (Finset.mem_image_of_mem n xU)).2 (by
      show h (n x) < 0
      rw [q x xU]
      exact mul_neg_of_pos_of_neg (inv_pos.2 (hg x xU)) c')
    linarith
  refine ⟨x, xU, hx1, xf, ?_⟩
  rintro ⟨w, w0, e⟩
  let χ : E d →ₗ[ℝ] ℝ := (H (n x) + r) • g - φ
  have c : ∀ y ∈ U, χ (v y) = g (v y) * (H (n x) - H (n y)) := by
    intro y hy
    have p := (hg y hy).ne'
    show (H (n x) + r) * g (v y) - φ (v y) = _
    rw [k (n y)]
    simp only [n, map_smul, smul_eq_mul]
    field_simp
    ring
  have cx : χ (v x) = 0 := by rw [c x xU]; ring
  have z1 : ∀ y ∈ U.erase x, w y * f (v y) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
      mul_nonneg (w0 y) (hf y (Finset.mem_of_mem_erase hy))).1 ?_
    have := congrArg f e
    rw [xf, map_sum] at this
    simpa using this.symm
  have z2 : ∀ y ∈ U.erase x, 0 ≤ w y * χ (v y) ∧ (w y * χ (v y) = 0 → w y = 0) := by
    intro y hy
    obtain ⟨yx, hy⟩ := Finset.mem_erase.1 hy
    rcases mul_eq_zero.1 (z1 y (Finset.mem_erase.2 ⟨yx, hy⟩)) with t | t
    · rw [t]
      simp
    · have l : H (n y) < H (n x) := by
        refine lt_of_le_of_ne (m y (Finset.mem_filter.2 ⟨hy, t⟩)) fun u => ?_
        have u' := i _ (Finset.mem_image_of_mem n hy) _ (Finset.mem_image_of_mem n xU) u
        apply np y hy x xU yx (g (v y) * (g (v x))⁻¹)
        have u2 : (g (v y))⁻¹ • v y = (g (v x))⁻¹ • v x := u'
        rw [mul_smul, ← u2, smul_smul, mul_inv_cancel₀ (hg y hy).ne', one_smul]
      have p : 0 < χ (v y) := by
        rw [c y hy]
        exact mul_pos (hg y hy) (by linarith)
      exact ⟨mul_nonneg (w0 y) p.le, fun u => (mul_eq_zero.1 u).resolve_right p.ne'⟩
  have z3 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => (z2 y hy).1).1 (by
    have := congrArg χ e
    rw [cx, map_sum] at this
    simpa using this.symm)
  have : v x = 0 := by
    rw [e]
    exact Finset.sum_eq_zero fun y hy => by rw [(z2 y hy).2 (z3 y hy), zero_smul]
  rw [this, map_zero] at hx1
  exact lt_irrefl _ hx1

theorem ba {h f : E 3 →ₗ[ℝ] ℝ} {c u w : E 3} (fc : f c ≠ 0) (fu : f u = 0)
    (fw : f w = 0) (hu : h u = 1) (hw : h w = 1) (n : u ≠ w) (y : E 3) :
    ∃ a b g : ℝ, y = a • c + b • u + g • w := by
  have l : LinearIndependent ℝ ![c, u, w] := by
    rw [Fintype.linearIndependent_iff]
    intro t e
    rw [Fin.sum_univ_three] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at e
    have e1 := congrArg f e
    simp only [map_add, map_smul, fu, fw, map_zero, smul_eq_mul, mul_zero, add_zero] at e1
    have t0 : t 0 = 0 := (mul_eq_zero.1 e1).resolve_right fc
    rw [t0, zero_smul, zero_add] at e
    have e2 := congrArg h e
    simp only [map_add, map_smul, hu, hw, map_zero, smul_eq_mul, mul_one] at e2
    have t2 : t 2 = -t 1 := by linarith
    have t1 : t 1 = 0 := by
      by_contra k
      apply n
      have : t 1 • (u - w) = 0 := by
        rw [t2] at e
        rw [← e]
        module
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left k)
    intro i
    fin_cases i
    · exact t0
    · exact t1
    · show t 2 = 0
      rw [t2, t1, neg_zero]
  have s := l.span_eq_top_of_card_eq_finrank (by simp)
  have m : y ∈ Submodule.span ℝ (Set.range ![c, u, w]) := by
    rw [s]
    trivial
  obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 m
  refine ⟨t 0, t 1, t 2, ?_⟩
  rw [← e, Fin.sum_univ_three]
  rfl

end

end PG.Vi
