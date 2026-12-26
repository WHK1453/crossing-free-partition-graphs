import PartitionGraphs.Gb1

open scoped Topology

namespace PG.Gb

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] {k : ℕ}

theorem ev {F : ℝ → ℝ} (h : ContinuousAt F 0) (a : 0 < F 0) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < F δ :=
  (h.eventually (lt_mem_nhds a)).filter_mono nhdsWithin_le_nhds

def yy (p : ι → V) (c o : ι → Fin k) (N : Fin k → Fin k → V) (δ : ℝ) (t : ι) : V :=
  p t + δ • N (c t) (o t)

theorem mv {p : ι → V} {c o w : ι → Fin k} {f : Fin k → Fin k → V →ₗ[ℝ] ℝ}
    {g : Fin k → Fin k → ℝ} {a : ι → ℝ} (h : Ct p c o w f g a) {N : Fin k → Fin k → V}
    (n1 : ∀ i j, i ≠ j → f i j (N i j) = 1) (n2 : ∀ i j, i ≠ j → N j i = -N i j)
    (t : ι) (j : Fin k) (q : c t ≠ j) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ (b : Fin k) (u v : ι → ℝ), b ≠ j ∧
    (∀ s, 0 ≤ u s) ∧ (∀ s, 0 ≤ v s) ∧ (∀ s, u s ≠ 0 → s = t ∨ c s = j) ∧
    (∀ s, v s ≠ 0 → s ≠ t ∧ c s = b) ∧ ∑ s, u s = 1 ∧ ∑ s, v s = 1 ∧
    ∑ s, u s • yy p c o N δ s = ∑ s, v s • yy p c o N δ s ∧
    affineSpan ℝ (yy p c o N δ '' {s | u s ≠ 0 ∨ v s ≠ 0}) = ⊤ := by
  classical
  obtain ⟨b, bj, κ0, hb⟩ : ∃ b, b ≠ j ∧ 0 < f b j (p t) + g b j ∧ (c t = b → o t ≠ j) := by
    by_cases e : j = o t
    · subst e
      exact ⟨w t, h.wo t, h.s' t, fun e => absurd e.symm (h.wc t)⟩
    · exact ⟨c t, q, h.s t j q.symm e, fun _ => Ne.symm e⟩
  set κ := f b j (p t) + g b j with hκ
  set m := N (c t) (o t) with hm
  set n := N b j with hn
  set φ := f b j m with hφ
  have fn : f b j n = 1 := n1 b j bj
  obtain ⟨u0, a0, a1⟩ := h.u b j bj (p t - κ • n) 1 (by
    rw [map_sub, map_smul, fn, hκ, smul_eq_mul]
    ring)
  obtain ⟨u1, b0, b1⟩ := h.u b j bj (m - φ • n) 0 (by
    rw [map_sub, map_smul, fn, hφ, smul_eq_mul]
    ring)
  let γ : ℝ → ℝ := fun δ => 2 * δ / (κ + δ * (φ + 1))
  let u : ℝ → ι → ℝ := fun δ s => γ δ * (u0 s + δ * u1 s)
  let σ : ℝ → ℝ := fun δ => ∑ s ∈ T c o b j, u δ s
  have cd : ContinuousAt (fun δ : ℝ => κ + δ * (φ + 1)) 0 := by fun_prop
  have cg : ContinuousAt γ 0 := by
    have c2 : ContinuousAt (fun δ : ℝ => 2 * δ) 0 := by fun_prop
    have c3 : κ + 0 * (φ + 1) ≠ 0 := by
      rw [zero_mul, add_zero]
      exact κ0.ne'
    exact c2.div cd c3
  have g0 : γ 0 = 0 := by simp [γ]
  have cu : ∀ s, ContinuousAt (fun δ => u δ s) 0 := fun s => cg.mul (by fun_prop)
  have cs : ContinuousAt σ 0 := by
    show ContinuousAt (fun δ => ∑ s ∈ T c o b j, u δ s) 0
    exact tendsto_finsetSum _ fun s _ => cu s
  have uz : ∀ s, u 0 s = 0 := fun s => by simp [u, g0]
  have sz : σ 0 = 0 := Finset.sum_eq_zero fun s _ => uz s
  have p1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s, 0 < a s + u δ s - σ δ * a s :=
    Filter.eventually_all.2 fun s => ev ((continuousAt_const.add (cu s)).sub
      (cs.mul continuousAt_const)) (by simpa [uz, sz] using h.a0 s)
  have p2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s, 0 < a s - u δ s - σ δ * a s :=
    Filter.eventually_all.2 fun s => ev ((continuousAt_const.sub (cu s)).sub
      (cs.mul continuousAt_const)) (by simpa [uz, sz] using h.a0 s)
  have p3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < κ + δ * (φ + 1) := ev cd (by simpa using κ0)
  filter_upwards [p1, p2, p3, self_mem_nhdsWithin] with δ q1 q2 q3 q4
  have d0 : 0 < δ := q4
  have γ0 : 0 < γ δ := div_pos (by linarith) q3
  have γe : γ δ * (κ + δ * (φ + 1)) = 2 * δ := div_mul_cancel₀ _ q3.ne'
  have tj : t ∉ T c o j b := fun z => q (mT.1 z).1
  have tb : t ∉ T c o b j := fun z => hb (mT.1 z).1 (mT.1 z).2
  have r0 : σ δ + ∑ s ∈ T c o j b, u δ s = γ δ := by
    simp only [σ, u, ← Finset.mul_sum, Finset.sum_add_distrib]
    have := a0
    have := b0
    linear_combination γ δ * a0 + γ δ * δ * b0
  have r1 : ∑ s ∈ T c o b j, u δ s • p s + ∑ s ∈ T c o j b, u δ s • p s =
      γ δ • (p t - κ • n + δ • (m - φ • n)) := by
    rw [← a1, ← b1]
    simp only [u, mul_smul, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    module
  refine ⟨b, fun s => (if s = t then γ δ else 0) +
    (if s ∈ T c o j b then a s - u δ s - σ δ * a s else 0),
    fun s => if s ∈ T c o b j then a s + u δ s - σ δ * a s else 0, bj, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro s
    refine add_nonneg ?_ ?_
    · split_ifs
      · exact γ0.le
      · exact le_rfl
    · split_ifs
      · exact (q2 s).le
      · exact le_rfl
  · intro s
    show (0 : ℝ) ≤ if s ∈ T c o b j then a s + u δ s - σ δ * a s else 0
    split_ifs
    · exact (q1 s).le
    · exact le_rfl
  · intro s hs
    by_contra z
    push Not at z
    exact hs (by simp [z.1, show s ∉ T c o j b from fun y => z.2 (mT.1 y).1])
  · intro s hs
    have y : s ∈ T c o b j := by
      by_contra z
      exact hs (by simp [z])
    exact ⟨fun e => tb (e ▸ y), (mT.1 y).1⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h.a1 j b bj.symm]
    linarith
  · simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h.a1 b j bj]
    show 1 + σ δ - σ δ * 1 = 1
    ring
  · have e1 : ∀ v : ι → ℝ, ∑ s ∈ T c o b j, v s • yy p c o N δ s =
        ∑ s ∈ T c o b j, v s • p s + (δ * ∑ s ∈ T c o b j, v s) • n := by
      intro v
      rw [Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [yy, (mT.1 hs).1, (mT.1 hs).2]
      module
    have e2 : ∀ v : ι → ℝ, ∑ s ∈ T c o j b, v s • yy p c o N δ s =
        ∑ s ∈ T c o j b, v s • p s - (δ * ∑ s ∈ T c o j b, v s) • n := by
      intro v
      rw [Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [yy, (mT.1 hs).1, (mT.1 hs).2, n2 b j bj]
      module
    simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_mem, Finset.univ_inter]
    rw [e1, e2]
    simp only [sub_smul, add_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul,
      ← Finset.mul_sum, ← Finset.smul_sum]
    rw [h.a1 b j bj, h.a1 j b bj.symm, h.e b j bj]
    have w1 : ∑ s ∈ T c o j b, u δ s = γ δ - σ δ := by linarith
    have w2 : ∑ s ∈ T c o b j, u δ s • p s =
        γ δ • (p t - κ • n + δ • (m - φ • n)) - ∑ s ∈ T c o j b, u δ s • p s := by
      rw [← r1]
      abel
    have w3 : ∑ s ∈ T c o b j, u δ s = σ δ := rfl
    rw [w1, w2, w3]
    show γ δ • (p t + δ • m) + _ = _
    have w4 : (2 * δ) • n = (γ δ * (κ + δ * (φ + 1))) • n := by rw [γe]
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at w4
    rw [← neg_zero, ← w4]
    module
  · refine sp h n1 n2 d0.ne' bj fun s hs => ?_
    rcases hs with hs | hs
    · right
      show (if s ∈ T c o b j then a s + u δ s - σ δ * a s else 0) ≠ 0
      rw [ite_eq_left hs]
      exact (q1 s).ne'
    · left
      show (if s = t then γ δ else 0) +
        (if s ∈ T c o j b then a s - u δ s - σ δ * a s else 0) ≠ 0
      rw [ite_eq_left hs, ite_eq_right (fun e : s = t => tj (e ▸ hs)), zero_add]
      exact (q2 s).ne'

theorem pos {p : ι → V} {c o w : ι → Fin k} {f : Fin k → Fin k → V →ₗ[ℝ] ℝ}
    {g : Fin k → Fin k → ℝ} {a : ι → ℝ} (h : Ct p c o w f g a) {N : Fin k → Fin k → V}
    (n1 : ∀ i j, i ≠ j → f i j (N i j) = 1) (t : ι) (j : Fin k) (q : c t ≠ j) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < f (c t) j (yy p c o N δ t) + g (c t) j := by
  by_cases e : j = o t
  · subst e
    filter_upwards [self_mem_nhdsWithin] with δ d
    have d0 : 0 < δ := d
    have := h.z t
    rw [yy, map_add, map_smul, n1 _ _ q, smul_eq_mul]
    linarith
  · refine ev (F := fun δ => f (c t) j (yy p c o N δ t) + g (c t) j) ?_ ?_
    · simp only [yy, map_add, map_smul, smul_eq_mul]
      fun_prop
    · simpa [yy] using h.s t j q.symm e

theorem ws {p : ι → V} {c o w : ι → Fin k} {f : Fin k → Fin k → V →ₗ[ℝ] ℝ}
    {g : Fin k → Fin k → ℝ} {a : ι → ℝ} (h : Ct p c o w f g a) : ∃ x : ι → V,
    (∀ i j, i ≠ j → (∀ t, c t = i → f j i (x t) < -g j i) ∧ ∀ t, c t = j → -g j i < f j i (x t)) ∧
    ∀ t j, c t ≠ j → ∃ (b : Fin k) (u v : ι → ℝ), b ≠ j ∧
    (∀ s, 0 ≤ u s) ∧ (∀ s, 0 ≤ v s) ∧ (∀ s, u s ≠ 0 → s = t ∨ c s = j) ∧
    (∀ s, v s ≠ 0 → s ≠ t ∧ c s = b) ∧ ∑ s, u s = 1 ∧ ∑ s, v s = 1 ∧
    ∑ s, u s • x s = ∑ s, v s • x s ∧
    affineSpan ℝ (x '' {s | u s ≠ 0 ∨ v s ≠ 0}) = ⊤ := by
  obtain ⟨N, n1, n2⟩ := nm h
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t j, c t ≠ j →
      0 < f (c t) j (yy p c o N δ t) + g (c t) j :=
    Filter.eventually_all.2 fun t => Filter.eventually_all.2 fun j =>
      Filter.eventually_imp_distrib_left.2 fun q => pos h n1 t j q
  have e2 := Filter.eventually_all.2 fun t => Filter.eventually_all.2 fun j =>
      Filter.eventually_imp_distrib_left.2 fun q => mv h n1 n2 t j q
  obtain ⟨δ, d1, d2⟩ := (e1.and e2).exists
  refine ⟨yy p c o N δ, ?_, d2⟩
  intro i j q
  constructor
  · intro t ht
    have := d1 t j (by rw [ht]; exact q)
    rw [ht] at this
    rw [h.fa i j, h.ga i j, LinearMap.neg_apply]
    linarith
  · intro t ht
    have := d1 t i (by rw [ht]; exact q.symm)
    rw [ht] at this
    linarith

end A

end

end PG.Gb
