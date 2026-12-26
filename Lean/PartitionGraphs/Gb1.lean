import PartitionGraphs.Com

open scoped Topology

namespace PG.Gb

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] {k : ℕ}

def T (c o : ι → Fin k) (i j : Fin k) : Finset ι :=
  Finset.univ.filter fun t => c t = i ∧ o t = j

theorem mT {c o : ι → Fin k} {i j : Fin k} {t : ι} : t ∈ T c o i j ↔ c t = i ∧ o t = j := by
  simp [T]

structure Ct (p : ι → V) (c o w : ι → Fin k) (f : Fin k → Fin k → V →ₗ[ℝ] ℝ)
    (g : Fin k → Fin k → ℝ) (a : ι → ℝ) : Prop where
  co : ∀ t, c t ≠ o t
  wc : ∀ t, w t ≠ c t
  wo : ∀ t, w t ≠ o t
  fa : ∀ i j, f j i = -f i j
  ga : ∀ i j, g j i = -g i j
  z : ∀ t, f (c t) (o t) (p t) + g (c t) (o t) = 0
  s : ∀ t j, j ≠ c t → j ≠ o t → 0 < f (c t) j (p t) + g (c t) j
  s' : ∀ t, 0 < f (w t) (o t) (p t) + g (w t) (o t)
  a0 : ∀ t, 0 < a t
  a1 : ∀ i j, i ≠ j → ∑ t ∈ T c o i j, a t = 1
  e : ∀ i j, i ≠ j → ∑ t ∈ T c o i j, a t • p t = ∑ t ∈ T c o j i, a t • p t
  n : ∀ i j, i ≠ j → ∃ n, f i j n = 1
  u : ∀ i j, i ≠ j → ∀ (x : V) (s : ℝ), f i j x + s * g i j = 0 → ∃ u : ι → ℝ,
    ∑ t ∈ T c o i j, u t + ∑ t ∈ T c o j i, u t = s ∧
    ∑ t ∈ T c o i j, u t • p t + ∑ t ∈ T c o j i, u t • p t = x

theorem aff {x : ι → V} {μ : ι → ℝ} {S : Set ι} {y : V} (h : ∀ s, μ s ≠ 0 → s ∈ S)
    (a : ∑ s, μ s = 1) (e : ∑ s, μ s • x s = y) : y ∈ affineSpan ℝ (x '' S) := by
  classical
  rw [← e, ← Finset.affineCombination_eq_linear_combination _ _ _ a]
  exact affineCombination_mem_affineSpan_image a (fun i _ hi => by
    by_contra q
    exact hi (h i q)) x

theorem dj {c o : ι → Fin k} {i j : Fin k} (h : i ≠ j) : Disjoint (T c o i j) (T c o j i) := by
  rw [Finset.disjoint_left]
  intro t a b
  exact h ((mT.1 a).1.symm.trans (mT.1 b).1)

theorem nm {p : ι → V} {c o w : ι → Fin k} {f : Fin k → Fin k → V →ₗ[ℝ] ℝ}
    {g : Fin k → Fin k → ℝ} {a : ι → ℝ} (h : Ct p c o w f g a) :
    ∃ N : Fin k → Fin k → V, (∀ i j, i ≠ j → f i j (N i j) = 1) ∧
      ∀ i j, i ≠ j → N j i = -N i j := by
  choose! n hn using h.n
  refine ⟨fun i j => if i < j then n i j else -n j i, ?_, ?_⟩
  · intro i j q
    by_cases l : i < j
    · simp only [ite_eq_left l]
      exact hn i j q
    · simp only [ite_eq_right l]
      rw [map_neg, h.fa j i, LinearMap.neg_apply, neg_neg, hn j i q.symm]
  · intro i j q
    rcases lt_or_gt_of_ne q with l | l
    · simp only [ite_eq_left l, ite_eq_right (not_lt.2 l.le)]
    · simp only [ite_eq_left l, ite_eq_right (not_lt.2 l.le), neg_neg]

theorem sp {p : ι → V} {c o w : ι → Fin k} {f : Fin k → Fin k → V →ₗ[ℝ] ℝ}
    {g : Fin k → Fin k → ℝ} {a : ι → ℝ} (h : Ct p c o w f g a) {N : Fin k → Fin k → V}
    (n1 : ∀ i j, i ≠ j → f i j (N i j) = 1) (n2 : ∀ i j, i ≠ j → N j i = -N i j)
    {δ : ℝ} (d : δ ≠ 0) {i j : Fin k} (q : i ≠ j) {S : Set ι}
    (hS : ∀ s, s ∈ T c o i j ∨ s ∈ T c o j i → s ∈ S) :
    affineSpan ℝ ((fun t => p t + δ • N (c t) (o t)) '' S) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro y _
  set r := f i j y + g i j with hr
  obtain ⟨u, u1, u2⟩ := h.u i j q (y - r • N i j) 1 (by
    rw [map_sub, map_smul, n1 i j q, hr, smul_eq_mul]
    ring)
  set A := ∑ t ∈ T c o i j, u t with hA
  set B := ∑ t ∈ T c o j i, u t with hB
  let C := (r - δ * (A - B)) / (2 * δ)
  have hC : C * (2 * δ) = r - δ * (A - B) := div_mul_cancel₀ _ (by positivity)
  have e1 : ∀ v : ι → ℝ, ∑ t ∈ T c o i j, v t • (p t + δ • N (c t) (o t)) =
      ∑ t ∈ T c o i j, v t • p t + (δ * ∑ t ∈ T c o i j, v t) • N i j := by
    intro v
    rw [Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [(mT.1 ht).1, (mT.1 ht).2]
    module
  have e2 : ∀ v : ι → ℝ, ∑ t ∈ T c o j i, v t • (p t + δ • N (c t) (o t)) =
      ∑ t ∈ T c o j i, v t • p t - (δ * ∑ t ∈ T c o j i, v t) • N i j := by
    intro v
    rw [Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [(mT.1 ht).1, (mT.1 ht).2, n2 i j q]
    module
  let μ : ι → ℝ := fun s => (if s ∈ T c o i j then u s + C * a s else 0) +
    if s ∈ T c o j i then u s - C * a s else 0
  refine aff (μ := μ) ?_ ?_ ?_
  · intro s hs
    apply hS
    by_contra z
    push Not at z
    exact hs (by simp [μ, z.1, z.2])
  · simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h.a1 i j q, h.a1 j i q.symm, ← hA, ← hB]
    linarith
  · simp only [μ, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_mem,
      Finset.univ_inter]
    have k1 := e1 fun s => u s + C * a s
    have k2 := e2 fun s => u s - C * a s
    simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul,
      ← Finset.mul_sum, ← Finset.smul_sum] at k1 k2 ⊢
    rw [h.a1 i j q, ← hA] at k1
    rw [h.a1 j i q.symm, ← hB, ← h.e i j q] at k2
    rw [k1, k2]
    have k3 : y = (∑ t ∈ T c o i j, u t • p t + ∑ t ∈ T c o j i, u t • p t) + r • N i j := by
      rw [u2]
      module
    have k4 : r • N i j = (C * (2 * δ) + δ * (A - B)) • N i j := by
      rw [hC]
      congr 1
      ring
    rw [k4] at k3
    rw [k3]
    module

end A

end

end PG.Gb
