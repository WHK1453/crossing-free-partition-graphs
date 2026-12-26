import PartitionGraphs.Gb4

namespace PG.Gb

noncomputable section

def D {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (c o : ι → Fin k) (i j : Fin k) : Finset ι :=
  T c o i j ∪ T c o j i

def lf {m : ℕ} (f : Fin m → ℤ) : E m →ₗ[ℝ] ℝ :=
  ∑ b, (f b : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) b

theorem sd {ι : Type} (s : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem lfa {m : ℕ} (f : Fin m → ℤ) (x : E m) : lf f x = ∑ b, (f b : ℝ) * x b := by
  simp [lf, LinearMap.sum_apply]

theorem ofi {m k N : ℕ} (p : Fin N → Fin m → ℤ) (c o w : Fin N → Fin k) (a : Fin N → ℤ)
    (M Q : ℤ) (f n : Fin k → Fin k → Fin m → ℤ) (g : Fin k → Fin k → ℤ) (u : Fin N → Fin m → ℤ)
    (v : Fin N → ℤ) (hM : 0 < M) (hQ : 0 < Q)
    (h1 : ∀ t, c t ≠ o t ∧ w t ≠ c t ∧ w t ≠ o t ∧ 0 < a t)
    (h2 : ∀ t, ∑ b, f (c t) (o t) b * p t b + g (c t) (o t) = 0)
    (h3 : ∀ t, 0 < ∑ b, f (w t) (o t) b * p t b + g (w t) (o t))
    (h4 : ∀ t j, j ≠ c t → j ≠ o t → 0 < ∑ b, f (c t) j b * p t b + g (c t) j)
    (h5 : ∀ i j, g j i = -g i j ∧ ∀ b, f j i b = -f i j b)
    (h6 : ∀ i j, i ≠ j → ∑ t ∈ T c o i j, a t = M ∧ ∑ b, f i j b * n i j b = Q)
    (h7 : ∀ i j, i ≠ j → ∀ b, ∑ t ∈ T c o i j, a t * p t b = ∑ t ∈ T c o j i, a t * p t b)
    (h8 : ∀ i j, i ≠ j → ∀ b e, ∑ t ∈ D c o i j, u t b * p t e + f i j b * n i j e =
      if b = e then Q else 0)
    (h9 : ∀ i j, i ≠ j → ∀ b, ∑ t ∈ D c o i j, u t b = 0)
    (h10 : ∀ i j, i ≠ j → ∀ e, ∑ t ∈ D c o i j, v t * p t e + g i j * n i j e = 0)
    (h11 : ∀ i j, i ≠ j → ∑ t ∈ D c o i j, v t = Q) :
    Ct (fun t b => (p t b : ℝ) : Fin N → E m) c o w (fun i j => lf (f i j))
      (fun i j => (g i j : ℝ)) (fun t => (a t : ℝ) / M) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine ⟨fun t => (h1 t).1, fun t => (h1 t).2.1, fun t => (h1 t).2.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro i j
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.neg_apply, lfa, lfa, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [(h5 i j).2 b]
    push_cast
    ring
  · intro i j
    have := (h5 i j).1
    exact_mod_cast this
  · intro t
    rw [lfa]
    exact_mod_cast h2 t
  · intro t j a b
    rw [lfa]
    exact_mod_cast h4 t j a b
  · intro t
    rw [lfa]
    exact_mod_cast h3 t
  · intro t
    have : (0 : ℝ) < a t := by exact_mod_cast (h1 t).2.2.2
    positivity
  · intro i j q
    have : (∑ t ∈ T c o i j, (a t : ℝ)) = M := by exact_mod_cast (h6 i j q).1
    rw [← sd, this, div_self M0.ne']
  · intro i j q
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
    rw [← sd, ← sd]
    congr 1
    exact_mod_cast h7 i j q b
  · intro i j q
    refine ⟨fun b => (n i j b : ℝ) / Q, ?_⟩
    have : (∑ b, (f i j b : ℝ) * n i j b) = Q := by exact_mod_cast (h6 i j q).2
    rw [lfa]
    simp only [← mul_div_assoc]
    rw [← sd, this, div_self Q0.ne']
  · intro i j q x s hx
    rw [lfa] at hx
    refine ⟨fun t => (∑ b, x b * u t b + s * v t) / Q, ?_, ?_⟩
    · rw [← Finset.sum_union (dj q)]
      show ∑ t ∈ D c o i j, _ = _
      rw [← sd, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
      have e1 : ∀ b, ∑ t ∈ D c o i j, x b * (u t b : ℝ) = 0 := by
        intro b
        have : ∑ t ∈ D c o i j, (u t b : ℝ) = 0 := by exact_mod_cast h9 i j q b
        rw [← Finset.mul_sum, this, mul_zero]
      have e2 : ∑ t ∈ D c o i j, (v t : ℝ) = Q := by exact_mod_cast h11 i j q
      simp only [e1, e2]
      simp [Q0.ne']
    · rw [← Finset.sum_union (dj q)]
      show ∑ t ∈ D c o i j, _ = _
      funext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
      rw [← sd]
      have e0 : ∀ t, (∑ b, x b * (u t b : ℝ) + s * v t) * p t e =
          ∑ b, x b * (u t b * p t e) + s * (v t * p t e) := by
        intro t
        rw [add_mul, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun b _ => by ring
        · ring
      simp only [e0]
      rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
      have e1 : ∀ b, ∑ t ∈ D c o i j, x b * ((u t b : ℝ) * p t e) =
          (if b = e then x b * Q else 0) - f i j b * x b * n i j e := by
        intro b
        have : ∑ t ∈ D c o i j, (u t b : ℝ) * p t e + f i j b * n i j e =
            if b = e then (Q : ℝ) else 0 := by exact_mod_cast h8 i j q b e
        rw [← Finset.mul_sum, eq_sub_of_add_eq this]
        split_ifs <;> ring
      have e2 : ∑ t ∈ D c o i j, (v t : ℝ) * p t e + g i j * n i j e = 0 := by
        exact_mod_cast h10 i j q e
      simp only [e1]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, eq_neg_of_add_eq_zero_left e2,
        Finset.sum_ite_eq' Finset.univ e, ite_eq_left (Finset.mem_univ e), div_eq_iff Q0.ne']
      linear_combination -(n i j e : ℝ) * hx

end

end PG.Gb
