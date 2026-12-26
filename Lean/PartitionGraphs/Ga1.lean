import PartitionGraphs.Com

namespace PG.Ga

open scoped Topology Matrix

noncomputable section

theorem pe {X I J : Type*} [TopologicalSpace X] [Fintype I] [DecidableEq I] [Fintype J]
    (A : X → Matrix I J ℝ) (hA : Continuous A) (x : X) (R : Matrix J I ℝ)
    (h : (A x * R).det ≠ 0) (z : J → ℝ) (hz : A x *ᵥ z = 0) (U : (J → ℝ) → Prop)
    (hU : ∀ᶠ w in 𝓝 z, U w) :
    ∀ᶠ y in 𝓝 x, ∃ q : I → ℝ, A y *ᵥ (z - R *ᵥ q) = 0 ∧ U (z - R *ᵥ q) := by
  have c1 : Continuous fun y => (A y * R).det := (hA.matrix_mul continuous_const).matrix_det
  have c2 : Continuous fun y => (A y * R).adjugate :=
    (hA.matrix_mul continuous_const).matrix_adjugate
  have c3 : Continuous fun y => A y *ᵥ z := hA.matrix_mulVec continuous_const
  let q : X → I → ℝ := fun y => ((A y * R).det)⁻¹ • ((A y * R).adjugate *ᵥ (A y *ᵥ z))
  have c4 : ContinuousAt (fun y => z - R *ᵥ q y) x := by
    have t : ContinuousAt q x :=
      (c1.continuousAt.inv₀ h).smul (c2.matrix_mulVec c3).continuousAt
    have t' : Continuous fun v : I → ℝ => z - R *ᵥ v :=
      continuous_const.sub (continuous_const.matrix_mulVec continuous_id)
    exact ContinuousAt.comp (f := q) (g := fun v => z - R *ᵥ v) t'.continuousAt t
  have e0 : z - R *ᵥ q x = z := by
    simp only [q, hz, Matrix.mulVec_zero, smul_zero, sub_zero]
  have k1 : ∀ᶠ y in 𝓝 x, (A y * R).det ≠ 0 := c1.continuousAt.eventually_ne h
  have k2 : ∀ᶠ y in 𝓝 x, U (z - R *ᵥ q y) := by
    refine c4.eventually ?_
    show ∀ᶠ w in 𝓝 (z - R *ᵥ q x), U w
    rw [e0]
    exact hU
  filter_upwards [k1, k2] with y a b
  refine ⟨q y, ?_, b⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  simp only [q]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ a, one_smul, sub_self]

def hm {d : ℕ} (p : E d) : Option (Fin d) → ℝ
  | none => 1
  | some i => p i

theorem hm_c {d : ℕ} (i : Option (Fin d)) : Continuous fun p : E d => hm p i := by
  cases i with
  | none => exact continuous_const
  | some i => exact continuous_apply i

theorem dt {d n : ℕ} (x : Fin n → E d) (g : Fin n → ℝ)
    (h : affineSpan ℝ (x '' {s | g s ≠ 0}) = ⊤) :
    ((Matrix.of fun i s => g s * hm (x s) i : Matrix (Option (Fin d)) (Fin n) ℝ) *
      (Matrix.of fun i s => g s * hm (x s) i : Matrix (Option (Fin d)) (Fin n) ℝ)ᵀ).det ≠ 0 := by
  intro e
  obtain ⟨w, n0, z⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
  apply n0
  rw [← Matrix.vecMul_vecMul] at z
  have t := congrArg (fun v => v ⬝ᵥ w) z
  simp only [zero_dotProduct] at t
  rw [Matrix.vecMul_transpose, dotProduct_comm, Matrix.dotProduct_mulVec] at t
  have t1 := dotProduct_self_eq_zero.1 t
  have t2 : ∀ s, g s ≠ 0 → w none + ∑ i, w (some i) * x s i = 0 := by
    intro s hs
    have r := congrFun t1 s
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Fintype.sum_option, hm,
      Pi.zero_apply] at r
    have r' : g s * (w none + ∑ i, w (some i) * x s i) = 0 := by
      rw [← r, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    exact (mul_eq_zero.1 r').resolve_left hs
  let f : E d →ₗ[ℝ] ℝ := ∑ i, w (some i) • LinearMap.proj i
  have hf : ∀ y, f y = ∑ i, w (some i) * y i := fun y => by simp [f]
  have t3 : ∀ y : E d, w none + f y = 0 := by
    intro y
    have m : y ∈ affineSpan ℝ (x '' {s | g s ≠ 0}) := by
      rw [h]
      exact AffineSubspace.mem_top ℝ _ y
    refine affineSpan_induction (p := fun y => w none + f y = 0) m ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      rw [hf]
      exact t2 s hs
    · intro a u v b hu hv hb
      rw [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, smul_eq_mul]
      linear_combination a * hu - a * hv + hb
  have t4 : w none = 0 := by
    have r := t3 0
    rw [map_zero, add_zero] at r
    exact r
  funext i
  cases i with
  | none => exact t4
  | some i =>
    have r := t3 (Pi.single i 1)
    rw [t4, zero_add, hf] at r
    simpa [Pi.single_apply] using r

def Wn {d n k : ℕ} (y : Fin n → E d) (c : Fin n → Fin k) (t : Fin n) (j : Fin k) : Prop :=
  ∃ (b : Fin k) (u v : Fin n → ℝ), b ≠ j ∧
    (∀ s, 0 ≤ u s) ∧ (∀ s, 0 ≤ v s) ∧ (∀ s, u s ≠ 0 → s = t ∨ c s = j) ∧
    (∀ s, v s ≠ 0 → s ≠ t ∧ c s = b) ∧ ∑ s, u s = 1 ∧ ∑ s, v s = 1 ∧
    ∑ s, u s • y s = ∑ s, v s • y s

theorem op {d n k : ℕ} {x : Fin n → E d} {c : Fin n → Fin k} (h : Ws d n k x c) (t : Fin n)
    (j : Fin k) (a : c t ≠ j) (a' : ∃ s, s ≠ t ∧ c s = c t) : ∀ᶠ y in 𝓝 x, Wn y c t j := by
  classical
  obtain ⟨b, u, v, bj, u0, v0, us, vs, u1, v1, uv, sp⟩ := h.c t j a a'
  have dj : ∀ s, u s ≠ 0 → v s = 0 := by
    intro s hs
    by_contra n
    obtain ⟨p, q⟩ := vs s n
    rcases us s hs with r | r
    · exact p r
    · exact bj (q.symm.trans r)
  let g : Fin n → ℝ := fun s => if u s ≠ 0 then 1 else if v s ≠ 0 then -1 else 0
  have g1 : ∀ s, u s ≠ 0 → g s = 1 := fun s p => ite_eq_left p
  have g2 : ∀ s, v s ≠ 0 → g s = -1 := fun s p => by
    have q : ¬u s ≠ 0 := fun r => p (dj s r)
    simp only [g]
    rw [ite_eq_right q, ite_eq_left p]
  have g3 : ∀ s, u s = 0 → v s = 0 → g s = 0 := fun s p q => by simp [g, p, q]
  have gs : {s | g s ≠ 0} = {s | u s ≠ 0 ∨ v s ≠ 0} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro p
      by_contra q
      push Not at q
      exact p (g3 s q.1 q.2)
    · rintro (p | p)
      · rw [g1 s p]
        norm_num
      · rw [g2 s p]
        norm_num
  let A : (Fin n → E d) → Matrix (Option (Fin d)) (Fin n) ℝ :=
    fun y => Matrix.of fun i s => g s * hm (y s) i
  have Ac : Continuous A := by
    refine continuous_matrix fun i s => ?_
    exact continuous_const.mul ((hm_c i).comp (continuous_apply s))
  have gz : ∀ s, g s * (u s + v s) = u s - v s := by
    intro s
    by_cases p : u s = 0
    · by_cases q : v s = 0
      · rw [p, q]
        ring
      · rw [g2 s q, p]
        ring
    · rw [g1 s p, dj s p]
      ring
  have Az : A x *ᵥ (u + v) = 0 := by
    funext i
    have r : (A x *ᵥ (u + v)) i = ∑ s, u s * hm (x s) i - ∑ s, v s * hm (x s) i := by
      rw [← Finset.sum_sub_distrib]
      show ∑ s, g s * hm (x s) i * (u s + v s) = _
      refine Finset.sum_congr rfl fun s _ => ?_
      linear_combination hm (x s) i * gz s
    rw [r]
    cases i with
    | none => simp [hm, u1, v1]
    | some i =>
      have q : (∑ s, u s • x s) i = (∑ s, v s • x s) i := by rw [uv]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at q
      simp only [hm, Pi.zero_apply]
      rw [q, sub_self]
  have hU : ∀ᶠ w in 𝓝 (u + v), ∀ s, 0 < u s + v s → 0 < w s := by
    rw [Filter.eventually_all]
    intro s
    by_cases p : 0 < u s + v s
    · have q : ∀ᶠ w : Fin n → ℝ in 𝓝 (u + v), 0 < w s :=
        (isOpen_lt continuous_const (continuous_apply s)).mem_nhds p
      exact q.mono fun w r _ => r
    · exact Filter.Eventually.of_forall fun w r => absurd r p
  have D : (A x * (A x)ᵀ).det ≠ 0 := dt x g (by rw [gs]; exact sp)
  filter_upwards [pe A Ac x (A x)ᵀ D (u + v) Az _ hU] with y hy
  obtain ⟨q, q1, q2⟩ := hy
  generalize hw : u + v - (A x)ᵀ *ᵥ q = w at q1 q2
  have w0 : ∀ s, u s = 0 → v s = 0 → w s = 0 := by
    intro s p r
    rw [← hw]
    show u s + v s - ∑ i, g s * hm (x s) i * q i = 0
    rw [p, r, g3 s p r]
    simp
  have wu : ∀ s, u s ≠ 0 → 0 < w s := fun s p =>
    q2 s (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (u0 s) (Ne.symm p)) (v0 s))
  have wv : ∀ s, v s ≠ 0 → 0 < w s := fun s p =>
    q2 s (add_pos_of_nonneg_of_pos (u0 s) (lt_of_le_of_ne (v0 s) (Ne.symm p)))
  let u' : Fin n → ℝ := fun s => if u s ≠ 0 then w s else 0
  let v' : Fin n → ℝ := fun s => if v s ≠ 0 then w s else 0
  have pu : ∀ s, 0 ≤ u' s := by
    intro s
    by_cases p : u s ≠ 0
    · simp only [u', ite_eq_left p]
      exact (wu s p).le
    · simp only [u', ite_eq_right p, le_refl]
  have pv : ∀ s, 0 ≤ v' s := by
    intro s
    by_cases p : v s ≠ 0
    · simp only [v', ite_eq_left p]
      exact (wv s p).le
    · simp only [v', ite_eq_right p, le_refl]
  have su : ∀ s, u' s ≠ 0 → u s ≠ 0 := by
    intro s p q
    apply p
    simp [u', q]
  have sv : ∀ s, v' s ≠ 0 → v s ≠ 0 := by
    intro s p q
    apply p
    simp [v', q]
  have gw : ∀ s, g s * w s = u' s - v' s := by
    intro s
    by_cases p : u s = 0
    · by_cases r : v s = 0
      · rw [g3 s p r]
        simp [u', v', p, r]
      · rw [g2 s r]
        simp [u', v', p, r]
    · rw [g1 s p]
      simp [u', v', p, dj s p]
  have ev : ∀ i, ∑ s, u' s * hm (y s) i = ∑ s, v' s * hm (y s) i := by
    intro i
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have r : (A y *ᵥ w) i = 0 := congrFun q1 i
    rw [← r]
    show _ = ∑ s, g s * hm (y s) i * w s
    refine Finset.sum_congr rfl fun s _ => ?_
    linear_combination -(hm (y s) i) * gw s
  have e0 : ∑ s, u' s = ∑ s, v' s := by simpa [hm] using ev none
  have ps : 0 < ∑ s, u' s := by
    obtain ⟨s, _, p⟩ : ∃ s ∈ Finset.univ, u s ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [u1]; exact one_ne_zero)
    refine Finset.sum_pos' (fun s _ => pu s) ⟨s, Finset.mem_univ s, ?_⟩
    simp only [u', ite_eq_left p]
    exact wu s p
  have mp := inv_pos.2 ps
  generalize hm' : (∑ s, u' s)⁻¹ = m at mp
  have m1 : m * ∑ s, u' s = 1 := by
    rw [← hm']
    exact inv_mul_cancel₀ ps.ne'
  refine ⟨b, fun s => m * u' s, fun s => m * v' s, bj, fun s => mul_nonneg mp.le (pu s),
    fun s => mul_nonneg mp.le (pv s), fun s p => us s (su s (right_ne_zero_of_mul p)),
    fun s p => vs s (sv s (right_ne_zero_of_mul p)), ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, m1]
  · rw [← Finset.mul_sum, ← e0, m1]
  · funext i
    have r := ev (some i)
    simp only [hm] at r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, r]

end

end PG.Ga
