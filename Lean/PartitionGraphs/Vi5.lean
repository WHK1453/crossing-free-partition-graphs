import PartitionGraphs.Vi4

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [DecidableEq I] {v : I → E 3}

def L (u e : E 3) (t : ℝ) : E 3 := (1 - t) • u + t • e

theorem hl {h : E 3 →ₗ[ℝ] ℝ} {u e : E 3} {r : ℝ} (a : h u = r) (b : h e = r) (t : ℝ) :
    h (L u e t) = r := by
  rw [L, map_add, map_smul, map_smul, a, b, smul_eq_mul, smul_eq_mul]
  ring

theorem fc {A U : Finset I} {h f : E 3 →ₗ[ℝ] ℝ} {u e q : E 3} {τ : ℝ}
    (hA : ∀ x ∈ A, 0 < h (v x)) (aU : Sc v A U) (fA : ∀ x ∈ A, f (v x) < 0) (fu : f u = 0)
    (fe : f e = 0) (hu : h u = 1) (he : h e = 1) (n : u ≠ e) (t0 : 0 < τ)
    (np : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ c : ℝ, v x ≠ c • v y)
    (cl : ∀ t : ℝ, 0 ≤ t → t < τ → ∀ q ∈ K v U, h q = 1 → q ∉ T v A (L u e t))
    (nw : L u e τ ∉ K v U) (hq : q ∈ K v U) (q1 : h q = 1) (qT : q ∈ T v A (L u e τ)) :
    ∃ x ∈ U, 0 < h (v x) ∧ v x ∉ K v (U.erase x) ∧ (h (v x))⁻¹ • v x ∈ T v A q := by
  obtain ⟨g, _, gU⟩ := aU
  have cU : IsClosed (K v U) := kl (-g) fun x hx => by
    rw [LinearMap.neg_apply]
    linarith [gU x hx]
  obtain ⟨w, ew⟩ : ∃ w, w = L u e τ := ⟨_, rfl⟩
  rw [← ew] at nw qT
  have fw : f w = 0 := by rw [ew]; exact hl fu fe τ
  have hw : h w = 1 := by rw [ew]; exact hl hu he τ
  have uw : u ≠ w := by
    intro z
    apply n
    have : τ • (u - e) = 0 := by
      have k : u - L u e τ = 0 := by rw [← ew, ← z, sub_self]
      rw [← k, L]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left t0.ne')
  obtain ⟨a, ha, s, s0, eq⟩ := qT
  have hs : h a + s = 1 := by
    rw [eq, map_add, map_smul, hw, smul_eq_mul, mul_one] at q1
    exact q1
  have pa : 0 < h a := by
    by_contra z
    have a0 := kz h hA ha (not_lt.1 z)
    rw [a0, map_zero, zero_add] at hs
    rw [a0, hs, one_smul, zero_add] at eq
    rw [eq] at hq
    exact nw hq
  obtain ⟨cA, hc⟩ := nr pa ha
  obtain ⟨c, ec⟩ : ∃ c, c = (h a)⁻¹ • a := ⟨_, rfl⟩
  rw [← ec] at cA hc
  have nc : c ∉ K v U := fun z => by
    have := sk ⟨g, by assumption, gU⟩ cA z
    rw [this, map_zero] at hc
    exact zero_ne_one hc
  have ac : a = (1 - s) • c := by
    rw [ec, smul_smul, show 1 - s = h a by linarith, mul_inv_cancel₀ pa.ne', one_smul]
  have fc : f c ≠ 0 := by
    intro z
    have := kz (-f) (fun x hx => by
      rw [LinearMap.neg_apply]
      linarith [fA x hx]) cA (by rw [LinearMap.neg_apply, z, neg_zero])
    rw [this, map_zero] at hc
    exact zero_ne_one hc
  let Z : Set ℝ := Set.Icc 0 s ∩ {t | (1 - t) • c + t • w ∈ K v U}
  have cZ : IsCompact Z := isCompact_Icc.inter_right (cU.preimage (by fun_prop))
  have sZ : s ∈ Z := ⟨⟨s0, le_rfl⟩, by
    show (1 - s) • c + s • w ∈ K v U
    rw [← ac, ← eq]
    exact hq⟩
  obtain ⟨σ, ⟨⟨σ0, σs⟩, σU⟩, mσ⟩ := cZ.exists_isLeast ⟨s, sZ⟩
  have σU : (1 - σ) • c + σ • w ∈ K v U := σU
  have σp : 0 < σ := lt_of_le_of_ne σ0 fun z => by
    rw [← z] at σU
    simp at σU
    exact nc σU
  have sp : 0 < s := σp.trans_le σs
  obtain ⟨x, hx, p, ex, nx⟩ := v3 σp (by linarith) fc fu fw hc hu hw uw np
    (fun α β γ a0 b0 g0 m => by
      have k : h (α • c + β • u + γ • w) = α + β + γ := by
        simp only [map_add, map_smul, hc, hu, hw, smul_eq_mul, mul_one]
      have k0 : 0 < α + β + γ := by linarith
      obtain ⟨m1, m2⟩ := nr (h := h) (by rw [k]; exact k0) m
      have bg : 0 < β + γ := by linarith
      refine cl (γ * τ / (β + γ)) (div_nonneg (mul_nonneg g0.le t0.le) bg.le) ?_ _ m1 m2
        ⟨((α + β + γ)⁻¹ * α) • c, ks (mul_nonneg (inv_nonneg.2 k0.le) a0.le) cA,
          (α + β + γ)⁻¹ * (β + γ), mul_nonneg (inv_nonneg.2 k0.le) bg.le, ?_⟩
      · rw [div_lt_iff₀ bg]
        nlinarith
      · have r : (β + γ) • L u e (γ * τ / (β + γ)) = β • u + γ • w := by
          have r1 : (β + γ) * (γ * τ / (β + γ)) = γ * τ := mul_div_cancel₀ _ bg.ne'
          have r2 : (β + γ) * (1 - γ * τ / (β + γ)) = β + γ - γ * τ := by
            rw [mul_sub, r1, mul_one]
          rw [L, smul_add, smul_smul, smul_smul, r1, r2, ew, L]
          module
        rw [k, mul_smul, mul_smul, r]
        module)
    (fun α γ a0 g0 l m => by
      have k : h (α • c + γ • w) = α + γ := by
        simp only [map_add, map_smul, hc, hw, smul_eq_mul, mul_one]
      have k0 : 0 < α + γ := by linarith
      obtain ⟨m1, _⟩ := nr (h := h) (by rw [k]; exact k0) m
      have l' : γ / (α + γ) < σ := (div_lt_iff₀ k0).2 l
      have m3 : γ / (α + γ) ∈ Z := by
        refine ⟨⟨div_nonneg g0.le k0.le, l'.le.trans σs⟩, ?_⟩
        show (1 - γ / (α + γ)) • c + (γ / (α + γ)) • w ∈ K v U
        convert m1 using 1
        rw [k, smul_add, smul_smul, smul_smul]
        congr 2
        · field_simp
          ring
        · field_simp
      linarith [mσ m3]) σU
  refine ⟨x, hx, p, nx, ?_⟩
  rw [ex, smul_smul, ← ex, inv_mul_cancel₀ p.ne', one_smul]
  have b1 : 0 ≤ σ / s := div_nonneg σ0 sp.le
  have b2 : σ / s ≤ 1 := (div_le_one sp).2 σs
  have b3 : σ / s * s = σ := div_mul_cancel₀ _ sp.ne'
  refine ⟨(1 - σ / s) • c, ks (by linarith) cA, σ / s, b1, ?_⟩
  have b4 : (σ / s) • q = (σ / s - σ) • c + σ • w := by
    rw [eq, ac, smul_add, smul_smul, smul_smul, b3, mul_sub, b3, mul_one]
  rw [b4]
  module

end

end PG.Vi
