import PartitionGraphs.Vi5

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [DecidableEq I] {v : I → E 3}

def Nm (v : I → E 3) (h : E 3 →ₗ[ℝ] ℝ) (x : I) : E 3 := (h (v x))⁻¹ • v x

theorem nz {h : E 3 →ₗ[ℝ] ℝ} {q : E 3} (a : h q = 1) : q ≠ 0 := by
  intro z
  rw [z, map_zero] at a
  exact zero_ne_one a

theorem fi' {A : Finset I} {D : Finset (Finset I)} {h : E 3 →ₗ[ℝ] ℝ}
    (hA : ∀ x ∈ A, 0 < h (v x)) (hU : ∀ U ∈ D, Sc v A U)
    (hD : ∀ U ∈ D, ∀ U' ∈ D, U ≠ U' → Sc v U U') {U : Finset I} {x : I} (UD : U ∈ D)
    (hx : x ∈ U) (p : 0 < h (v x)) (n : v x ∉ K v (U.erase x))
    (c : ∀ U' ∈ D, ∀ q ∈ K v U', h q = 1 → q ∈ T v A (Nm v h x) → q = Nm v h x) :
    ∀ U' ∈ D, Sc v (insert x A) (U'.erase x) := by
  intro U' h1
  have hB : ∀ y ∈ insert x A, 0 < h (v y) := by
    intro y hy
    rcases Finset.mem_insert.1 hy with r | r
    · rw [r]
      exact p
    · exact hA y r
  obtain ⟨g, _, gU⟩ := hU U' h1
  refine al h (-g) hB (fun y hy => ?_) fun y a b => ?_
  · rw [LinearMap.neg_apply]
    linarith [gU y (Finset.mem_of_mem_erase hy)]
  · by_contra y0
    have hy : 0 < h y := by
      by_contra z
      exact y0 (kz h hB a (not_lt.1 z))
    obtain ⟨b1, b2⟩ := nr hy b
    obtain ⟨z, hz, s, s0, e⟩ := kn a
    have t : (h y)⁻¹ • y ∈ T v A (Nm v h x) := by
      refine ⟨(h y)⁻¹ • z, ks (inv_nonneg.2 hy.le) hz, (h y)⁻¹ * (s * h (v x)),
        mul_nonneg (inv_nonneg.2 hy.le) (mul_nonneg s0 p.le), ?_⟩
      rw [Nm, smul_smul, mul_assoc, mul_assoc, mul_inv_cancel₀ p.ne', mul_one, mul_smul,
        ← smul_add, ← e]
    have r := c U' h1 _ (km (Finset.erase_subset _ _) b1) b2 t
    have k : v x ∈ K v (U'.erase x) := by
      rw [r] at b1
      have := ks p.le b1
      rw [Nm, smul_smul, mul_inv_cancel₀ p.ne', one_smul] at this
      exact this
    by_cases w : U' = U
    · rw [w] at k
      exact n k
    · have := sk (hD U' h1 U UD w) (km (Finset.erase_subset _ _) k) (ki hx)
      rw [this, map_zero] at p
      exact lt_irrefl _ p

theorem key {A : Finset I} {D : Finset (Finset I)} {h : E 3 →ₗ[ℝ] ℝ} (nA : A.Nonempty)
    (hA : ∀ x ∈ A, 0 < h (v x)) (hU : ∀ U ∈ D, Sc v A U)
    (hD : ∀ U ∈ D, ∀ U' ∈ D, U ≠ U' → Sc v U U')
    (np : ∀ U ∈ D, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ c : ℝ, v x ≠ c • v y)
    (h0 : ∀ U ∈ D, ∀ x ∈ U, h (v x) ≠ 0) (e : ∃ U ∈ D, ∃ x ∈ U, 0 < h (v x)) :
    ∃ U ∈ D, ∃ x ∈ U, 0 < h (v x) ∧ ∀ U' ∈ D, Sc v (insert x A) (U'.erase x) := by
  classical
  obtain ⟨U, UD, u, f, uU, u1, fu, fA, fU, cl⟩ := st nA hA hU hD e
  obtain ⟨x, hx, hp, xf, xn⟩ : ∃ x ∈ U, 0 < h (v x) ∧ f (v x) = 0 ∧ v x ∉ K v (U.erase x) := by
    obtain ⟨g, _, gU⟩ := hU U UD
    refine vx (g := -g) (fun x hx => ?_) fU (np U UD) (h0 U UD) ?_
    · rw [LinearMap.neg_apply]
      linarith [gU x hx]
    · obtain ⟨x, hx, p, e, e0, k⟩ := kb h uU (by rw [u1]; exact one_pos)
      refine ⟨x, hx, p, le_antisymm ?_ (fU x hx)⟩
      have := kg f fU k
      rw [map_sub, map_smul, fu, smul_eq_mul] at this
      by_contra n
      have := mul_pos e0 (not_le.1 n)
      linarith
  obtain ⟨xU, x1⟩ := nr hp (ki hx)
  have xf' : f (Nm v h x) = 0 := by rw [Nm, map_smul, xf, smul_zero]
  have fw : ∀ t, f (L u (Nm v h x) t) = 0 := hl fu xf'
  have hw : ∀ t, h (L u (Nm v h x) t) = 1 := hl u1 x1
  have fa : ∀ w q, f w = 0 → h w = 1 → q ∈ K v U → h q = 1 → q ∈ T v A w → q = w := by
    rintro w q w0 w1 q0 q1 ⟨a, ha, s, s0, e⟩
    have k := kg f fU q0
    rw [e, map_add, map_smul, w0, smul_zero, add_zero] at k
    have a0 : a = 0 := kz (-f) (fun x hx => by
      rw [LinearMap.neg_apply]
      linarith [fA x hx]) ha (by rw [LinearMap.neg_apply]; linarith)
    rw [a0, zero_add] at e
    have : s = 1 := by
      rw [e, map_smul, w1, smul_eq_mul, mul_one] at q1
      exact q1
    rw [e, this, one_smul]
  have L1 : L u (Nm v h x) 1 = Nm v h x := by simp [L]
  have L0 : L u (Nm v h x) 0 = u := by simp [L]
  let N : Set (E 3) := ⋃ U' ∈ D.erase U, K v U' ∩ {y | h y = 1}
  have cN : IsClosed N := by
    refine isClosed_biUnion_finset fun U' h1 => ?_
    obtain ⟨g, _, b⟩ := hU U' (Finset.mem_of_mem_erase h1)
    exact (kl (-g) fun x hx => by
      rw [LinearMap.neg_apply]
      linarith [b x hx]).inter (isClosed_eq (lc h) continuous_const)
  let R : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q ∈ N, q ∈ T v A (L u (Nm v h x) t)}
  by_cases o : (1 : ℝ) ∈ R
  swap
  · refine ⟨U, UD, x, hx, hp, fi' hA hU hD UD hx hp xn fun U' h1 q q0 q1 qT => ?_⟩
    by_cases w : U' = U
    · rw [w] at q0
      exact fa _ q xf' x1 q0 q1 qT
    · exfalso
      refine o ⟨⟨zero_le_one, le_rfl⟩, q,
        Set.mem_biUnion (Finset.mem_erase.2 ⟨w, h1⟩) ⟨q0, q1⟩, ?_⟩
      rw [L1]
      exact qT
  have cR : IsCompact R := by
    let F : ℝ × ℝ × E 3 → E 3 := fun p => p.2.2 + p.2.1 • L u (Nm v h x) p.1
    have cF : Continuous F := by
      unfold F L
      fun_prop
    have k : R = Prod.fst '' ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ
        (K v A ∩ {y | h y ≤ 1})) ∩ F ⁻¹' N) := by
      ext t
      constructor
      · rintro ⟨t0, q, qN, a, ha, s, s0, e⟩
        obtain ⟨U', _, _, q1⟩ := Set.mem_iUnion₂.1 qN
        have q1 : h q = 1 := q1
        rw [e, map_add, map_smul, hw, smul_eq_mul, mul_one] at q1
        have a0 := kg h (fun x hx => (hA x hx).le) ha
        refine ⟨(t, s, a), ⟨⟨t0, ⟨s0, by linarith⟩, ha, ?_⟩, ?_⟩, rfl⟩
        · show h a ≤ 1
          linarith
        · show a + s • L u (Nm v h x) t ∈ N
          rw [← e]
          exact qN
      · rintro ⟨⟨t, s, a⟩, ⟨⟨t0, s0, ha, _⟩, qN⟩, rfl⟩
        exact ⟨t0, _, qN, a, ha, s, s0.1, rfl⟩
    rw [k]
    exact ((isCompact_Icc.prod (isCompact_Icc.prod (cp h hA 1))).inter_right
      (cN.preimage cF)).image continuous_fst
  have cl' : ∀ q ∈ N, q ∉ T v A u := by
    intro q qN
    obtain ⟨U', h1, q0, q1⟩ := Set.mem_iUnion₂.1 qN
    obtain ⟨n, h1⟩ := Finset.mem_erase.1 h1
    exact cl U' h1 n q q0 q1
  have ue : u ≠ Nm v h x := by
    intro z
    obtain ⟨_, q, qN, qT⟩ := o
    rw [L1, ← z] at qT
    exact cl' q qN qT
  obtain ⟨τ, ⟨⟨t0, t1⟩, q, qN, qT⟩, tm⟩ := cR.exists_isLeast ⟨1, o⟩
  have tp : 0 < τ := lt_of_le_of_ne t0 fun z => by
    rw [← z, L0] at qT
    exact cl' q qN qT
  obtain ⟨w, ew⟩ : ∃ w, w = L u (Nm v h x) τ := ⟨_, rfl⟩
  have wU : w ∈ K v U := by
    rw [ew]
    exact ka (ks (by linarith) uU) (ks t0 xU)
  have f0 : f w = 0 := by rw [ew]; exact fw τ
  have w1 : h w = 1 := by rw [ew]; exact hw τ
  have dw : ∀ U' ∈ D, U' ≠ U → w ∉ K v U' := fun U' h1 n z =>
    nz w1 (sk (hD U' h1 U UD n) z wU)
  have G : ∀ U' ∈ D, U' ≠ U → ∀ q ∈ K v U', h q = 1 → q ∈ T v A w →
      ∃ y ∈ U', 0 < h (v y) ∧ v y ∉ K v (U'.erase y) ∧ Nm v h y ∈ T v A q := by
    intro U' h1 n q q0 q1 qT
    rw [ew] at qT
    refine fc hA (hU U' h1) fA fu xf' u1 x1 ue tp (np U' h1) (fun t a b q q0 q1 qT => ?_)
      (by rw [← ew]; exact dw U' h1 n) q0 q1 qT
    have := tm ⟨⟨a, b.le.trans t1⟩, q, Set.mem_biUnion (Finset.mem_erase.2 ⟨n, h1⟩) ⟨q0, q1⟩, qT⟩
    linarith
  let X : Finset I := (D.biUnion id).filter fun y => 0 < h (v y) ∧ Nm v h y ∈ T v A w ∧
    ∃ U' ∈ D, U' ≠ U ∧ y ∈ U' ∧ v y ∉ K v (U'.erase y)
  have G' : ∀ U' ∈ D, U' ≠ U → ∀ q ∈ K v U', h q = 1 → q ∈ T v A w →
      ∃ y ∈ X, Nm v h y ∈ T v A q := by
    intro U' h1 n q q0 q1 qT
    obtain ⟨y, hy, p, k, yT⟩ := G U' h1 n q q0 q1 qT
    exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨U', h1, hy⟩, p, tt yT qT, U', h1, n, hy, k⟩,
      yT⟩
  have nX : X.Nonempty := by
    obtain ⟨U', h1, q0, q1⟩ := Set.mem_iUnion₂.1 qN
    obtain ⟨n, h1⟩ := Finset.mem_erase.1 h1
    obtain ⟨y, hy, _⟩ := G' U' h1 n q q0 q1 (by rw [ew]; exact qT)
    exact ⟨y, hy⟩
  obtain ⟨y, hy, my⟩ := X.exists_min_image
    (fun y => (X.filter fun z => Nm v h z ∈ T v A (Nm v h y)).card) nX
  have hy' := hy
  obtain ⟨_, yp, yT, U', h1, n, yU, yn⟩ := Finset.mem_filter.1 hy'
  obtain ⟨y0, y1⟩ := nr yp (ki yU)
  have y0 : Nm v h y ∈ K v U' := y0
  have y1 : h (Nm v h y) = 1 := y1
  have dA : ∀ U'' ∈ D, ∀ q ∈ K v U'', h q = 1 → q ∉ K v A := fun U'' h2 q q0 q1 z =>
    nz q1 (sk (hU U'' h2) z q0)
  refine ⟨U', h1, y, yU, yp, fi' hA hU hD h1 yU yp yn fun U'' h2 q q0 q1 qT => ?_⟩
  by_cases k : U'' = U
  · exfalso
    rw [k] at q0
    have qw := fa w q f0 w1 q0 q1 (tt qT yT)
    rw [qw] at qT
    have r := ta hA y1 w1 yT qT (dA U' h1 _ y0 y1)
    rw [r] at y0
    exact dw U' h1 n y0
  · obtain ⟨z, hz, zT⟩ := G' U'' h2 k q q0 q1 (tt qT yT)
    have zy := tt zT qT
    by_cases r : Nm v h y ∈ T v A (Nm v h z)
    · exact ta hA q1 y1 qT (tt r zT) (dA U'' h2 q q0 q1)
    · exfalso
      refine absurd (my z hz) (not_le.2 (Finset.card_lt_card ?_))
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun c => ?_⟩
      · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
        exact Finset.mem_filter.2 ⟨a1, tt a2 zy⟩
      · have : y ∈ X.filter fun a => Nm v h a ∈ T v A (Nm v h y) :=
          Finset.mem_filter.2 ⟨hy, tr A _⟩
        rw [← c] at this
        exact r (Finset.mem_filter.1 this).2

end

end PG.Vi
