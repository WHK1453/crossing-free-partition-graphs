import PartitionGraphs.Ra1

namespace PG.Ra

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

theorem gi {S : Finset V} {p x y : V} (g : Gn S p) (hx : x ∈ S) (hy : y ∈ S) (n : x ≠ y)
    {a b : ℝ} (e : a • (x - p) + b • (y - p) = 0) : a = 0 ∧ b = 0 := by
  by_cases z : a + b = 0
  · have t : b = -a := by linarith
    have u : a • (x - y) = 0 := by
      rw [← e, t]
      module
    rcases smul_eq_zero.1 u with h | h
    · exact ⟨h, by rw [t, h, neg_zero]⟩
    · exact absurd (sub_eq_zero.1 h) n
  · exfalso
    apply g x hx y hy n
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨b / (a + b), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    apply smul_right_injective V z
    show (a + b) • ((1 - b / (a + b)) • x + (b / (a + b)) • y) = (a + b) • p
    have u : (a + b) * (1 - b / (a + b)) = a := by
      field_simp
      ring
    have v : (a + b) * (b / (a + b)) = b := by field_simp
    rw [smul_add, smul_smul, smul_smul, u, v]
    have w : a • x + b • y - (a + b) • p = 0 := by
      rw [← e]
      module
    exact sub_eq_zero.1 w

theorem gm {S T : Finset V} {p : V} (g : Gn S p) (h : T ⊆ S) : Gn T p :=
  fun x hx y hy => g x (h hx) y (h hy)

theorem pt (M : Finset (V × ℝ)) (N : Finset V) (n : ∀ x ∈ N, x ≠ 0) (f : V →ₗ[ℝ] ℝ) :
    ∃ h : V →ₗ[ℝ] ℝ, (∀ m ∈ M, (m.2 < f m.1 → m.2 < h m.1) ∧ (f m.1 < m.2 → h m.1 < m.2)) ∧
      ∀ x ∈ N, h x ≠ 0 := by
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : {x : V // x ∈ N} => (i : V)) (fun i => n i i.2)
  obtain ⟨e, e0, k⟩ := pr M (fun m => f m.1 - m.2) fun m => g m.1
  let B : Finset ℝ := N.image fun x => -f x / g x
  obtain ⟨t, ht, tB'⟩ := ((Set.Ioo_infinite e0).sdiff B.finite_toSet).nonempty
  have tB : t ∉ B := fun h => tB' (Finset.mem_coe.2 h)
  have a : ∀ x, (f + t • g) x = f x + t * g x := fun x => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨f + t • g, fun m hm => ⟨fun l => ?_, fun l => ?_⟩, fun x hx l => ?_⟩
  · have u := (k t ht.1 ht.2.le m hm).1 (by linarith)
    rw [a]
    linarith
  · have u := (k t ht.1 ht.2.le m hm).2 (by linarith)
    rw [a]
    linarith
  · apply tB
    refine Finset.mem_image.2 ⟨x, hx, ?_⟩
    have u : g x ≠ 0 := hg ⟨x, hx⟩
    rw [a] at l
    show -f x / g x = t
    rw [div_eq_iff u]
    linarith

theorem pz (S : Finset V) (p : V) (o : ∀ x ∈ S, x ≠ p) (f : V →ₗ[ℝ] ℝ) :
    ∃ h : V →ₗ[ℝ] ℝ, (∀ x ∈ S, (0 < f (x - p) → 0 < h (x - p)) ∧
      (f (x - p) < 0 → h (x - p) < 0)) ∧ ∀ x ∈ S, h (x - p) ≠ 0 := by
  obtain ⟨h, a, b⟩ := pt (S.image fun x => ((x - p, 0) : V × ℝ)) (S.image fun x => x - p)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact sub_ne_zero.2 (o y hy)) f
  exact ⟨h, fun x hx => a _ (Finset.mem_image_of_mem (fun x => ((x - p, 0) : V × ℝ)) hx),
    fun x hx => b _ (Finset.mem_image_of_mem (fun x => x - p) hx)⟩

theorem pq (S : Finset V) (p : V) (M : Finset (V × ℝ)) (g : Gn S p) (h f : V →ₗ[ℝ] ℝ)
    (hn : ∀ x ∈ S, h (x - p) ≠ 0) :
    ∃ f' : V →ₗ[ℝ] ℝ, (∀ m ∈ M, (m.2 < f m.1 → m.2 < f' m.1) ∧ (f m.1 < m.2 → f' m.1 < m.2)) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → h (x - p) * f' (y - p) ≠ h (y - p) * f' (x - p) := by
  obtain ⟨f', a, b⟩ := pt M (((S ×ˢ S).filter fun i => i.1 ≠ i.2).image fun i =>
      h (i.1 - p) • (i.2 - p) - h (i.2 - p) • (i.1 - p))
    (fun x hx => by
      obtain ⟨⟨u, v⟩, hy, rfl⟩ := Finset.mem_image.1 hx
      have t := Finset.mem_filter.1 hy
      have t1 := Finset.mem_product.1 t.1
      intro z
      have z' : (-h (v - p)) • (u - p) + h (u - p) • (v - p) = 0 := by
        rw [← z]
        module
      exact hn u t1.1 (gi g t1.1 t1.2 t.2 z').2) f
  refine ⟨f', a, fun x hx y hy n e => ?_⟩
  refine b _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2
    ⟨(Finset.mem_product.2 ⟨hx, hy⟩ : (x, y) ∈ S ×ˢ S), n⟩)) ?_
  show f' (h (x - p) • (y - p) - h (y - p) • (x - p)) = 0
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, e, sub_self]

end A

section B

variable {d : ℕ}

theorem se (p : E (d + 1)) (h : E (d + 1) →ₗ[ℝ] ℝ) (n : h ≠ 0) : ∃ φ : E (d + 1) → E d,
    (∀ x y, 0 < h (x - p) → 0 < h (y - p) → φ x = φ y →
      h (y - p) • (x - p) + (-h (x - p)) • (y - p) = 0) ∧
    (∀ f : E (d + 1) →ₗ[ℝ] ℝ, ∃ (g : E d →ₗ[ℝ] ℝ) (r : ℝ), ∀ x, 0 < h (x - p) →
      f (x - p) = h (x - p) * (g (φ x) - r)) ∧
    ∀ (g : E d →ₗ[ℝ] ℝ) (r : ℝ), ∃ f : E (d + 1) →ₗ[ℝ] ℝ, ∀ x, 0 < h (x - p) →
      f (x - p) = h (x - p) * (g (φ x) - r) := by
  obtain ⟨z, hz⟩ : ∃ z, h z = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, h w ≠ 0 := by
      by_contra q
      push Not at q
      exact n (LinearMap.ext q)
    exact ⟨(h w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  have fr : Module.finrank ℝ (LinearMap.ker h) = d := by
    have a := LinearMap.finrank_range_add_finrank_ker h
    have b : LinearMap.range h = ⊤ := LinearMap.range_eq_top.2 fun c =>
      ⟨c • z, by rw [map_smul, hz, smul_eq_mul, mul_one]⟩
    rw [b, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at a
    omega
  let e : LinearMap.ker h ≃ₗ[ℝ] E d := LinearEquiv.ofFinrankEq _ _ (by
    rw [fr, Module.finrank_fin_fun])
  let j : E (d + 1) →ₗ[ℝ] LinearMap.ker h :=
    LinearMap.codRestrict (LinearMap.ker h) (LinearMap.id - h.smulRight z) fun v => by
      rw [LinearMap.mem_ker]
      show h (v - h v • z) = 0
      rw [map_sub, map_smul, hz, smul_eq_mul, mul_one, sub_self]
  have jv : ∀ v, ((j v : LinearMap.ker h) : E (d + 1)) = v - h v • z := fun v => rfl
  refine ⟨fun x => e (j ((h (x - p))⁻¹ • (x - p))), fun x y hx hy q => ?_, fun f => ?_,
    fun g r => ?_⟩
  · have q1 := congrArg Subtype.val (e.injective q)
    rw [jv, jv, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hx.ne',
      inv_mul_cancel₀ hy.ne'] at q1
    have q2 := sub_left_injective q1
    have q3 : (h (y - p) * h (x - p)) • ((h (x - p))⁻¹ • (x - p)) =
      (h (y - p) * h (x - p)) • ((h (y - p))⁻¹ • (y - p)) := congrArg _ q2
    rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one,
      mul_comm (h (y - p)), mul_assoc, mul_inv_cancel₀ hy.ne', mul_one] at q3
    rw [q3]
    module
  · refine ⟨(f.comp (LinearMap.ker h).subtype).comp e.symm.toLinearMap, -f z, fun x hx => ?_⟩
    show f (x - p) = h (x - p) * (f ((e.symm (e (j ((h (x - p))⁻¹ • (x - p)))) :
      LinearMap.ker h) : E (d + 1)) - -f z)
    rw [LinearEquiv.symm_apply_apply, jv, map_smul h, smul_eq_mul, inv_mul_cancel₀ hx.ne',
      one_smul, map_sub f (_ • _) z, map_smul, smul_eq_mul]
    field_simp
    ring
  · refine ⟨(g.comp e.toLinearMap).comp j - r • h, fun x hx => ?_⟩
    show g (e (j (x - p))) - r * h (x - p) =
      h (x - p) * (g (e (j ((h (x - p))⁻¹ • (x - p)))) - r)
    rw [map_smul, map_smul, map_smul, smul_eq_mul]
    field_simp

theorem sd {T : Finset (E (d + 1))} {p : E (d + 1)} {h : E (d + 1) →ₗ[ℝ] ℝ}
    (g : Gn T p) (hT : ∀ x ∈ T, 0 < h (x - p)) (n : T.Nonempty) :
    ∃ (φ : E (d + 1) → E d) (σ : E d → E (d + 1)), (∀ x ∈ T, σ (φ x) = x) ∧
      (∀ A B, A ⊆ T → B ⊆ T → Sc p A B → Disjoint (hu (A.image φ)) (hu (B.image φ))) ∧
      ∀ A B, A ⊆ T.image φ → B ⊆ T.image φ → Disjoint (hu A) (hu B) →
        Sc p (A.image σ) (B.image σ) := by
  have h0 : h ≠ 0 := by
    intro e
    obtain ⟨x, hx⟩ := n
    have := hT x hx
    rw [e] at this
    exact lt_irrefl _ this
  obtain ⟨φ, a, b, c⟩ := se p h h0
  have i : ∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y := by
    intro x hx y hy e
    by_contra m
    exact (hT y hy).ne' (gi g hx hy m (a x y (hT x hx) (hT y hy) e)).1
  obtain ⟨σ, l⟩ := iv i
  refine ⟨φ, σ, l, ?_, ?_⟩
  · rintro A B hA hB ⟨f, u, v⟩
    obtain ⟨g, r, q⟩ := b f
    have t : Sp (B.image φ) (A.image φ) := by
      refine ⟨g, r, fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        have z := v x hx
        rw [q x (hT x (hB hx))] at z
        have := neg_of_mul_neg_right z (hT x (hB hx)).le
        linarith
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        have z := u x hx
        rw [q x (hT x (hA hx))] at z
        have := pos_of_mul_pos_right z (hT x (hA hx)).le
        linarith
    exact t.dj.symm
  · intro A B hA hB s
    obtain ⟨g, r, u, v⟩ := hb s.symm
    obtain ⟨f, q⟩ := c g r
    refine ⟨f, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hA hw)
      rw [l x hx, q x (hT x hx)]
      exact mul_pos (hT x hx) (by linarith [v _ hw])
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hB hw)
      rw [l x hx, q x (hT x hx)]
      exact mul_neg_of_pos_of_neg (hT x hx) (by linarith [u _ hw])

theorem cn {T : Finset (E (d + 1))} {k : ℕ} {p : E (d + 1)} {h : E (d + 1) →ₗ[ℝ] ℝ}
    {P Q : Finset (Finset (E (d + 1)))} (k1 : 1 ≤ k) (c : Cn d k)
    (g : Gn T p) (hT : ∀ x ∈ T, 0 < h (x - p)) (a : Cf T k P) (b : Cf T k Q) (a' : Rd p P)
    (b' : Rd p Q) : Rp T k p P Q := by
  have n : T.Nonempty := Finset.card_pos.1 (k1.trans (cf_c a))
  obtain ⟨φ, σ, l, u, v⟩ := sd g hT n
  have i : ∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y := fun x hx y hy e => by
    rw [← l x hx, ← l y hy, e]
  have t : ∀ R, Cf T k R → Rd p R → Cf (T.image φ) k (im φ R) := fun R r s =>
    vt i r fun A a B b n => u A B (cf_s r a) (cf_s r b) (s A a B b n)
  have w := lb (p := p) (iv_j l) v (c _ _ _ (t P a a') (t Q b b'))
  rw [iv_i l, im_c l fun A => cf_s a, im_c l fun A => cf_s b] at w
  exact w

theorem en {T : Finset (E (d + 1))} {k : ℕ} {p : E (d + 1)} {h : E (d + 1) →ₗ[ℝ] ℝ}
    (k1 : 1 ≤ k) (k2 : k ≤ T.card) (g : Gn T p) (hT : ∀ x ∈ T, 0 < h (x - p)) :
    ∃ P, Cf T k P ∧ Rd p P := by
  have n : T.Nonempty := Finset.card_pos.1 (k1.trans k2)
  obtain ⟨φ, σ, l, u, v⟩ := sd g hT n
  have i : ∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y := fun x hx y hy e => by
    rw [← l x hx, ← l y hy, e]
  obtain ⟨⟨P, c⟩⟩ := ex (T.image φ) k k1 (by
    rw [Finset.card_image_of_injOn fun x hx y hy e => i x hx y hy e]
    exact k2)
  have w := vr (p := p) (iv_j l) c fun A a B b n => v A B (cf_s c a) (cf_s c b) (c.b A a B b n)
  rw [iv_i l] at w
  exact ⟨_, w⟩

end B

end

end PG.Ra
