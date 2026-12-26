import PartitionGraphs.Central
namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

theorem smε (ε : ℝ) (hε : 0 < ε) {I : Type*} (s : Finset I) (a b : I → ℝ) (h : ∀ i ∈ s, 0 < a i) (z : Finset ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ t ∉ z ∧ ∀ i ∈ s, 0 < a i + t * b i := by
  classical
  have q : ∃ u : ℝ, 0 < u ∧ ∀ t, 0 < t → t < u → ∀ i ∈ s, 0 < a i + t * b i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun t _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert j s _ ih =>
      obtain ⟨u, u0, k⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      have aj := h j (Finset.mem_insert_self j s)
      have p : 0 < 1 + |b j| := by
        have := abs_nonneg (b j)
        linarith
      refine ⟨min u (a j / (1 + |b j|)), lt_min u0 (div_pos aj p), fun t t0 t1 i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with g | g
      · rw [g]
        have v : t * (1 + |b j|) < a j := (lt_div_iff₀ p).1 (t1.trans_le (min_le_right _ _))
        have w : -(t * |b j|) ≤ t * b j := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le (b j)) t0.le
          linarith
        have r : t * (1 + |b j|) = t + t * |b j| := by ring
        linarith
      · exact k t t0 (t1.trans_le (min_le_left _ _)) i g
  obtain ⟨u, u0, k⟩ := q
  obtain ⟨t, ht, tz⟩ := ((Set.Ioo_infinite (lt_min u0 hε)).sdiff z.finite_toSet).nonempty
  exact ⟨t, ht.1, ht.2.trans_le (min_le_right _ _), fun g => tz (Finset.mem_coe.2 g), k t ht.1 (ht.2.trans_le (min_le_left _ _))⟩

theorem replace86 {S : Finset (E 4)} {p : E 4} {c : E 4 → Fin 4}
    {L : Fin 4 → Fin 4 → Module.Dual ℝ (E 4)} {i j k l : Fin 4}
    (g : Gn S p) (a : An L) (s : Sj S c) (r : Re (eb p) S L c) (d : Dq i j k l)
    {f p0 p1 p2 p3 q0 q1 q2 q3 : ℝ} {U : Module.Dual ℝ (E 4)} (hf : 0 ≤ f) (hp : 0 ≤ p0 ∧ 0 ≤ p1 ∧ 0 ≤ p2 ∧ 0 ≤ p3)
    (hq : 0 ≤ q0 ∧ 0 ≤ q1 ∧ 0 ≤ q2 ∧ 0 ≤ q3)
    (z : p0 * q0 = 0 ∧ p1 * q1 = 0 ∧ p2 * q2 = 0 ∧ p3 * q3 = 0)
    (hu : U = p0 • L i k + p1 • L i l + p2 • L k j + p3 • L l j)
    (hv : f • L i j + (q0 • L i k + q1 • L i l + q2 • L k j + q3 • L l j) = U) (u : U ≠ 0) :
    ∃ D : Module.End ℝ (Module.Dual ℝ (E 4)), ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
    ∃ T : Module.End ℝ (Module.Dual ℝ (E 4)), T = LinearMap.id + t • D ∧
      Function.Bijective T ∧ Re (eb p) S (fun a b => T (L a b)) c ∧ ∃ m ≤ (mm (eb p) S (T U) i j c).card,
      (∃ c', Once (eb p) S (mm (eb p) S (T U) i j c) m c c' ∧ F1 S c') ∨ ∃ c', Once (eb p) S (mm (eb p) S (T U) i j c) m c c' ∧
        Re (eb p) S (fun a b => T (up L i j U a b)) c' ∧
          ∀ x, c' x ≠ c x → (c x = i ∨ c x = j) ∧ (c' x = i ∨ c' x = j) := by
  classical
  let W := Module.Dual ℝ (E 4)
  let e := eb p
  have h1 : H1 e S := eb2 g

  obtain ⟨w, hw⟩ := wn h1 s
  let T : W →ₗ[ℝ] W := LinearMap.id
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ W, φ U ≠ 0 := by
    by_contra q
    push Not at q
    exact u ((Module.forall_dual_apply_eq_zero_iff ℝ U).1 q)
  refine ⟨φ.smulRight w, fun ε hε => ?_⟩
  obtain ⟨t, ht, te, tz0, tp⟩ := smε ε hε ((S ×ˢ (Finset.univ : Finset (Fin 4))).filter fun a => a.2 ≠ c a.1)
    (fun a => e (T (L (c a.1) a.2)) a.1) (fun a => φ (L (c a.1) a.2) * e w a.1)
    (fun a ha => by
      obtain ⟨g, g'⟩ := Finset.mem_filter.1 ha
      exact r a.1 (Finset.mem_product.1 g).1 a.2 g')
    (insert (-(1 : ℝ) / φ w) (S.image fun x => -(e (T U) x) / (φ U * e w x)))
  have tz : t ∉ S.image (fun x => -(e (T U) x) / (φ U * e w x)) := fun b => tz0 (Finset.mem_insert_of_mem b)
  obtain ⟨T', hT⟩ : ∃ T' : W →ₗ[ℝ] W, T' = T + t • φ.smulRight w := ⟨_, rfl⟩
  have tx : ∀ H x, e (T' H) x = e (T H) x + t * (φ H * e w x) := fun H x => by
    rw [hT, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, adx, smx, smx]
  have r' : Re e S (fun a b => T' (L a b)) c := by
    intro x hx b hb
    show 0 < e (T' (L (c x) b)) x
    rw [tx]
    exact tp (x, b) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩, hb⟩)
  have a' := ant a T'
  have ex : ∀ x, e (T' U) x = p0 * e (T' (L i k)) x + p1 * e (T' (L i l)) x +
      p2 * e (T' (L k j)) x + p3 * e (T' (L l j)) x := fun x => by
    rw [hu]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ey : ∀ x, f * e (T' (L i j)) x + (q0 * e (T' (L i k)) x + q1 * e (T' (L i l)) x +
      q2 * e (T' (L k j)) x + q3 * e (T' (L l j)) x) = e (T' U) x := fun x => by
    rw [← hv]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := d
  have H : Hp e S (fun a b => T' (L a b)) c i j (T' U) := by
    refine ⟨n1, a', s, r', fun x hx _ g => ?_, fun x hx g gl m u v => ?_,
      fun x hx g gl m u v => ?_⟩
    · apply tz
      refine Finset.mem_image.2 ⟨x, hx, ?_⟩
      show -(e (T U) x) / (φ U * e w x) = t
      rw [div_eq_iff (mul_ne_zero hφ (hw x hx))]
      rw [tx] at g
      linarith
    · have b1 : 0 < e (T' (L i j)) x := by
        have := r' x hx j (by rw [g]; exact n1.symm)
        rwa [g] at this
      have b2 : 0 < e (T' (L i k)) x := by
        have := r' x hx k (by rw [g]; exact n2.symm)
        rwa [g] at this
      have b3 : 0 < e (T' (L i l)) x := by
        have := r' x hx l (by rw [g]; exact n3.symm)
        rwa [g] at this
      obtain ⟨g1, g2⟩ := nn hf hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
        z.2.2.1 z.2.2.2 b1 b2 b3 gl (ex x) (ey x)
      show 0 < e (T' (L j m)) x
      rcases dq4 i j k l ⟨n1, n2, n3, n4, n5, n6⟩ m u v with q | q
      · rw [q, a k j n4.symm, map_neg, ngx]
        linarith
      · rw [q, a l j n5.symm, map_neg, ngx]
        linarith
    · have b1 : e (T' (L i j)) x < 0 := by
        have := r'.n a' hx (j := i) (by rw [g]; exact n1)
        rwa [g] at this
      have b2 : e (T' (L k j)) x < 0 := by
        have := r'.n a' hx (j := k) (by rw [g]; exact n4.symm)
        rwa [g] at this
      have b3 : e (T' (L l j)) x < 0 := by
        have := r'.n a' hx (j := l) (by rw [g]; exact n5.symm)
        rwa [g] at this
      obtain ⟨g1, g2⟩ := nn (F := -e (T' (L i j)) x) (g0 := -e (T' (L k j)) x)
        (g1 := -e (T' (L l j)) x) (g2 := -e (T' (L i k)) x) (g3 := -e (T' (L i l)) x)
        (G := -e (T' U) x) hf hp.2.2.1 hp.2.2.2 hp.1 hp.2.1 hq.2.2.1 hq.2.2.2 hq.1 hq.2.1
        z.1 z.2.1 (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [ex]; ring) (by rw [← ey]; ring)
      show 0 < e (T' (L i m)) x
      rcases dq4 i j k l ⟨n1, n2, n3, n4, n5, n6⟩ m u v with q | q
      · rw [q]
        linarith
      · rw [q]
        linarith
  have bij : Function.Bijective T' := by
    suffices inj : Function.Injective T' from ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x ex0
    rw [hT,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply] at ex0
    change x + t • (φ x • w) = 0 at ex0
    have b := congrArg φ ex0
    simp only [map_add,map_smul,smul_eq_mul,map_zero] at b
    have z : φ x = 0 := by
      by_contra n
      have m : φ w ≠ 0 := fun o => n (by rw [o] at b; linarith)
      apply tz0
      apply Finset.mem_insert.mpr
      left
      rw [eq_div_iff m]
      apply mul_left_cancel₀ n
      nlinarith
    simpa [z] using ex0
  refine ⟨t,ht,te,T',hT,bij,r',?_⟩
  rcases sweepOnce h1 _ _ _ _ _ _ H rfl with ⟨m, l, c', p, q⟩ | ⟨c', p, q, o⟩
  · exact ⟨m, l, Or.inl ⟨c', p, q⟩⟩
  · refine ⟨_, le_rfl, Or.inr ⟨c', p, ?_, o⟩⟩
    rw [upm]
    exact q

end
end PG.Fa
