import PartitionGraphs.Ga4

namespace PG.Ga

open scoped Topology

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

def Tv (T : Finset V) (P : Finset (Finset V)) : Prop :=
  ∀ A ∈ P, ∀ x ∈ T, ∀ y ∈ T, x ∈ A → y ∈ A → x = y

theorem tv (f : V →ₗ[ℝ] ℝ) : ∀ (n : ℕ) (S T : Finset V), (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) →
    T ⊆ S → T.card = n + 1 → ∃ P, Cf S (n + 1) P ∧ Tv T P := by
  intro n
  induction n with
  | zero =>
    intro S T _ h c
    have ne : T.Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨{S}, one S (ne.mono h), fun A _ x hx y hy _ _ =>
      Finset.card_le_one.1 (by omega) x hx y hy⟩
  | succ n ih =>
    intro S T fj h c
    have ne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm, mx⟩ := Finset.exists_max_image T f ne
    have lt : ∀ x ∈ T, x ≠ m → f x < f m := fun x hx n =>
      lt_of_le_of_ne (mx x hx) fun q => n (fj x (h hx) m (h hm) q)
    have c' : (T.erase m).card = n + 1 := by
      rw [Finset.card_erase_of_mem hm]
      omega
    have s1 : T.erase m ⊆ S.filter fun x => f x < f m := by
      intro x hx
      obtain ⟨a, b⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_filter.2 ⟨h b, lt x b a⟩
    obtain ⟨P, p, t⟩ := ih (S.filter fun x => f x < f m) (T.erase m)
      (fun x hx y hy => fj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1) s1 c'
    have ne' : (T.erase m).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨z, hz, zx⟩ := Finset.exists_max_image _ f (ne'.mono s1)
    have z1 := (Finset.mem_filter.1 hz).2
    have o := one (S.filter fun x => ¬f x < f m)
      ⟨m, Finset.mem_filter.2 ⟨h hm, lt_irrefl _⟩⟩
    have j := cf_j (H := fun x => f x - (f z + f m) / 2) ⟨f, _, fun _ => rfl⟩
      (fun x hx => by
        have := zx x hx
        linarith)
      (fun x hx => by
        have := (Finset.mem_filter.1 hx).2
        linarith) p o
    rw [Finset.filter_union_filter_not_eq] at j
    refine ⟨_, j, ?_⟩
    intro A a x hx y hy xA yA
    rcases Finset.mem_union.1 a with a | a
    · have g : ∀ x ∈ T, x ∈ A → x ∈ T.erase m := by
        intro x hx xA
        refine Finset.mem_erase.2 ⟨fun q => ?_, hx⟩
        have r := (Finset.mem_filter.1 (cf_s p a xA)).2
        rw [q] at r
        exact lt_irrefl _ r
      exact t A a x (g x hx xA) y (g y hy yA) xA yA
    · have g : ∀ x ∈ T, x ∈ A → x = m := by
        intro x hx xA
        rw [Finset.mem_singleton.1 a] at xA
        by_contra q
        exact (Finset.mem_filter.1 xA).2 (lt x hx q)
      exact (g x hx xA).trans (g y hy yA).symm

theorem tw (S T : Finset V) (h : T ⊆ S) (n : T.Nonempty) : ∃ P, Cf S T.card P ∧ Tv T P := by
  obtain ⟨f, fj⟩ := fi S
  obtain ⟨m, e⟩ : ∃ m, T.card = m + 1 := ⟨T.card - 1, by
    have := Finset.card_pos.2 n
    omega⟩
  rw [e]
  exact tv f m S T fj h e

end A

theorem cn' {d : ℕ} {M : ℕ} (f : E d →ₗ[ℝ] ℝ) (s : Fin M) :
    Continuous fun Y : Fin M → E d => f (Y s) :=
  f.continuous_of_finiteDimensional.comp (continuous_apply s)

theorem cr {d N M k : ℕ} (d1 : 1 ≤ d) {c : Fin N → Fin k} (e : Fin N → Fin M)
    (ei : Function.Injective e) (X : Fin M → E d) (h : Ws d N k (X ∘ e) c)
    (Z : (Fin M → E d) → Prop) (hZ : ∀ᶠ Y in 𝓝 X, Z Y) :
    ∃ (l : ℝ) (q : Fin M → E d), 0 < l ∧ (∀ s i, ∃ z : ℤ, q s i = (z : ℝ)) ∧ Z (l • q) ∧
      (∀ m ≤ d + 1, ∀ I : Fin m → Fin M, Function.Injective I → AffineIndependent ℝ (q ∘ I)) ∧
      Function.Injective q ∧ Function.Injective (pt (q ∘ e) c) ∧
      ∃ P : Vx (Finset.univ.image (q ∘ e)) k, P.1 = Finset.univ.image (pt (q ∘ e) c) ∧
        (G (Finset.univ.image (q ∘ e)) k).IsIsolated P := by
  have a1 : ∀ᶠ Y in 𝓝 X, ∀ i j, i ≠ j → Sp (pt (Y ∘ e) c i) (pt (Y ∘ e) c j) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases n : i = j
    · exact Filter.Eventually.of_forall fun _ q => absurd n q
    · obtain ⟨f, r, p, q⟩ := h.b i j n
      have a : ∀ᶠ Y in 𝓝 X, ∀ t, (c t = i → f (Y (e t)) < r) ∧ (c t = j → r < f (Y (e t))) := by
        rw [Filter.eventually_all]
        intro t
        refine Filter.Eventually.and ?_ ?_
        · by_cases g : c t = i
          · filter_upwards [(isOpen_lt (cn' f (e t)) continuous_const).mem_nhds (p t g)] with Y b _
            exact b
          · exact Filter.Eventually.of_forall fun _ q => absurd q g
        · by_cases g : c t = j
          · filter_upwards [(isOpen_lt continuous_const (cn' f (e t))).mem_nhds (q t g)] with Y b _
            exact b
          · exact Filter.Eventually.of_forall fun _ q => absurd q g
      filter_upwards [a] with Y b _
      refine ⟨f, r, fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨t, g, rfl⟩ := pt_m.1 hz
        exact (b t).1 g
      · obtain ⟨t, g, rfl⟩ := pt_m.1 hz
        exact (b t).2 g
  have a2 : ∀ᶠ Y in 𝓝 X, ∀ t j, c t ≠ j → (∃ s, s ≠ t ∧ c s = c t) → Wn (Y ∘ e) c t j := by
    rw [Filter.eventually_all]
    intro t
    rw [Filter.eventually_all]
    intro j
    by_cases n : c t ≠ j ∧ ∃ s, s ≠ t ∧ c s = c t
    · have ct : Continuous fun Y : Fin M → E d => Y ∘ e :=
        continuous_pi fun s => continuous_apply (e s)
      exact ((ct.tendsto X).eventually (op h t j n.1 n.2)).mono fun Y b _ _ => b
    · exact Filter.Eventually.of_forall fun Y p q => absurd ⟨p, q⟩ n
  obtain ⟨l, q, l0, qz, ⟨⟨b1, b2⟩, b3⟩, qg⟩ := dn d M X _ ((a1.and a2).and hZ)
  have qi : Function.Injective q := by
    intro s t p
    by_contra n
    have r := (qg 2 (by omega) ![s, t] (by
      intro a b g
      fin_cases a <;> fin_cases b <;> simp_all)).injective
    exact zero_ne_one (r (a₁ := (0 : Fin 2)) (a₂ := 1) (by simpa using p))
  have f1 : ∀ i j, i ≠ j → Sp (pt (q ∘ e) c i) (pt (q ∘ e) c j) := by
    intro i j n
    obtain ⟨f, r, p, g⟩ := b1 i j n
    refine ⟨l • f, r, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨t, a, rfl⟩ := pt_m.1 hz
      have u := p _ (pt_m.2 ⟨t, a, rfl⟩)
      rw [LinearMap.smul_apply, ← map_smul]
      exact u
    · obtain ⟨t, a, rfl⟩ := pt_m.1 hz
      have u := g _ (pt_m.2 ⟨t, a, rfl⟩)
      rw [LinearMap.smul_apply, ← map_smul]
      exact u
  have f2 : ∀ t j, c t ≠ j → (∃ s, s ≠ t ∧ c s = c t) → Wn (q ∘ e) c t j := by
    intro t j n n'
    obtain ⟨b, u, v, r1, r2, r3, r4, r5, r6, r7, r8⟩ := b2 t j n n'
    refine ⟨b, u, v, r1, r2, r3, r4, r5, r6, r7, ?_⟩
    have g : ∀ w : Fin N → ℝ, ∑ s, w s • ((l • q) ∘ e) s = l • ∑ s, w s • (q ∘ e) s := by
      intro w
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ => smul_comm (w s) l (q (e s))
    rw [g, g] at r8
    exact smul_right_injective _ l0.ne' r8
  obtain ⟨g1, g2⟩ := fs (qi.comp ei) h.a f1 f2
  exact ⟨l, q, l0, qz, b3, qg, qi, g1, g2⟩

theorem gg {d N M : ℕ} (e : Fin N → Fin M) (q : Fin M → E d)
    (qg : ∀ m ≤ d + 1, ∀ I : Fin m → Fin M, Function.Injective I →
      AffineIndependent ℝ (q ∘ I)) : Gq (Finset.univ.image (q ∘ e)) := by
  intro T hT cT
  have h : ∀ a : Fin T.card, ∃ s, q (e s) = (T.equivFin.symm a : E d) := by
    intro a
    obtain ⟨s, _, p⟩ := Finset.mem_image.1 (hT (T.equivFin.symm a).2)
    exact ⟨s, p⟩
  choose I hI using h
  have r := qg _ cT (e ∘ I) (by
    intro a b g
    have g' : q (e (I a)) = q (e (I b)) := congrArg q g
    rw [hI, hI] at g'
    exact T.equivFin.symm.injective (Subtype.ext g'))
  have r' := r.comp_embedding T.equivFin.toEmbedding
  have z : (q ∘ e ∘ I) ∘ T.equivFin.toEmbedding = fun x : T => (x : E d) := by
    funext x
    show q (e (I (T.equivFin x))) = x
    rw [hI, Equiv.symm_apply_apply]
  rw [← z]
  exact r'

theorem ts {d N k : ℕ} (k2 : 2 ≤ k) (kN : k < N) {y : Fin N → E d} (yi : Function.Injective y)
    (c : Fin N → Fin k) : ∃ T ⊆ Finset.univ.image y, T.card = k ∧ T.Nonempty ∧
      ¬Tv T (Finset.univ.image (pt y c)) := by
  obtain ⟨a, b, ne, q⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simpa using kN)
  have s : ({y a, y b} : Finset (E d)) ⊆ Finset.univ.image y := by
    intro z hz
    rcases Finset.mem_insert.1 hz with h | h
    · rw [h]
      exact Finset.mem_image_of_mem y (Finset.mem_univ a)
    · rw [Finset.mem_singleton.1 h]
      exact Finset.mem_image_of_mem y (Finset.mem_univ b)
  obtain ⟨T, t1, t2, t3⟩ := Finset.exists_subsuperset_card_eq (n := k) s
    (by rw [Finset.card_pair (yi.ne ne)]; exact k2)
    (by rw [Finset.card_image_of_injective _ yi, Finset.card_univ, Fintype.card_fin]; exact kN.le)
  have ta : y a ∈ T := t1 (by simp)
  have tb : y b ∈ T := t1 (by simp)
  exact ⟨T, t2, t3, ⟨_, ta⟩, fun h => ne (yi (h (pt y c (c a))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ ta _ tb (pt_m.2 ⟨a, rfl, rfl⟩)
    (pt_m.2 ⟨b, q.symm, rfl⟩)))⟩

end

end PG.Ga
