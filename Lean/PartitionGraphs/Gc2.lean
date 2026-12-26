import PartitionGraphs.Gc1

open Filter Topology

namespace PG.Gc

noncomputable section

structure Wg {V I K : Type*} [AddCommGroup V] [Module ℝ V] [Fintype I] (x : I → V) (c : I → K) :
    Prop where
  a : Function.Surjective c
  b : ∀ i j, i ≠ j → ∃ (f : V →ₗ[ℝ] ℝ) (r : ℝ), (∀ t, c t = i → f (x t) < r) ∧
    ∀ t, c t = j → r < f (x t)
  c : ∀ t j, c t ≠ j → (∃ s, s ≠ t ∧ c s = c t) → ∃ (b : K) (u v : I → ℝ), b ≠ j ∧
    (∀ s, 0 ≤ u s) ∧ (∀ s, 0 ≤ v s) ∧ (∀ s, u s ≠ 0 → s = t ∨ c s = j) ∧
    (∀ s, v s ≠ 0 → s ≠ t ∧ c s = b) ∧ ∑ s, u s = 1 ∧ ∑ s, v s = 1 ∧
    ∑ s, u s • x s = ∑ s, v s • x s ∧
    affineSpan ℝ (x '' {s | u s ≠ 0 ∨ v s ≠ 0}) = ⊤

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Type*} [DecidableEq K]
  {Λ : K → Type}

def ex (j : K) (g : Λ j → ℝ) (s : Σ i, Λ i) : ℝ :=
  if h : s.1 = j then g (h ▸ s.2) else 0

theorem ex1 (j : K) (g : Λ j → ℝ) (l : Λ j) : ex j g ⟨j, l⟩ = g l := by simp [ex]

theorem ex0 (j : K) (g : Λ j → ℝ) (s : Σ i, Λ i) (h : ex j g s ≠ 0) : s.1 = j := by
  by_contra n
  exact h (by simp [ex, n])

theorem exp {j : K} {g : Λ j → ℝ} (h : ∀ l, 0 < g l) (s : Σ i, Λ i) : 0 ≤ ex j g s := by
  unfold ex
  split_ifs
  · exact (h _).le
  · exact le_rfl

variable [Fintype K] [∀ i, Fintype (Λ i)]

theorem exs (j : K) (g : Λ j → ℝ) (x : (Σ i, Λ i) → V) :
    ∑ s, ex j g s • x s = ∑ l, g l • x ⟨j, l⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun l _ => by rw [ex1]
  · intro i _ n
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show ex j g ⟨i, l⟩ = 0 from by simp [ex, n], zero_smul]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem exs' (j : K) (g : Λ j → ℝ) : ∑ s, ex j g s = ∑ l, g l := by
  have t := exs j g (fun _ => (1 : ℝ))
  simpa using t

def Sq (a b : ∀ i, Λ i → V) (e : V) (i j : K) : Prop :=
  ∃ (f : V →ₗ[ℝ] ℝ) (r : ℝ), f e = 0 ∧ (∀ l, f (b i l) = 0 ∧ f (a i l) < r) ∧
    ∀ l, f (b j l) = 0 ∧ r < f (a j l)

omit [DecidableEq K] [Fintype K] [∀ i, Fintype (Λ i)] in
theorem Sq.s {a b : ∀ i, Λ i → V} {e : V} {i j : K} (h : Sq a b e i j) : Sq a b e j i := by
  obtain ⟨f, r, h0, h1, h2⟩ := h
  refine ⟨-f, -r, by simp [h0], fun l => ⟨by simp [(h2 l).1], ?_⟩,
    fun l => ⟨by simp [(h1 l).1], ?_⟩⟩
  · simpa using (h2 l).2
  · simpa using (h1 l).2

theorem as [∀ i, DecidableEq (Λ i)] [∀ i, Nonempty (Λ i)] {a b : ∀ i, Λ i → V} {e : V}
    (h : ∀ i j, i ≠ j → Sq a b e i j)
    (o : ∀ i j (l : Λ i), i ≠ j → (∃ l', l' ≠ l) → ∃ c, c ≠ j ∧ c ≠ i ∧ Ob Λ a b i l j c) :
    ∃ x : (Σ i, Λ i) → V, Wg x Sigma.fst ∧ ∀ i j, i ≠ j → ∃ (f : V →ₗ[ℝ] ℝ) (r : ℝ), f e = 0 ∧
      (∀ t : Σ i, Λ i, t.1 = i → f (x t) < r) ∧ ∀ t : Σ i, Λ i, t.1 = j → r < f (x t) := by
  have w : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (s : Σ i, Λ i) (j : K), s.1 ≠ j → (∃ l', l' ≠ s.2) →
      ∃ c, c ≠ j ∧ c ≠ s.1 ∧ Ob Λ a b s.1 s.2 j c ∧ ∃ (r : ℝ) (g : Λ j → ℝ)
      (g' : Λ c → ℝ), 0 < r ∧ (∀ s, 0 < g s) ∧ (∀ s, 0 < g' s) ∧ r + ∑ s, g s = 1 ∧
      ∑ s, g' s = 1 ∧ r • Pe (a s.1) (b s.1) t s.2 + ∑ s, g s • Pe (a j) (b j) t s =
        ∑ s, g' s • Pe (a c) (b c) t s := by
    refine eventually_all.2 fun s => eventually_all.2 fun j => ?_
    by_cases n : s.1 ≠ j
    · by_cases m : ∃ l', l' ≠ s.2
      · obtain ⟨c, c1, c2, c3⟩ := o _ _ _ n m
        filter_upwards [ob_w c3] with t ht _ _
        exact ⟨c, c1, c2, c3, ht⟩
      · exact Eventually.of_forall fun _ _ q => absurd q m
    · exact Eventually.of_forall fun _ q => absurd q n
  obtain ⟨t, W, t0⟩ := (w.and self_mem_nhdsWithin).exists
  replace t0 : 0 < t := t0
  have q : ∀ i j, i ≠ j → ∃ (f : V →ₗ[ℝ] ℝ) (r : ℝ), f e = 0 ∧
      (∀ s : Σ i, Λ i, s.1 = i → f (Pe (a s.1) (b s.1) t s.2) < r) ∧
      ∀ s : Σ i, Λ i, s.1 = j → r < f (Pe (a s.1) (b s.1) t s.2) := by
    intro i j n
    obtain ⟨f, r, h0, h1, h2⟩ := h i j n
    refine ⟨f, r, h0, ?_, ?_⟩
    · rintro ⟨i, l⟩ rfl
      simp only [Pe, map_add, map_smul, (h1 l).1, smul_zero, add_zero]
      exact (h1 l).2
    · rintro ⟨i, l⟩ rfl
      simp only [Pe, map_add, map_smul, (h2 l).1, smul_zero, add_zero]
      exact (h2 l).2
  refine ⟨fun s => Pe (a s.1) (b s.1) t s.2, ⟨?_, ?_, ?_⟩, q⟩
  · intro i
    exact ⟨⟨i, Classical.arbitrary _⟩, rfl⟩
  · intro i j n
    obtain ⟨f, r, _, z⟩ := q i j n
    exact ⟨f, r, z⟩
  · rintro ⟨i, l⟩ j n ⟨⟨i', l'⟩, m1, m2⟩
    replace n : i ≠ j := n
    replace m2 : i' = i := m2
    subst m2
    have m3 : l' ≠ l := fun z => m1 (by rw [z])
    obtain ⟨c, c1, c2, O, r, g, g', r0, g0, g0', S, S', E⟩ := W ⟨i', l⟩ j n ⟨l', m3⟩
    replace c2 : c ≠ i' := c2
    have pg : ∀ s, 0 ≤ (Pi.single (⟨i', l⟩ : Σ i, Λ i) r : (Σ i, Λ i) → ℝ) s := by
      intro s
      by_cases z : s = ⟨i', l⟩
      · rw [z, Pi.single_eq_same]; exact r0.le
      · rw [Pi.single_eq_of_ne z]
    refine ⟨c, Pi.single ⟨i', l⟩ r + ex j g, ex c g', c1, fun s => add_nonneg (pg s) (exp g0 s),
      exp g0', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s z
      by_contra y
      push Not at y
      apply z
      have y2 : ex j g s = 0 := by
        by_contra y3
        exact y.2 (ex0 _ _ _ y3)
      rw [Pi.add_apply, Pi.single_eq_of_ne y.1, y2, add_zero]
    · intro s z
      have y := ex0 _ _ _ z
      refine ⟨?_, y⟩
      rintro rfl
      exact c2 y.symm
    · simp only [Pi.add_apply, Finset.sum_add_distrib, exs', Finset.sum_pi_single',
        Finset.mem_univ, ite_true]
      exact S
    · rw [exs', S']
    · rw [exs c g' (fun s => Pe (a s.1) (b s.1) t s.2)]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [exs j g (fun s => Pe (a s.1) (b s.1) t s.2), Finset.sum_eq_single ⟨i', l⟩,
        Pi.single_eq_same]
      · exact E
      · intro s _ z
        rw [Pi.single_eq_of_ne z, zero_smul]
      · intro z
        exact absurd (Finset.mem_univ _) z
    · refine ob_s O t0 _ (subset_affineSpan ℝ _ ⟨⟨i', l⟩, Or.inl ?_, rfl⟩)
        (fun s => subset_affineSpan ℝ _ ⟨⟨j, s⟩, Or.inl ?_, rfl⟩)
        (fun s => subset_affineSpan ℝ _ ⟨⟨c, s⟩, Or.inr ?_, rfl⟩)
      · rw [Pi.add_apply, Pi.single_eq_same]
        exact (add_pos_of_pos_of_nonneg r0 (exp g0 _)).ne'
      · rw [Pi.add_apply, ex1]
        exact (add_pos_of_nonneg_of_pos (pg _) (g0 s)).ne'
      · rw [ex1]
        exact (g0' s).ne'

end A

theorem tr {V I K : Type*} [AddCommGroup V] [Module ℝ V] [Fintype I] {x : I → V} {c : I → K}
    {d n k : ℕ} (h : Wg x c) (E : I ≃ Fin n) (F : K ≃ Fin k) (L : V ≃ₗ[ℝ] PG.E d) :
    Ws d n k (fun t => L (x (E.symm t))) (fun t => F (c (E.symm t))) := by
  refine ⟨F.surjective.comp (h.a.comp E.symm.surjective), ?_, ?_⟩
  · intro i j n
    obtain ⟨f, r, a, b⟩ := h.b (F.symm i) (F.symm j) fun e => n (F.symm.injective e)
    refine ⟨f ∘ₗ L.symm.toLinearMap, r, ?_, ?_⟩
    · intro t e
      simpa using a (E.symm t) (by rw [← e]; simp)
    · intro t e
      simpa using b (E.symm t) (by rw [← e]; simp)
  · rintro t j n ⟨s, s1, s2⟩
    obtain ⟨b, u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.c (E.symm t) (F.symm j)
      (fun e => n (by rw [e]; simp)) ⟨E.symm s, fun e => s1 (E.symm.injective e),
        F.injective s2⟩
    refine ⟨F b, fun s => u (E.symm s), fun s => v (E.symm s), ?_, fun s => h2 _, fun s => h3 _,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      exact h1 (by rw [← e]; simp)
    · intro s a
      rcases h4 _ a with e | e
      · exact Or.inl (E.symm.injective e)
      · exact Or.inr (by rw [e]; simp)
    · intro s a
      obtain ⟨e, g⟩ := h5 _ a
      exact ⟨fun z => e (by rw [z]), by rw [g]⟩
    · rw [Equiv.sum_comp E.symm u, h6]
    · rw [Equiv.sum_comp E.symm v, h7]
    · rw [Equiv.sum_comp E.symm fun s => u s • L (x s),
        Equiv.sum_comp E.symm fun s => v s • L (x s)]
      simp only [← map_smul, ← map_sum]
      rw [h8]
    · have e : (fun t => L (x (E.symm t))) '' {s | u (E.symm s) ≠ 0 ∨ v (E.symm s) ≠ 0} =
          L.toLinearMap.toAffineMap '' (x '' {s | u s ≠ 0 ∨ v s ≠ 0}) := by
        ext y
        constructor
        · rintro ⟨s, a, rfl⟩
          exact ⟨_, ⟨_, a, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨s, a, rfl⟩, rfl⟩
          exact ⟨E s, by simpa using a, by simp⟩
      rw [e, ← AffineSubspace.map_span, h9]
      rw [eq_top_iff]
      intro y _
      exact ⟨L.symm y, trivial, by simp⟩

theorem tl {V I K : Type*} [AddCommGroup V] [Module ℝ V] {x : I → V} {c : I → K}
    {d n k : ℕ} {e : V} (h : ∀ i j, i ≠ j → ∃ (f : V →ₗ[ℝ] ℝ) (r : ℝ), f e = 0 ∧
      (∀ t, c t = i → f (x t) < r) ∧ ∀ t, c t = j → r < f (x t)) (e0 : e ≠ 0)
    (E : I ≃ Fin n) (F : K ≃ Fin k) (L : V ≃ₗ[ℝ] PG.E d) :
    Lz d n k (fun t => L (x (E.symm t))) (fun t => F (c (E.symm t))) := by
  refine ⟨L e, by simpa using e0, ?_⟩
  intro i j n
  obtain ⟨f, r, z, a, b⟩ := h (F.symm i) (F.symm j) fun e => n (F.symm.injective e)
  refine ⟨f ∘ₗ L.symm.toLinearMap, r, by simpa using z, ?_, ?_⟩
  · intro t e
    simpa using a (E.symm t) (by rw [← e]; simp)
  · intro t e
    simpa using b (E.symm t) (by rw [← e]; simp)

end

end PG.Gc
