import PartitionGraphs.Com

namespace PG.Ni

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

theorem hi {B : Finset (E d)} (h : B.Nonempty) {x z : E d} (hz : z ∈ hu (insert x B)) :
    ∃ b ∈ hu B, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ s • x + t • b = z := by
  have cv : Convex ℝ {z : E d | ∃ b ∈ hu B, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      s • x + t • b = z} := by
    rintro y ⟨b, hb, s, t, s0, t0, st, e⟩ y' ⟨b', hb', s', t', s0', t0', st', e'⟩ p q p0 q0 pq
    obtain ⟨c, hc, ec⟩ := (hu_cv B).exists_mem_add_smul_eq hb hb' (mul_nonneg p0 t0)
      (mul_nonneg q0 t0')
    refine ⟨c, hc, p * s + q * s', p * t + q * t', add_nonneg (mul_nonneg p0 s0)
      (mul_nonneg q0 s0'), add_nonneg (mul_nonneg p0 t0) (mul_nonneg q0 t0'), ?_, ?_⟩
    · have : p * s + q * s' + (p * t + q * t') = p * (s + t) + q * (s' + t') := by ring
      rw [this, st, st', mul_one, mul_one, pq]
    · rw [ec, ← e, ← e']
      module
  refine convexHull_min (fun y hy => ?_) cv hz
  obtain ⟨b, hb⟩ := h
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with e | e
  · exact ⟨b, hu_sub hb, 1, 0, zero_le_one, le_rfl, add_zero 1, by
      rw [one_smul, zero_smul, add_zero, e]⟩
  · exact ⟨y, hu_sub e, 0, 1, le_rfl, zero_le_one, zero_add 1, by
      rw [one_smul, zero_smul, zero_add]⟩

theorem h1 (x : E d) : hu ({x} : Finset (E d)) = {x} := by
  show convexHull ℝ ((({x} : Finset (E d))) : Set (E d)) = {x}
  rw [Finset.coe_singleton, convexHull_singleton]

theorem hs {A B : Finset (E d)} {x : E d} (a : x ∈ hu A) (b : B ⊆ A) :
    hu (insert x B) ⊆ hu A := by
  refine convexHull_min (fun y hy => ?_) (hu_cv A)
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with e | e
  · rw [e]
    exact a
  · exact hu_sub (b e)

theorem hm {A B : Finset (E d)} (a : ∀ x ∈ B, x ∈ hu A) : hu B ⊆ hu A :=
  convexHull_min (fun y hy => a y (Finset.mem_coe.1 hy)) (hu_cv A)

theorem as {B : Finset (E d)} (h : B.Nonempty) {x z : E d} (a : z ∈ hu (insert x B))
    (b : x ∈ hu (insert z B)) (n : x ∉ hu B) : z = x := by
  obtain ⟨u, hu, s, t, s0, t0, st, e⟩ := hi h a
  obtain ⟨v, hv, s', t', s0', t0', st', e'⟩ := hi h b
  by_cases q : t = 0
  · rw [q, zero_smul, add_zero] at e
    rw [q, add_zero] at st
    rw [← e, st, one_smul]
  · exfalso
    apply n
    have t1 : 0 < t := lt_of_le_of_ne t0 (Ne.symm q)
    have k : 0 < s' * t + t' := by
      rcases s0'.eq_or_lt with g | g
      · rw [← g] at st' ⊢
        linarith
      · have := mul_pos g t1
        linarith
    have r : x = ((s' * t) / (s' * t + t')) • u + (t' / (s' * t + t')) • v := by
      apply smul_right_injective (E d) k.ne'
      show (s' * t + t') • x = (s' * t + t') • _
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ k.ne', mul_div_cancel₀ _ k.ne']
      have w : (s' * t + t') • x = x - (s' * s) • x := by
        have w1 : s' * t + t' = 1 - s' * s := by
          have : s = 1 - t := by linarith
          rw [this]
          linarith
        rw [w1, sub_smul, one_smul]
      rw [w]
      nth_rewrite 1 [← e']
      rw [← e]
      module
    rw [r]
    refine hu_cv B hu hv (div_nonneg (mul_nonneg s0' t0) k.le) (div_nonneg t0' k.le) ?_
    rw [← add_div, div_self k.ne']

theorem bs {B : Finset (E d)} (h : B.Nonempty) {x z : E d} (a : z ∈ hu (insert x B))
    (n : z ∉ hu B) : Disjoint (hu B) (hu (insert x {z})) := by
  obtain ⟨u, hu, s, t, s0, t0, st, e⟩ := hi h a
  refine Set.disjoint_left.2 fun y hy hy' => n ?_
  obtain ⟨z', hz', g, f, g0, f0, gf, e'⟩ := hi (Finset.singleton_nonempty z) hy'
  rw [h1, Set.mem_singleton_iff] at hz'
  rw [hz'] at e'
  have s1 : 0 < s := by
    refine lt_of_le_of_ne s0 fun q => n ?_
    rw [← q, zero_add] at st
    rw [← q, st, zero_smul, one_smul, zero_add] at e
    rw [← e]
    exact hu
  have k : 0 < s + t * g := by
    have := mul_nonneg t0 g0
    linarith
  have r : z = (s / (s + t * g)) • y + ((t * g) / (s + t * g)) • u := by
    apply smul_right_injective (E d) k.ne'
    show (s + t * g) • z = (s + t * g) • _
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ k.ne', mul_div_cancel₀ _ k.ne']
    have w : s + t * g = s * f + g := by
      have h1 : f = 1 - g := by linarith
      have h2 : t = 1 - s := by linarith
      rw [h1, h2]
      ring
    rw [w, ← e']
    have w2 : g • z = (g * s) • x + (g * t) • u := by
      rw [← e]
      module
    rw [add_smul, w2]
    module
  rw [r]
  refine hu_cv B hy hu (div_nonneg s0 k.le) (div_nonneg (mul_nonneg t0 g0) k.le) ?_
  rw [← add_div, div_self k.ne']

theorem st {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf S k P)
    {A B : Finset (E d)} (a : A ∈ P) (b : B ∈ P) (n : A ≠ B) {x : E d} (hx : x ∈ A)
    (e : (A.erase x).Nonempty) (h : Disjoint (hu (A.erase x)) (hu (insert x B)))
    (r : ∀ C ∈ P, C ≠ A → C ≠ B → Disjoint (hu C) (hu (insert x B))) :
    ∃ Q, Rb S k P Q ∧ ∀ C, C ∈ Q ↔ C = A.erase x ∨ C = insert x B ∨ (C ∈ P ∧ C ≠ A ∧ C ≠ B) := by
  obtain ⟨R, r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ds c a b n
  have m : ∀ C, C ∈ R ↔ C ∈ P ∧ C ≠ A ∧ C ≠ B := by
    intro C
    rw [r0, Finset.mem_insert, Finset.mem_insert]
    constructor
    · intro h
      exact ⟨Or.inr (Or.inr h), fun e => r1 (by rw [← e]; exact h),
        fun e => r2 (by rw [← e]; exact h)⟩
    · rintro ⟨h | h | h, u, v⟩
      · exact absurd h u
      · exact absurd h v
      · exact h
  have xB : x ∉ B := fun t => sp_d (cf_p c a b n) hx t
  have q : Cf S k (insert (A.erase x) (insert (insert x B) R)) := by
    refine mk2 e (Finset.insert_nonempty x B) (hb h) r4
      (fun C hC => sp_m (r5 C hC) (Finset.Subset.refl _) (Finset.erase_subset _ _))
      (fun C hC => ?_) r7 ?_ r3
    · obtain ⟨u, v, w⟩ := (m C).1 hC
      exact hb (r C u v w)
    · rw [r8]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases w : y = x
      · rw [w]
        simp [hx]
      · simp [w]
  refine ⟨_, rb_m c q ⟨R, A.erase x, B, x, Finset.notMem_erase x A, xB,
    by rw [Finset.insert_erase hx]; exact r0, rfl⟩, fun C => ?_⟩
  rw [Finset.mem_insert, Finset.mem_insert, m]

end

end PG.Ni
