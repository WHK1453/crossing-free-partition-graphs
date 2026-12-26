import PartitionGraphs.Ni7

namespace PG.Ni

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

theorem sg {A : Finset (E d)} {a b : E d} (ha : a ∈ A) (hb : b ∈ A) {s : ℝ} (s0 : 0 ≤ s)
    (s1 : s ≤ 1) : a + s • (b - a) ∈ hu A := by
  have t := hu_cv A (hu_sub ha) (hu_sub hb) (sub_nonneg.2 s1) s0 (sub_add_cancel 1 s)
  convert t using 1
  module

theorem l6 (h : P33) {T : Finset (E d)} {P : Finset (Finset (E d))} (c : Cf T 4 P)
    (g : ∀ X ∈ P, X.card = 2) : Lg P := by
  have g' : ∀ X ∈ P, 1 < X.card := fun X hX => by
    rw [g X hX]
    norm_num
  by_cases ed : Ed P
  · obtain ⟨Q, p, r, _, m⟩ := e4 c ed
    exact l3 g' r m
  let σ := P.equivFinOfCardEq c.d
  obtain ⟨s, s1, s2, s3⟩ : ∃ s : Fin 4 → Finset (E d), (∀ i, s i ∈ P) ∧
      (∀ i j, i ≠ j → s i ≠ s j) ∧ ∀ X ∈ P, ∃ i, s i = X :=
    ⟨fun i => (σ.symm i).1, fun i => (σ.symm i).2,
      fun i j n t => n (σ.symm.injective (Subtype.ext t)),
      fun X hX => ⟨σ ⟨X, hX⟩, congrArg Subtype.val (σ.symm_apply_apply ⟨X, hX⟩)⟩⟩
  have ab : ∀ i, ∃ a b, s i = {a, b} := fun i => by
    obtain ⟨a, b, _, t⟩ := Finset.card_eq_two.1 (g _ (s1 i))
    exact ⟨a, b, t⟩
  choose a b ab using ab
  have aM : ∀ i, a i ∈ s i := fun i => by rw [ab]; simp
  have bM : ∀ i, b i ∈ s i := fun i => by rw [ab]; simp
  obtain ⟨u, hu'⟩ : ∃ u : Fin 4 → E d, ∀ i, u i = b i - a i := ⟨_, fun i => rfl⟩
  have au : ∀ i, a i + u i = b i := fun i => by rw [hu']; abel
  have ns : Ns a u := by
    intro i j k ij ik jk f r r1 r2 r3 r4 r5 r6
    rw [au] at r2 r4 r6
    refine ed ⟨s i, s1 i, s j, s1 j, s k, s1 k, s2 i j ij, s2 i k ik, s2 j k jk, f, r, ?_, ?_⟩
    · intro x hx
      rw [ab] at hx
      rcases Finset.mem_insert.1 hx with t | t
      · rw [t]
        exact r1
      · rw [Finset.mem_singleton.1 t]
        exact r2
    · intro x hx
      rw [ab, ab] at hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (t | t) | (t | t) <;> rw [t] <;> assumption
  have li : ¬LinearIndependent ℝ u := by
    intro v
    obtain ⟨p, q, p0, p1, q0, q1, t⟩ := q6 ns v
    rw [hu', hu'] at t
    have w1 := sg (aM 0) (bM 0) p0 p1
    have w2 := sg (aM 1) (bM 1) q0 q1
    rw [← t] at w2
    exact Set.disjoint_left.1 (c.b _ (s1 0) _ (s1 1) (s2 0 1 (by decide))) w1 w2
  have fr : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ Module.finrank ℝ (E 3) := by
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin] at li
    rw [Module.finrank_fin_fun]
    have : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) < 4 := not_le.1 li
    omega
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.1 fr
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend f
  have um : ∀ i, u i ∈ Submodule.span ℝ (Set.range u) := fun i =>
    Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨c', k1, k2⟩ := l5 c φ (Submodule.span ℝ (Set.range u)) (a 0) (fun x hx => by
      obtain ⟨X, hX, hx⟩ := cf_x c hx
      obtain ⟨i, rfl⟩ := s3 X hX
      rw [ab] at hx
      rcases Finset.mem_insert.1 hx with t | t
      · rw [t]
        exact q5 ns i 0
      · rw [Finset.mem_singleton.1 t, ← au]
        have := Submodule.add_mem _ (q5 ns i 0) (um i)
        convert this using 1
        abel) fun x hx t => by
      have w : φ x = f ⟨x, hx⟩ := LinearMap.congr_fun hφ ⟨x, hx⟩
      rw [w] at t
      exact congrArg Subtype.val (hf (t.trans (map_zero f).symm))
  refine k2 (l4 h c' fun X hX => ?_)
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hX
  have := k1 Y hY
  have := g' Y hY
  omega

theorem n3 {P N : Finset (Finset (E d))} (h : ∀ X ∈ P, 1 < X.card → X ∈ N) (l : N.card ≤ 3) :
    Nt P := by
  have : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 ∨ N.card = 3 := by omega
  rcases this with t | t | t | t
  · refine ⟨∅, ∅, ∅, fun X hX u => ?_⟩
    have := h X hX u
    rw [Finset.card_eq_zero.1 t] at this
    exact absurd this (Finset.notMem_empty X)
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 t
    exact ⟨A, A, A, fun X hX u => Or.inl (Finset.mem_singleton.1 (h X hX u))⟩
  · obtain ⟨A, B, _, rfl⟩ := Finset.card_eq_two.1 t
    refine ⟨A, B, B, fun X hX u => ?_⟩
    have := h X hX u
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.imp_right Or.inl
  · obtain ⟨A, B, C, _, _, _, rfl⟩ := Finset.card_eq_three.1 t
    refine ⟨A, B, C, fun X hX u => ?_⟩
    have := h X hX u
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at this
    exact this

theorem n4 (h : P33) {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf S k P)
    (l : S.card ≤ k + 4) : ∃ Q, Rb S k P Q ∧ Nt Q := by
  obtain ⟨N, hN⟩ : ∃ N, N = P.filter fun X => 1 < X.card := ⟨_, rfl⟩
  have m : ∀ X, X ∈ N ↔ X ∈ P ∧ 1 < X.card := fun X => by rw [hN, Finset.mem_filter]
  have NP : N ⊆ P := fun X hX => ((m X).1 hX).1
  have lo : ∀ M ⊆ N, M.card ≤ ∑ X ∈ M, (X.card - 1) := by
    intro M hM
    calc M.card = ∑ _X ∈ M, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun X hX => by
          have := ((m X).1 (hM hX)).2
          omega
  have t := ct c NP
  have t' := lo N (Finset.Subset.refl _)
  by_cases n : N.card ≤ 3
  · exact ⟨P, rb_r c, n3 (fun X hX u => (m X).2 ⟨hX, u⟩) n⟩
  have n' : N.card = 4 := by omega
  have two : ∀ X ∈ N, X.card = 2 := by
    intro X hX
    have u := lo (N.erase X) (Finset.erase_subset _ _)
    have v := Finset.add_sum_erase N (fun X => X.card - 1) hX
    have w := Finset.card_erase_of_mem hX
    have z := ((m X).1 hX).2
    have v' : (X.card - 1) + ∑ X ∈ N.erase X, (X.card - 1) = ∑ X ∈ N, (X.card - 1) := v
    omega
  have cN : Cf (N.biUnion id) 4 N :=
    ⟨fun A a => c.a A (NP a), fun A a B b => c.b A (NP a) B (NP b), rfl, n'⟩
  obtain ⟨X, hX, Y, hY, xy, x, hx, d1, d2, d3⟩ := l6 h cN two
  obtain ⟨Q, B', r1, _, _, _, _, r6⟩ := t1 _ le_rfl c (NP hX) (NP hY) xy hx d1 d2
    fun C hC u v w => d3 C ((m C).2 ⟨hC, u⟩) v w
  refine ⟨Q, r1, n3 (N := insert B' ((N.erase X).erase Y)) (fun C hC u => ?_) ?_⟩
  · rcases r6 C hC u with g | g | ⟨g1, g2, g3⟩
    · rw [g, Finset.card_erase_of_mem hx, two X hX] at u
      omega
    · rw [g]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨g3, Finset.mem_erase.2
        ⟨g2, (m C).2 ⟨g1, u⟩⟩⟩)
  · have u1 := Finset.card_insert_le B' ((N.erase X).erase Y)
    have u2 := Finset.card_erase_of_mem hX
    have u3 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨xy.symm, hY⟩ : Y ∈ N.erase X)
    omega

end

end PG.Ni

namespace PG

theorem p94 (h : P33) : P94 := by
  intro d k S k2 s
  constructor
  · intro l
    refine Ni.cno (by omega) s fun P Q a b => ?_
    obtain ⟨P', p1, p2⟩ := Ni.n4 h a l
    obtain ⟨Q', q1, q2⟩ := Ni.n4 h b l
    exact (p1.t (Ni.a5 (by omega) (Ni.rcf p1) (Ni.rcf q1) p2 q2)).t q1.s
  · intro g l
    exact Ni.cno (by omega) s fun P Q a b => Ni.b2 (by omega) g l a b

end PG
