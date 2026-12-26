import PartitionGraphs.Ni5

namespace PG.Ni

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

def Ns (a u : Fin 4 → E d) : Prop :=
  ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ∀ (f : E d →ₗ[ℝ] ℝ) (r : ℝ),
    f (a i) < r → f (a i + u i) < r → r < f (a j) → r < f (a j + u j) → r < f (a k) →
      r < f (a k + u k) → False

theorem q1 {a u : Fin 4 → E d} (h : Ns a u) {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (f : E d →ₗ[ℝ] ℝ) (hj : f (u j) = 0) (hk : f (u k) = 0)
    (l1 : f (a i) < f (a j)) (l2 : f (a i) + f (u i) < f (a j)) (l3 : f (a i) < f (a k))
    (l4 : f (a i) + f (u i) < f (a k)) : False := by
  obtain ⟨m, m1, m2⟩ : ∃ m, max (f (a i)) (f (a i) + f (u i)) < m ∧ m < min (f (a j)) (f (a k)) :=
    exists_between (max_lt (lt_min l1 l3) (lt_min l2 l4))
  have m1 := max_lt_iff.1 m1
  have m2 := lt_min_iff.1 m2
  refine h i j k ij ik jk f m m1.1 ?_ m2.1 ?_ m2.2 ?_
  · rw [map_add]
    exact m1.2
  · rw [map_add, hj, add_zero]
    exact m2.1
  · rw [map_add, hk, add_zero]
    exact m2.2

theorem q2 {a u : Fin 4 → E d} (h : Ns a u) {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (f : E d →ₗ[ℝ] ℝ) (hi : f (u i) = 0) (hj : f (u j) = 0) (hk : f (u k) = 0) :
    ¬f (a i) < f (a j) := by
  intro l
  rcases lt_or_ge (f (a i)) (f (a k)) with g | g
  · exact q1 h ij ik jk f hj hk l (by linarith) g (by linarith)
  · refine q1 h ij.symm jk ik (-f) (by simp [hi]) (by simp [hk]) ?_ ?_ ?_ ?_ <;>
    · simp only [LinearMap.neg_apply]
      linarith

theorem q3 {a u : Fin 4 → E d} (h : Ns a u) {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (f : E d →ₗ[ℝ] ℝ) (hi : f (u i) = 0) (hj : f (u j) = 0) (hk : f (u k) = 0) :
    f (a i) = f (a j) :=
  le_antisymm (not_lt.1 (q2 h ij.symm jk ik f hj hi hk)) (not_lt.1 (q2 h ij ik jk f hi hj hk))

theorem q4 (i j : Fin 4) (n : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  revert i j
  decide

theorem q5 {a u : Fin 4 → E d} (h : Ns a u) (i j : Fin 4) :
    a i - a j ∈ Submodule.span ℝ (Set.range u) := by
  by_contra n
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem n
  have z : ∀ k, f (u k) = 0 := fun k =>
    LinearMap.mem_ker.1 (f2 (Submodule.subset_span (Set.mem_range_self k)))
  apply f1
  by_cases ij : i = j
  · rw [ij, sub_self, map_zero]
  · obtain ⟨k, k1, k2⟩ := q4 i j ij
    rw [map_sub, q3 h ij k1 k2 f (z i) (z j) (z k), sub_self]

theorem q6 {a u : Fin 4 → E d} (h : Ns a u) (v : LinearIndependent ℝ u) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ a 0 + s • u 0 = a 1 + t • u 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := Submodule.span ℝ (Set.range u))
    (v.repr : Submodule.span ℝ (Set.range u) →ₗ[ℝ] (Fin 4 →₀ ℝ))
  have g1 : ∀ x : Submodule.span ℝ (Set.range u), g x = v.repr x := fun x =>
    LinearMap.congr_fun hg x
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 → (E d →ₗ[ℝ] ℝ), ∀ i x, F i x = g x i :=
    ⟨fun i => (FunLike.evalLinearMap ℝ (Fin 4 →₀ ℝ) i).comp g, fun i x => rfl⟩
  have o : ∀ i j, F i (u j) = if i = j then 1 else 0 := by
    intro i j
    have t := g1 ⟨u j, Submodule.subset_span (Set.mem_range_self j)⟩
    rw [v.repr_eq_single j _ rfl] at t
    rw [hF]
    have t' : g (u j) = Finsupp.single j 1 := t
    rw [t', Finsupp.single_apply]
  have o1 : ∀ i, F i (u i) = 1 := fun i => by simp [o]
  have o0 : ∀ i j, i ≠ j → F i (u j) = 0 := fun i j n => by simp [o, n]
  have z : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → F i (a j) = F i (a k) := by
    intro i j k ij ik jk
    obtain ⟨l, l1, l2, l3⟩ : ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l := by
      clear o o1 o0 hF
      revert i j k
      decide
    exact q3 h jk l2 l3 (F i) (o0 i j ij) (o0 i k ik) (o0 i l l1)
  have w : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      0 ≤ F i (a j) - F i (a i) ∧ F i (a j) - F i (a i) ≤ 1 := by
    intro i j k ij ik jk
    have e := z i j k ij ik jk
    have oi := o1 i
    have oj := o0 i j ij
    have ok := o0 i k ik
    constructor
    · by_contra l
      refine q1 h ij ik jk (-F i) (by simp [oj]) (by simp [ok]) ?_ ?_ ?_ ?_ <;>
      · simp only [LinearMap.neg_apply]
        linarith
    · by_contra l
      refine q1 h ij ik jk (F i) oj ok ?_ ?_ ?_ ?_ <;> linarith
  have w0 := w 0 1 2 (by decide) (by decide) (by decide)
  have w1 := w 1 0 2 (by decide) (by decide) (by decide)
  refine ⟨_, _, w0.1, w0.2, w1.1, w1.2, ?_⟩
  have m0 : ∀ i, u i ∈ Submodule.span ℝ (Set.range u) := fun i =>
    Submodule.subset_span (Set.mem_range_self i)
  have m : (a 0 + (F 0 (a 1) - F 0 (a 0)) • u 0) - (a 1 + (F 1 (a 0) - F 1 (a 1)) • u 1) ∈
      Submodule.span ℝ (Set.range u) := by
    have := Submodule.sub_mem _ (Submodule.add_mem _ (q5 h 0 1)
      (Submodule.smul_mem _ (F 0 (a 1) - F 0 (a 0)) (m0 0)))
      (Submodule.smul_mem _ (F 1 (a 0) - F 1 (a 1)) (m0 1))
    convert this using 1
    abel
  have y : v.repr ⟨_, m⟩ = 0 := by
    rw [← g1]
    ext i
    rw [← hF]
    show F i ((a 0 + (F 0 (a 1) - F 0 (a 0)) • u 0) - (a 1 + (F 1 (a 0) - F 1 (a 1)) • u 1)) = 0
    simp only [map_sub, map_add, map_smul, smul_eq_mul, o]
    fin_cases i
    · simp
    · simp
    · have := z 2 0 1 (by decide) (by decide) (by decide)
      simp
      linarith
    · have := z 3 0 1 (by decide) (by decide) (by decide)
      simp
      linarith
  have y' := LinearMap.ker_eq_bot.1 v.repr_ker (y.trans (map_zero v.repr).symm)
  exact sub_eq_zero.1 (congrArg Subtype.val y')

end

end PG.Ni
