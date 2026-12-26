import PartitionGraphs.Com

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [DecidableEq I] {d : ℕ}

def K (v : I → E d) (U : Finset I) : Set (E d) :=
  {y | ∃ w : I → ℝ, (∀ x, 0 ≤ w x) ∧ y = ∑ x ∈ U, w x • v x}

def Sc (v : I → E d) (X Y : Finset I) : Prop :=
  ∃ f : E d →ₗ[ℝ] ℝ, (∀ x ∈ X, 0 < f (v x)) ∧ ∀ x ∈ Y, f (v x) < 0

variable {v : I → E d}

theorem Sc.s {X Y : Finset I} (h : Sc v X Y) : Sc v Y X := by
  obtain ⟨f, a, b⟩ := h
  refine ⟨-f, fun x hx => ?_, fun x hx => ?_⟩
  · have := b x hx
    rw [LinearMap.neg_apply]
    linarith
  · have := a x hx
    rw [LinearMap.neg_apply]
    linarith

theorem Sc.m {X Y X' Y' : Finset I} (h : Sc v X Y) (a : X' ⊆ X) (b : Y' ⊆ Y) : Sc v X' Y' := by
  obtain ⟨f, u, w⟩ := h
  exact ⟨f, fun x hx => u x (a hx), fun x hx => w x (b hx)⟩

theorem k0 (U : Finset I) : (0 : E d) ∈ K v U := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem ka {U : Finset I} {y z : E d} (a : y ∈ K v U) (b : z ∈ K v U) : y + z ∈ K v U := by
  obtain ⟨w, h, rfl⟩ := a
  obtain ⟨w', h', rfl⟩ := b
  refine ⟨fun x => w x + w' x, fun x => add_nonneg (h x) (h' x), ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (add_smul _ _ _).symm

theorem ks {U : Finset I} {y : E d} {c : ℝ} (hc : 0 ≤ c) (a : y ∈ K v U) : c • y ∈ K v U := by
  obtain ⟨w, h, rfl⟩ := a
  refine ⟨fun x => c * w x, fun x => mul_nonneg hc (h x), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => (mul_smul _ _ _).symm

theorem ki {U : Finset I} {x : I} (a : x ∈ U) : v x ∈ K v U := by
  refine ⟨fun z => if z = x then 1 else 0, fun z => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.sum_eq_single x]
    · simp
    · intro b _ n
      simp [n]
    · intro n
      exact absurd a n

theorem km {U U' : Finset I} (a : U ⊆ U') : K v U ⊆ K v U' := by
  rintro y ⟨w, h, rfl⟩
  refine ⟨fun x => if x ∈ U then w x else 0, fun z => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact h z
    · exact le_rfl
  · rw [← Finset.sum_subset a]
    · exact Finset.sum_congr rfl fun x hx => by simp [hx]
    · intro x _ n
      simp [n]

theorem kc (U : Finset I) : Convex ℝ (K v U) := by
  intro x hx y hy a b ha hb _
  exact ka (ks ha hx) (ks hb hy)

theorem kn {U : Finset I} {x : I} {y : E d} (a : y ∈ K v (insert x U)) :
    ∃ z ∈ K v U, ∃ s : ℝ, 0 ≤ s ∧ y = z + s • v x := by
  by_cases h : x ∈ U
  · rw [Finset.insert_eq_of_mem h] at a
    exact ⟨y, a, 0, le_rfl, by simp⟩
  · obtain ⟨w, p, rfl⟩ := a
    refine ⟨∑ x ∈ U, w x • v x, ⟨w, p, rfl⟩, w x, p x, ?_⟩
    rw [Finset.sum_insert h, add_comm]

theorem kg {U : Finset I} (f : E d →ₗ[ℝ] ℝ) (h : ∀ x ∈ U, 0 ≤ f (v x)) {y : E d}
    (a : y ∈ K v U) : 0 ≤ f y := by
  obtain ⟨w, p, rfl⟩ := a
  rw [map_sum]
  refine Finset.sum_nonneg fun x hx => ?_
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (p x) (h x hx)

theorem kz {U : Finset I} (f : E d →ₗ[ℝ] ℝ) (h : ∀ x ∈ U, 0 < f (v x)) {y : E d}
    (a : y ∈ K v U) (z : f y ≤ 0) : y = 0 := by
  obtain ⟨w, p, rfl⟩ := a
  have q : ∀ x ∈ U, 0 ≤ w x * f (v x) := fun x hx => mul_nonneg (p x) (h x hx).le
  have e : ∑ x ∈ U, w x * f (v x) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg q)
    rw [map_sum] at z
    simpa using z
  refine Finset.sum_eq_zero fun x hx => ?_
  have t := (Finset.sum_eq_zero_iff_of_nonneg q).1 e x hx
  rcases mul_eq_zero.1 t with t | t
  · rw [t, zero_smul]
  · exact absurd t (h x hx).ne'

theorem kb {U : Finset I} (h : E d →ₗ[ℝ] ℝ) {y : E d} (a : y ∈ K v U) (p : 0 < h y) :
    ∃ x ∈ U, 0 < h (v x) ∧ ∃ e : ℝ, 0 < e ∧ y - e • v x ∈ K v U := by
  obtain ⟨w, q, rfl⟩ := a
  rw [map_sum] at p
  obtain ⟨x, hx, t⟩ := Finset.exists_lt_of_sum_lt (s := U) (f := fun _ => (0 : ℝ))
    (g := fun x => h (w x • v x)) (by simpa using p)
  simp only [map_smul, smul_eq_mul] at t
  have w0 : 0 < w x := by
    rcases (q x).lt_or_eq with l | l
    · exact l
    · rw [← l] at t
      simp at t
  refine ⟨x, hx, (mul_pos_iff_of_pos_left w0).1 t, w x, w0, ?_⟩
  rw [← Finset.sum_erase_add _ _ hx, add_sub_cancel_right]
  exact km (Finset.erase_subset x U) ⟨w, q, rfl⟩

theorem al {X Y : Finset I} (F G : E d →ₗ[ℝ] ℝ) (f : ∀ x ∈ X, 0 < F (v x))
    (g : ∀ x ∈ Y, 0 < G (v x)) (n : ∀ y, y ∈ K v X → y ∈ K v Y → y = 0) : Sc v X Y := by
  classical
  let X' : Finset (E d) := X.image v
  let Y' : Finset (E d) := Y.image fun x => -v x
  let N : Set (E d) := {z | ∃ a ∈ K v X, ∃ b ∈ K v Y, z = a - b ∧ 0 < F a + G b}
  have cN : Convex ℝ N := by
    rintro _ ⟨a, ha, b, hb, rfl, l⟩ _ ⟨a', ha', b', hb', rfl, l'⟩ r s hr hs e
    refine ⟨r • a + s • a', ka (ks hr ha) (ks hs ha'), r • b + s • b',
      ka (ks hr hb) (ks hs hb'), by module, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    have q : r * F a + s * F a' + (r * G b + s * G b') =
        r * (F a + G b) + s * (F a' + G b') := by ring
    rw [q]
    rcases hr.lt_or_eq with z | z
    · exact add_pos_of_pos_of_nonneg (mul_pos z l) (mul_nonneg hs l'.le)
    · have : s = 1 := by linarith
      rw [← z, this]
      linarith
  have t : Disjoint (hu ({0} : Finset (E d))) (hu (X' ∪ Y')) := by
    rw [hu, hu, Finset.coe_singleton, convexHull_singleton, Set.disjoint_singleton_left]
    intro z
    have m : (0 : E d) ∈ N := by
      refine convexHull_min ?_ cN z
      intro y hy
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        exact ⟨v x, ki hx, 0, k0 Y, by simp, by simpa using f x hx⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        exact ⟨0, k0 X, v x, ki hx, by simp, by simpa using g x hx⟩
    obtain ⟨a, ha, b, hb, e, l⟩ := m
    have e' : a = b := (sub_eq_zero.1 e.symm)
    have a0 := n a ha (by rw [e']; exact hb)
    rw [← e', a0] at l
    simp at l
  obtain ⟨φ, r, a, b⟩ := hb t
  have r0 : 0 < r := by simpa using a 0 (by simp)
  refine ⟨φ, fun x hx => ?_, fun x hx => ?_⟩
  · exact r0.trans (b _ (Finset.mem_union_left _ (Finset.mem_image_of_mem v hx)))
  · have := b _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => -v x) hx))
    rw [map_neg] at this
    linarith

theorem sk {X Y : Finset I} (h : Sc v X Y) {y : E d} (a : y ∈ K v X) (b : y ∈ K v Y) :
    y = 0 := by
  obtain ⟨f, p, q⟩ := h
  refine kz f p a ?_
  have := kg (-f) (fun x hx => by
    rw [LinearMap.neg_apply]
    linarith [q x hx]) b
  rw [LinearMap.neg_apply] at this
  linarith

theorem lc (f : E d →ₗ[ℝ] ℝ) : Continuous f := f.continuous_of_finiteDimensional

theorem cp {U : Finset I} (g : E d →ₗ[ℝ] ℝ) (h : ∀ x ∈ U, 0 < g (v x)) (M : ℝ) :
    IsCompact (K v U ∩ {y | g y ≤ M}) := by
  have c : IsCompact (Set.univ.pi fun x : I => Set.Icc (0 : ℝ) (if x ∈ U then M / g (v x) else 0)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have m : Continuous fun w : I → ℝ => ∑ x ∈ U, w x • v x :=
    continuous_finsetSum _ fun x _ => (continuous_apply x).smul continuous_const
  have e : K v U ∩ {y | g y ≤ M} = ((fun w : I → ℝ => ∑ x ∈ U, w x • v x) '' (Set.univ.pi
      fun x : I => Set.Icc (0 : ℝ) (if x ∈ U then M / g (v x) else 0))) ∩ {y | g y ≤ M} := by
    ext y
    constructor
    · rintro ⟨⟨w, p, rfl⟩, l⟩
      refine ⟨⟨fun x => if x ∈ U then w x else 0, ?_, ?_⟩, l⟩
      · intro x _
        by_cases hx : x ∈ U
        · simp only [hx, ite_true]
          refine ⟨p x, (le_div_iff₀ (h x hx)).2 ?_⟩
          have l' : g (∑ x ∈ U, w x • v x) ≤ M := l
          rw [map_sum] at l'
          refine le_trans ?_ l'
          have := Finset.single_le_sum (f := fun x => g (w x • v x)) (fun x hx => by
            rw [map_smul, smul_eq_mul]
            exact mul_nonneg (p x) (h x hx).le) hx
          simpa using this
        · simp [hx]
      · exact Finset.sum_congr rfl fun x hx => by simp [hx]
    · rintro ⟨⟨w, p, rfl⟩, l⟩
      exact ⟨⟨w, fun x => (p x trivial).1, rfl⟩, l⟩
  rw [e]
  exact (c.image m).inter_right (isClosed_le (lc g) continuous_const)

theorem kl {U : Finset I} (g : E d →ₗ[ℝ] ℝ) (h : ∀ x ∈ U, 0 < g (v x)) : IsClosed (K v U) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have o : IsOpen {z | g z < g y + 1} := isOpen_lt (lc g) continuous_const
  have t : y ∈ closure ({z | g z < g y + 1} ∩ K v U) :=
    o.inter_closure ⟨by simp, hy⟩
  have s : {z | g z < g y + 1} ∩ K v U ⊆ K v U ∩ {z | g z ≤ g y + 1} :=
    fun z hz => ⟨hz.2, (show g z < g y + 1 from hz.1).le⟩
  exact (closure_minimal s (cp g h _).isClosed t).1

end

end PG.Vi
