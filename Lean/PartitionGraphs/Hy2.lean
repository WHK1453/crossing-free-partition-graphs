import PartitionGraphs.Hy1

namespace PG.Hy

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

def Pt (S : Finset V) (x y : V) : Finset (Finset V) :=
  insert {x, y} ((S \ {x, y}).image fun z => {z})

theorem pt_m {S : Finset V} {x y : V} {A : Finset V} :
    A ∈ Pt S x y ↔ A = {x, y} ∨ ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ A = {z} := by
  rw [Pt, Finset.mem_insert, Finset.mem_image]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨z, h, e⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h
    exact ⟨z, h.1, fun q => h.2 (Or.inl q), fun q => h.2 (Or.inr q), e.symm⟩
  · rintro ⟨z, h, a, b, e⟩
    refine ⟨z, ?_, e.symm⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨h, fun q => q.elim a b⟩

theorem pt_s (S : Finset V) (x y : V) : Pt S x y = Pt S y x := by
  rw [Pt, Pt, Finset.pair_comm]

theorem pt_c {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (n : x ≠ y) :
    (Pt S x y).card = S.card - 1 := by
  have a : ({x, y} : Finset V) ⊆ S := by
    intro z h
    rcases Finset.mem_insert.1 h with h | h
    · rw [h]; exact hx
    · rw [Finset.mem_singleton.1 h]; exact hy
  have b := Finset.card_le_card a
  rw [Finset.card_pair n] at b
  rw [Pt, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    Finset.singleton_injective, Finset.card_sdiff_of_subset a, Finset.card_pair n]
  · omega
  · intro h
    obtain ⟨z, _, e⟩ := Finset.mem_image.1 h
    have c := congrArg Finset.card e
    rw [Finset.card_pair n, Finset.card_singleton] at c
    omega

theorem pt_i {S : Finset V} {x y z : V} (hz : z ∈ S) (xz : x ≠ z) (yz : y ≠ z) :
    Pt S x y = insert (insert x {y}) (insert {z} ((S \ {x, y, z}).image fun w => {w})) := by
  have e : S \ {x, y} = insert z (S \ {x, y, z}) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, b⟩
      by_cases c : w = z
      · exact Or.inl c
      · exact Or.inr ⟨a, fun q => by tauto⟩
    · rintro (a | ⟨a, b⟩)
      · subst a
        exact ⟨hz, fun q => q.elim (fun q => xz q.symm) fun q => yz q.symm⟩
      · exact ⟨a, fun q => b (by tauto)⟩
  rw [Pt, e, Finset.image_insert]

theorem mv {S : Finset V} {x y z : V} (hy : y ∈ S) (hz : z ∈ S) (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) : Mv (Pt S x y) (Pt S x z) := by
  refine ⟨(S \ {x, y, z}).image fun w => {w}, {y}, {z}, x, ?_, ?_, pt_i hz xz yz, ?_⟩
  · simpa using xy
  · simpa using xz
  · rw [pt_i hy xy yz.symm, Finset.insert_comm]
    have e : ({x, z, y} : Finset V) = {x, y, z} := by rw [Finset.pair_comm]
    rw [e]

theorem ad_r {S : Finset V} {p x y : V} (hx : x ∈ S) (hy : y ∈ S) (n : x ≠ y)
    (h : Rd p (Pt S x y)) : Ad S p x y := by
  refine ⟨hx, hy, n, fun z hz zx zy => ?_⟩
  obtain ⟨f, a, b⟩ := h {x, y} (pt_m.2 (Or.inl rfl)) {z} (pt_m.2 (Or.inr ⟨z, hz, zx, zy, rfl⟩))
    (fun e => by
      have c := congrArg Finset.card e
      rw [Finset.card_pair n, Finset.card_singleton] at c
      omega)
  exact ⟨f, a x (by simp), a y (by simp), b z (by simp)⟩

theorem r_ad {S : Finset V} {p x y : V} (g : Gn S p) (h : Ad S p x y) : Rd p (Pt S x y) := by
  obtain ⟨hx, hy, n, h⟩ := h
  intro A a B b m
  rcases pt_m.1 a with a | ⟨u, hu, ux, uy, a⟩ <;> rcases pt_m.1 b with b | ⟨v, hv, vx, vy, b⟩
  · exact absurd (a.trans b.symm) m
  · obtain ⟨f, q, r, s⟩ := h v hv vx vy
    refine ⟨f, fun w hw => ?_, fun w hw => ?_⟩
    · rw [a, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with e | e <;> rw [e]
      · exact q
      · exact r
    · rw [b, Finset.mem_singleton] at hw
      rw [hw]
      exact s
  · obtain ⟨f, q, r, s⟩ := h u hu ux uy
    refine ⟨-f, fun w hw => ?_, fun w hw => ?_⟩
    · rw [a, Finset.mem_singleton] at hw
      rw [hw, LinearMap.neg_apply]
      linarith
    · rw [b, Finset.mem_insert, Finset.mem_singleton] at hw
      rw [LinearMap.neg_apply]
      rcases hw with e | e <;> rw [e] <;> linarith
  · have uv : u ≠ v := fun e => m (by rw [a, b, e])
    obtain ⟨f, hf⟩ := lf (gi g hu hv uv) ![1, -1]
    have f0 : f (u - p) = 1 := hf 0
    have f1 : f (v - p) = -1 := hf 1
    refine ⟨f, fun w hw => ?_, fun w hw => ?_⟩
    · rw [a, Finset.mem_singleton] at hw
      rw [hw, f0]
      norm_num
    · rw [b, Finset.mem_singleton] at hw
      rw [hw, f1]
      norm_num

theorem cf_r {S : Finset V} {p x y : V} (hx : x ∈ S) (hy : y ∈ S) (n : x ≠ y)
    (h : Rd p (Pt S x y)) : Cf S (S.card - 1) (Pt S x y) := by
  refine ⟨fun A a => ?_, fun A a B b m => ?_, ?_, pt_c hx hy n⟩
  · rcases pt_m.1 a with a | ⟨u, _, _, _, a⟩ <;> rw [a]
    · exact ⟨x, by simp⟩
    · exact ⟨u, by simp⟩
  · obtain ⟨f, u, v⟩ := h A a B b m
    refine (Sp.dj (A := B) (B := A) ⟨f, f p, fun w hw => ?_, fun w hw => ?_⟩).symm
    · have := v w hw
      rw [map_sub] at this
      linarith
    · have := u w hw
      rw [map_sub] at this
      linarith
  · ext w
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨A, a, hw⟩
      change w ∈ A at hw
      rcases pt_m.1 a with a | ⟨u, hu, _, _, a⟩
      · rw [a, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with e | e <;> rw [e] <;> assumption
      · rw [a, Finset.mem_singleton] at hw
        rw [hw]
        exact hu
    · intro hw
      by_cases q : w = x ∨ w = y
      · exact ⟨{x, y}, pt_m.2 (Or.inl rfl), by simpa using q⟩
      · exact ⟨{w}, pt_m.2 (Or.inr ⟨w, hw, fun e => q (Or.inl e), fun e => q (Or.inr e), rfl⟩),
          by simp⟩

theorem cl {S : Finset V} {P : Finset (Finset V)} (s : 2 ≤ S.card) (c : Cf S (S.card - 1) P) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ P = Pt S x y := by
  have pd : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro A a B b n
    show Disjoint A B
    exact Finset.disjoint_left.2 fun x u v =>
      n (cf_q c (Finset.mem_coe.1 a) (Finset.mem_coe.1 b) u v)
  have t : ∑ A ∈ P, A.card = S.card := by
    rw [← c.c, Finset.card_biUnion pd]
    rfl
  have p1 : ∀ A ∈ P, 1 ≤ A.card := fun A a => Finset.card_pos.2 (c.a A a)
  obtain ⟨A, a, hA⟩ : ∃ A ∈ P, 1 < A.card := by
    by_contra q
    push Not at q
    have := Finset.sum_le_sum q
    rw [t, Finset.sum_const, c.d, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨x, hx, y, hy, n⟩ := Finset.one_lt_card.1 hA
  have xS := cf_s c a hx
  have yS := cf_s c a hy
  refine ⟨x, xS, y, yS, n, ?_⟩
  have r : ∀ T ⊆ P.erase A, T.card ≤ ∑ B ∈ T, B.card := by
    intro T hT
    have := Finset.sum_le_sum fun B hB => p1 B (Finset.mem_of_mem_erase (hT hB))
    simpa using this
  have t' : A.card + ∑ B ∈ P.erase A, B.card = S.card := by
    rw [Finset.add_sum_erase P Finset.card a, t]
  have e' : (P.erase A).card = S.card - 1 - 1 := by rw [Finset.card_erase_of_mem a, c.d]
  have r0 := r _ (Finset.Subset.refl _)
  have eA : A = {x, y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z h
      rcases Finset.mem_insert.1 h with h | h
      · rw [h]; exact hx
      · rw [Finset.mem_singleton.1 h]; exact hy
    · rw [Finset.card_pair n]
      omega
  apply Finset.eq_of_subset_of_card_le
  · intro B b
    by_cases q : B = A
    · exact pt_m.2 (Or.inl (q.trans eA))
    · have b' : B ∈ P.erase A := Finset.mem_erase.2 ⟨q, b⟩
      have r1 := r _ (Finset.erase_subset B (P.erase A))
      have t2 := Finset.add_sum_erase (P.erase A) Finset.card b'
      have e2 := Finset.card_erase_of_mem b'
      have b1 := p1 B b
      have bc : B.card = 1 := by omega
      obtain ⟨z, e⟩ := Finset.card_eq_one.1 bc
      have zB : z ∈ B := by rw [e]; simp
      refine pt_m.2 (Or.inr ⟨z, cf_s c b zB, fun h => q ?_, fun h => q ?_, e⟩)
      · exact cf_q c b a zB (by rw [h]; exact hx)
      · exact cf_q c b a zB (by rw [h]; exact hy)
  · rw [pt_c xS yS n, c.d]

end

end PG.Hy
