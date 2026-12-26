import PartitionGraphs.Pl5

namespace PG.Pl

noncomputable section

variable {S : Finset (E 2)} {p : E 2} {u : ℤ → E 2} {n : ℤ} {k : ℕ} {b c : ℤ → ℤ}

theorem nd {i j : ℤ} (a : i - k < j) (d : j < i + k) (e : j ≠ i) : ¬(k : ℤ) ∣ j - i := by
  intro h
  have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
  omega

theorem up_n {i j : ℤ} (h : ¬(k : ℤ) ∣ j - i) : up k b i j = b j := by
  rw [up, ite_eq_right h]

theorem up_y (i : ℤ) : up k b i i = b i + 1 := by
  rw [up, ite_eq_left (by simp)]

theorem b9 (n2 : 2 ≤ n) (k2 : 2 ≤ k) (G : Ge S p n u) (h : Vd (Tt S p u) n k b) (i : ℤ)
    (h' : Vd (Tt S p u) n k (up k b i)) : Rp S k p (pt S p u k b) (pt S p u k (up k b i)) := by
  have e0 : up k b i (i - 1) = b (i - 1) := up_n (nd (by omega) (by omega) (by omega))
  have e1 : up k b i (i + 1) = b (i + 1) := up_n (nd (by omega) (by omega) (by omega))
  have c0 : ∀ j ∈ Finset.Ico (i + 1) (i - 1 + k), bl S p u (up k b i) j = bl S p u b j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    unfold bl
    rw [up_n (nd (by omega) (by omega) (by omega)), up_n (nd (by omega) (by omega) (by omega))]
  have I : Finset.Ico (i - 1) (i - 1 + (k : ℤ)) =
      insert i (insert (i - 1) (Finset.Ico (i + 1) (i - 1 + k))) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have a1 : ∀ x, x ∈ bl S p u b i ↔ x ∈ bl S p u (up k b i) i ∨
      (Tt S p u (b i + 1) ∧ u (b i + 1) + p = x) := by
    intro x
    rw [bl_m, bl_m, e1, up_y]
    constructor
    · rintro ⟨t, t1, t2, t3, t4⟩
      by_cases y : t = b i + 1
      · rw [y] at t1 t4
        exact Or.inr ⟨t1, t4⟩
      · exact Or.inl ⟨t, t1, by omega, t3, t4⟩
    · rintro (⟨t, t1, t2, t3, t4⟩ | ⟨t1, t4⟩)
      · exact ⟨t, t1, by omega, t3, t4⟩
      · exact ⟨_, t1, by omega, h.m (by omega), t4⟩
  have a2 : ∀ x, x ∈ bl S p u (up k b i) (i - 1) ↔ x ∈ bl S p u b (i - 1) ∨
      (Tt S p u (b i + 1) ∧ u (b i + 1) + p = x) := by
    intro x
    rw [bl_m, bl_m, e0, sub_add_cancel, up_y]
    have := h.m (show i - 1 < i by omega)
    constructor
    · rintro ⟨t, t1, t2, t3, t4⟩
      by_cases y : t = b i + 1
      · rw [y] at t1 t4
        exact Or.inr ⟨t1, t4⟩
      · exact Or.inl ⟨t, t1, t2, by omega, t4⟩
    · rintro (⟨t, t1, t2, t3, t4⟩ | ⟨t1, t4⟩)
      · exact ⟨t, t1, t2, by omega, t4⟩
      · exact ⟨_, t1, by omega, le_rfl, t4⟩
  have q1 := b2 (by omega) G h (i - 1)
  have q2 := b2 (by omega) G h' (i - 1)
  rw [I, Finset.image_insert, Finset.image_insert] at q1 q2
  rw [Finset.image_congr (g := bl S p u b) (fun j hj => c0 j (Finset.mem_coe.1 hj))] at q2
  by_cases y : Tt S p u (b i + 1)
  · refine rp_m (b8 n2 G h) (b8 n2 G h') (b6 n2 G h) (b6 n2 G h') ?_
    refine ⟨(Finset.Ico (i + 1) (i - 1 + (k : ℤ))).image (bl S p u b), bl S p u (up k b i) i, bl S p u b (i - 1), u (b i + 1) + p, ?_, ?_, ?_, ?_⟩
    · intro z
      exact b4 n2 G h' (show i - 1 < i by omega) (by omega) ((a2 _).2 (Or.inr ⟨y, rfl⟩)) z
    · intro z
      exact b4 n2 G h (show i - 1 < i by omega) (by omega) z ((a1 _).2 (Or.inr ⟨y, rfl⟩))
    · rw [q1]
      congr 1
      ext x
      rw [a1, Finset.mem_insert]
      constructor
      · rintro (z | ⟨_, z⟩)
        · exact Or.inr z
        · exact Or.inl z.symm
      · rintro (z | z)
        · exact Or.inr ⟨y, z.symm⟩
        · exact Or.inl z
    · rw [q2]
      congr 2
      ext x
      rw [a2, Finset.mem_insert]
      constructor
      · rintro (z | ⟨_, z⟩)
        · exact Or.inr z
        · exact Or.inl z.symm
      · rintro (z | z)
        · exact Or.inr ⟨y, z.symm⟩
        · exact Or.inl z
  · have z1 : bl S p u b i = bl S p u (up k b i) i := by
      ext x
      rw [a1]
      exact or_iff_left fun z => y z.1
    have z2 : bl S p u (up k b i) (i - 1) = bl S p u b (i - 1) := by
      ext x
      rw [a2]
      exact or_iff_left fun z => y z.1
    have z3 : pt S p u k (up k b i) = pt S p u k b := by rw [q1, q2, z1, z2]
    rw [z3]
    exact rp_r (b8 n2 G h) (b6 n2 G h)

theorem tw (n2 : 2 ≤ n) (G : Ge S p n u) (h : Vd (Tt S p u) n k b) (s : k < S.card) :
    ∃ i s t, Tt S p u s ∧ Tt S p u t ∧ b i < s ∧ s < t ∧ t ≤ b (i + 1) := by
  have a : ∀ x : E 2, ∃ i : ℤ, x ∈ S → 0 ≤ i ∧ i < k ∧ x ∈ bl S p u b i := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := b7 n2 G h hx
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun z => absurd z hx⟩
  choose f hf using a
  obtain ⟨x, hx, y, hy, e, e'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := Finset.Ico (0 : ℤ) k) (by rw [Int.card_Ico]; omega) (f := f)
    (fun x hx => by
      have := hf x (Finset.mem_coe.1 hx)
      exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨this.1, this.2.1⟩))
  obtain ⟨t, t1, t2, t3, t4⟩ := bl_m.1 (hf x hx).2.2
  obtain ⟨r, r1, r2, r3, r4⟩ := bl_m.1 (hf y hy).2.2
  rw [← e'] at r2 r3
  rcases lt_trichotomy t r with l | l | l
  · exact ⟨f x, t, r, t1, r1, t2, l, r3⟩
  · exact absurd (by rw [← t4, ← r4, l]) e
  · exact ⟨f x, r, t, r1, t1, r2, l, t3⟩

theorem ra (n2 : 2 ≤ n) (k2 : 2 ≤ k) (G : Ge S p n u) (s : k < S.card)
    (h : Vd (Tt S p u) n k b) (h' : Vd (Tt S p u) n k c) (g : Al (Tt S p u) n b)
    (g' : Al (Tt S p u) n c) (l : ∀ i, b i ≤ c i) : Rp S k p (pt S p u k b) (pt S p u k c) := by
  refine ch (by omega) (by omega) G.t h' g' (fun b h => tw n2 G h s)
    (fun b => Rp S k p (pt S p u k b) (pt S p u k c)) (rp_r (b8 n2 G h') (b6 n2 G h'))
    (fun b i h h' r => (b9 n2 k2 G h i h').t r) _ b rfl h g l

theorem rx (n2 : 2 ≤ n) (k2 : 2 ≤ k) (G : Ge S p n u) (s : k < S.card)
    (h : Vd (Tt S p u) n k b) (h' : Vd (Tt S p u) n k c) (g : Al (Tt S p u) n b)
    (g' : Al (Tt S p u) n c) : Rp S k p (pt S p u k b) (pt S p u k c) := by
  have m := mx h h'
  have gm : Al (Tt S p u) n fun i => max (b i) (c i) := by
    rcases g with g | ⟨g, g0⟩
    · exact Or.inl g
    · rcases g' with g' | ⟨_, g1⟩
      · exact Or.inl g'
      · refine Or.inr ⟨g, ?_⟩
        show max (b 0) (c 0) = -1
        rw [g0, g1, max_self]
  exact (ra n2 k2 G s h m g gm fun i => le_max_left _ _).t
    (ra n2 k2 G s h' m g' gm fun i => le_max_right _ _).s

end

end PG.Pl
