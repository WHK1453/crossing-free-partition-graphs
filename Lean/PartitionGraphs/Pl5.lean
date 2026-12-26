import PartitionGraphs.Pl4

namespace PG.Pl

noncomputable section

abbrev Tt (S : Finset (E 2)) (p : E 2) (u : ℤ → E 2) (t : ℤ) : Prop := u t + p ∈ S

open Classical in
def bl (S : Finset (E 2)) (p : E 2) (u : ℤ → E 2) (b : ℤ → ℤ) (i : ℤ) : Finset (E 2) :=
  S.filter fun x => ∃ t, b i < t ∧ t ≤ b (i + 1) ∧ u t + p = x

def pt (S : Finset (E 2)) (p : E 2) (u : ℤ → E 2) (k : ℕ) (b : ℤ → ℤ) : Finset (Finset (E 2)) :=
  (Finset.Ico (0 : ℤ) k).image (bl S p u b)

variable {S : Finset (E 2)} {p : E 2} {u : ℤ → E 2} {n : ℤ} {k : ℕ} {b : ℤ → ℤ}

theorem bl_m {i : ℤ} {x : E 2} :
    x ∈ bl S p u b i ↔ ∃ t, Tt S p u t ∧ b i < t ∧ t ≤ b (i + 1) ∧ u t + p = x := by
  simp only [bl, Finset.mem_filter]
  constructor
  · rintro ⟨h, t, x1, x2, x3⟩
    exact ⟨t, by rw [Tt, x3]; exact h, x1, x2, x3⟩
  · rintro ⟨t, h, x1, x2, x3⟩
    exact ⟨by rw [← x3]; exact h, t, x1, x2, x3⟩

theorem b1 (G : Ge S p n u) (h : Vd (Tt S p u) n k b) (i q : ℤ) :
    bl S p u b (i + q * k) = bl S p u b i := by
  have a : ∀ i q : ℤ, bl S p u b i ⊆ bl S p u b (i + q * k) := by
    intro i q x hx
    obtain ⟨t, t1, t2, t3, t4⟩ := bl_m.1 hx
    refine bl_m.2 ⟨t + q * (2 * n), ?_, ?_, ?_, ?_⟩
    · rw [Tt, G.q]
      exact t1
    · rw [pm h.p]
      omega
    · rw [show i + q * k + 1 = i + 1 + q * k by ring, pm h.p]
      omega
    · rw [G.q]
      exact t4
  refine Finset.Subset.antisymm ?_ (a i q)
  have := a (i + q * k) (-q)
  rwa [show i + q * k + -q * k = i by ring] at this

theorem wd (k1 : 1 ≤ k) (a i : ℤ) : ∃ q : ℤ, a ≤ i + q * k ∧ i + q * k < a + k := by
  have r0 := Int.emod_nonneg (i - a) (show (k : ℤ) ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos (i - a) (show 0 < (k : ℤ) by omega)
  have r2 := Int.emod_add_mul_ediv (i - a) k
  exact ⟨-((i - a) / k), by linarith, by linarith⟩

theorem b2 (k1 : 1 ≤ k) (G : Ge S p n u) (h : Vd (Tt S p u) n k b) (a : ℤ) :
    pt S p u k b = (Finset.Ico a (a + (k : ℤ))).image (bl S p u b) := by
  have c : ∀ a A, A ∈ (Finset.Ico a (a + (k : ℤ))).image (bl S p u b) ↔ ∃ i, bl S p u b i = A := by
    intro a A
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, _, e⟩
      exact ⟨i, e⟩
    · rintro ⟨i, e⟩
      obtain ⟨q, q1, q2⟩ := wd k1 a i
      exact ⟨i + q * k, Finset.mem_Ico.2 ⟨q1, q2⟩, by rw [b1 G h, e]⟩
  ext A
  have := c 0 A
  rw [zero_add] at this
  rw [pt, this, c]

theorem mm {T : ℤ → Prop} {a c : ℤ} (h : ∃ t, T t ∧ a < t ∧ t ≤ c) : ∃ s t, T s ∧ T t ∧ a < s ∧
    s ≤ t ∧ t ≤ c ∧ ∀ r, T r → a < r → r ≤ c → s ≤ r ∧ r ≤ t := by
  classical
  have w : ∀ r, r ∈ (Finset.Ioc a c).filter T ↔ (a < r ∧ r ≤ c) ∧ T r := by
    intro r
    rw [Finset.mem_filter, Finset.mem_Ioc]
  obtain ⟨t, t1, t2, t3⟩ := h
  have e : ((Finset.Ioc a c).filter T).Nonempty := ⟨t, (w t).2 ⟨⟨t2, t3⟩, t1⟩⟩
  obtain ⟨s, s1, s2⟩ := Finset.exists_min_image _ id e
  obtain ⟨r, r1, r2⟩ := Finset.exists_max_image _ id e
  have s3 := (w s).1 s1
  have r3 := (w r).1 r1
  exact ⟨s, r, s3.2, r3.2, s3.1.1, s2 r r1, r3.1.2, fun x x1 x2 x3 =>
    ⟨s2 x ((w x).2 ⟨⟨x2, x3⟩, x1⟩), r2 x ((w x).2 ⟨⟨x2, x3⟩, x1⟩)⟩⟩

theorem b3 (n2 : 2 ≤ n) (G : Ge S p n u) (h : Vd (Tt S p u) n k b) {i j : ℤ} (a : i < j)
    (c : j < i + k) : ∃ f : E 2 →ₗ[ℝ] ℝ, (∀ x ∈ bl S p u b i, f (x - p) < 0) ∧
      ∀ x ∈ bl S p u b j, 0 < f (x - p) := by
  obtain ⟨s, t, s1, t1, s2, t2, t3, z⟩ := mm (h.e i)
  obtain ⟨s', t', s1', t1', s2', t2', t3', z'⟩ := mm (h.e j)
  have w := h.w i s t s1 t1 s2 t2 t3
  have w' := h.w j s' t' s1' t1' s2' t2' t3'
  have e1 : b (i + 1) ≤ b j := h.m.monotone (by omega)
  have e2 : b (j + 1) ≤ b (i + k) := h.m.monotone (by omega)
  rw [h.p] at e2
  refine ⟨fo u (max t (t' - n)), fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨r, r1, r2, r3, r4⟩ := bl_m.1 hx
    rw [← r4, add_sub_cancel_right]
    have := z r r1 r2 r3
    exact G.toGo.g n2 (by omega) (by omega)
  · obtain ⟨r, r1, r2, r3, r4⟩ := bl_m.1 hx
    rw [← r4, add_sub_cancel_right]
    have := z' r r1 r2 r3
    exact G.f n2 (by omega) (by omega)

theorem b4 (n2 : 2 ≤ n) (G : Ge S p n u) (h : Vd (Tt S p u) n k b) {i j : ℤ} (a : i < j)
    (c : j < i + k) {x : E 2} (hx : x ∈ bl S p u b i) (hy : x ∈ bl S p u b j) : False := by
  obtain ⟨f, f1, f2⟩ := b3 n2 G h a c
  exact lt_asymm (f1 x hx) (f2 x hy)

theorem b5 (h : Vd (Tt S p u) n k b) (i : ℤ) : (bl S p u b i).Nonempty := by
  obtain ⟨t, t1, t2, t3⟩ := h.e i
  exact ⟨_, bl_m.2 ⟨t, t1, t2, t3, rfl⟩⟩

theorem b6 (n2 : 2 ≤ n) (G : Ge S p n u) (h : Vd (Tt S p u) n k b) : Rd p (pt S p u k b) := by
  intro A hA B hB e
  obtain ⟨i, i1, rfl⟩ := Finset.mem_image.1 hA
  obtain ⟨j, j1, rfl⟩ := Finset.mem_image.1 hB
  rw [Finset.mem_Ico] at i1 j1
  rcases lt_trichotomy i j with l | l | l
  · obtain ⟨f, f1, f2⟩ := b3 n2 G h l (by omega)
    refine ⟨-f, fun x hx => ?_, fun x hx => ?_⟩
    · have := f1 x hx
      rw [LinearMap.neg_apply]
      linarith
    · have := f2 x hx
      rw [LinearMap.neg_apply]
      linarith
  · exact absurd (by rw [l]) e
  · obtain ⟨f, f1, f2⟩ := b3 n2 G h l (by omega)
    exact ⟨f, f2, f1⟩

theorem rs {P : Finset (Finset (E 2))} (r : Rd p P) : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Sp A B := by
  intro A a B b n
  obtain ⟨f, f1, f2⟩ := r A a B b n
  refine (show Sp B A from ⟨f, f p, fun x hx => ?_, fun x hx => ?_⟩).symm
  · have := f2 x hx
    rw [map_sub] at this
    linarith
  · have := f1 x hx
    rw [map_sub] at this
    linarith

theorem b7 (n2 : 2 ≤ n) (G : Ge S p n u) (h : Vd (Tt S p u) n k b) {x : E 2}
    (hx : x ∈ S) : ∃ i : ℤ, 0 ≤ i ∧ i < k ∧ x ∈ bl S p u b i := by
  obtain ⟨t, ht⟩ := G.x x hx
  obtain ⟨q, q1, q2⟩ := sh (by omega : 1 ≤ n) t (b 0)
  have e : u (t + q * (2 * n)) + p = x := by rw [G.q, ht, sub_add_cancel]
  have a := h.p 0
  rw [zero_add] at a
  have c : ∀ m : ℕ, t + q * (2 * n) ≤ b m → ∃ i : ℤ, 0 ≤ i ∧ i < m ∧ x ∈ bl S p u b i := by
    intro m
    induction m with
    | zero =>
      intro z
      rw [Nat.cast_zero] at z
      omega
    | succ m ih =>
      intro z
      by_cases y : t + q * (2 * n) ≤ b m
      · obtain ⟨i, i1, i2, i3⟩ := ih y
        exact ⟨i, i1, by push_cast; omega, i3⟩
      · refine ⟨m, by omega, by push_cast; omega, bl_m.2 ⟨_, ?_, not_le.1 y, ?_, e⟩⟩
        · rw [Tt, e]
          exact hx
        · exact_mod_cast z
  exact c k (by omega)

theorem b8 (n2 : 2 ≤ n) (G : Ge S p n u) (h : Vd (Tt S p u) n k b) :
    Cf S k (pt S p u k b) := by
  refine ⟨fun A hA => ?_, fun A a B b n => (rs (b6 n2 G h) A a B b n).dj, ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hA
    exact b5 h i
  · ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨A, hA, y⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨t, t1, _, _, t4⟩ := bl_m.1 y
      rw [← t4]
      exact t1
    · intro hx
      obtain ⟨i, i1, i2, i3⟩ := b7 n2 G h hx
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨i1, i2⟩), i3⟩
  · rw [pt, Finset.card_image_of_injOn, Int.card_Ico]
    · omega
    · intro i i1 j j1 e
      rw [Finset.coe_Ico, Set.mem_Ico] at i1 j1
      obtain ⟨x, hx⟩ := b5 h i
      have e' : bl S p u b i = bl S p u b j := e
      rcases lt_trichotomy i j with l | l | l
      · exact (b4 n2 G h l (by omega) hx (by rw [← e']; exact hx)).elim
      · exact l
      · exact (b4 n2 G h l (by omega) (by rw [← e']; exact hx) hx).elim

end

end PG.Pl
