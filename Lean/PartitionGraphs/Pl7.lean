import PartitionGraphs.Pl5

namespace PG.Pl

noncomputable section

variable {S : Finset (E 2)} {p : E 2} {u : ℤ → E 2} {n : ℤ} {k : ℕ} {P : Finset (Finset (E 2))}

theorem ui (n2 : 2 ≤ n) (G : Go n u) {s t : ℤ} (e : u s = u t) : ∃ q : ℤ, t = s + q * (2 * n) := by
  obtain ⟨q, q1, q2⟩ := sh (by omega : 1 ≤ n) t s
  have e' := e.trans (G.q t q).symm
  refine ⟨1 - q, ?_⟩
  rcases eq_or_lt_of_le q2 with z | z
  · linarith
  · exfalso
    by_cases y : t + q * (2 * n) ≤ s + n
    · have a := G.f n2 q1 y
      have b := G.g n2 (show s - n < s by omega) le_rfl
      rw [e'] at b
      exact lt_asymm a b
    · have a := G.f n2 (show t + q * (2 * n) - n < t + q * (2 * n) by omega) (by omega)
      have b := G.g n2 (show t + q * (2 * n) - n - n < s by omega) (by omega)
      rw [e'] at b
      exact lt_asymm a b

theorem c1 (G : Ge S p n u) (r : Rd p P) {A B : Finset (E 2)} (a : A ∈ P) (b : B ∈ P)
    {i j l : ℤ} (x : i < j) (y : j < l) (z : l < i + n) (hi : u i + p ∈ A) (hj : u j + p ∈ B)
    (hl : u l + p ∈ A) : A = B := by
  by_contra c
  obtain ⟨f, f1, f2⟩ := r A a B b c
  have a1 := f1 _ hi
  have a2 := f1 _ hl
  have a3 := f2 _ hj
  rw [add_sub_cancel_right] at a1 a2 a3
  exact lt_asymm a3 (G.c x y z f a1 a2)

theorem c2 (n2 : 2 ≤ n) (G : Ge S p n u) {A : Finset (E 2)} (hA : A ⊆ S) (n0 : A.Nonempty)
    (f : E 2 →ₗ[ℝ] ℝ) (hf : ∀ x ∈ A, 0 < f (x - p)) : ∃ s, 0 ≤ s ∧ s < 2 * n ∧ u s + p ∈ A ∧
      ∀ x ∈ A, ∃ t, s ≤ t ∧ t < s + n ∧ u t + p = x := by
  classical
  have w : ∀ x ∈ A, ∃ t, u t + p = x := by
    intro x hx
    obtain ⟨t, ht⟩ := G.x x (hA hx)
    exact ⟨t, by rw [ht, sub_add_cancel]⟩
  obtain ⟨x0, h0⟩ := n0
  obtain ⟨t0, ht0⟩ := w x0 h0
  have m : ∀ t, t ∈ (Finset.Ioo (t0 - n) (t0 + n)).filter (fun t => u t + p ∈ A) ↔
      (t0 - n < t ∧ t < t0 + n) ∧ u t + p ∈ A := by
    intro t
    rw [Finset.mem_filter, Finset.mem_Ioo]
  have m0 := (m t0).2 ⟨⟨by omega, by omega⟩, by rw [ht0]; exact h0⟩
  obtain ⟨s, s1, s2⟩ := Finset.exists_min_image _ id ⟨t0, m0⟩
  have s3 := (m s).1 s1
  have s4 : s ≤ t0 := s2 _ m0
  have g : ∀ t, u t + p ∈ A → 0 < f (u t) := by
    intro t ht
    have := hf _ ht
    rwa [add_sub_cancel_right] at this
  have k : ∀ x ∈ A, ∃ t, s ≤ t ∧ t < s + n ∧ u t + p = x := by
    intro x hx
    obtain ⟨t', ht'⟩ := w x hx
    obtain ⟨q, q1, q2⟩ := sh (by omega : 1 ≤ n) t' (t0 - n)
    have e : u (t' + q * (2 * n)) + p = x := by rw [G.q, ht']
    set t := t' + q * (2 * n)
    have t1 : t ≠ t0 + n := by
      intro z
      have a := hA hx
      rw [← e, z, G.t, ht0] at a
      exact a (hA h0)
    have t2 : s ≤ t := s2 t ((m t).2 ⟨⟨q1, by omega⟩, by rw [e]; exact hx⟩)
    refine ⟨t, t2, ?_, e⟩
    by_contra z
    rcases eq_or_lt_of_le (not_lt.1 z) with z | z
    · have a := hA hx
      rw [← e, ← z, G.t] at a
      exact a (hA s3.2)
    · have a := G.c (show t0 < s + n by omega) z (by omega) f (g t0 (by rw [ht0]; exact h0))
        (g t (by rw [e]; exact hx))
      have b := g s s3.2
      rw [G.o, map_neg] at a
      linarith
  obtain ⟨q, q1, q2⟩ := sh (by omega : 1 ≤ n) s (-1)
  refine ⟨s + q * (2 * n), by omega, by omega, by rw [G.q]; exact s3.2, fun x hx => ?_⟩
  obtain ⟨t, t1, t2, t3⟩ := k x hx
  exact ⟨t + q * (2 * n), by omega, by omega, by rw [G.q]; exact t3⟩

theorem c3 (n2 : 2 ≤ n) (k2 : 2 ≤ k) (G : Ge S p n u) (h : Cf S k P) (r : Rd p P) :
    ∃ (s : ℤ → ℤ) (e : ℤ → Finset (E 2)), (∀ i, s (i + k) = s i + 2 * n) ∧ StrictMono s ∧
      (∀ i, e i ∈ P) ∧ (∀ i : ℤ, 0 ≤ i → i < k → 0 ≤ s i ∧ s i < 2 * n) ∧ (∀ i, u (s i) + p ∈ e i) ∧
      (∀ i, ∀ x ∈ e i, ∃ t, s i ≤ t ∧ t < s i + n ∧ u t + p = x) ∧
      (∀ i j : ℤ, 0 ≤ i → i < k → 0 ≤ j → j < k → e i = e j → i = j) ∧
      ∀ t, ∀ A ∈ P, u t + p ∈ A → ∃ l, e l = A ∧ s l ≤ t ∧ t < s l + n := by
  have a : ∀ A : Finset (E 2), ∃ s : ℤ, A ∈ P → 0 ≤ s ∧ s < 2 * n ∧ u s + p ∈ A ∧
      ∀ x ∈ A, ∃ t, s ≤ t ∧ t < s + n ∧ u t + p = x := by
    intro A
    by_cases hA : A ∈ P
    · obtain ⟨B, hB, e⟩ := Finset.exists_mem_ne (by rw [h.d]; omega : 1 < P.card) A
      obtain ⟨f, f1, _⟩ := r A hA B hB e.symm
      obtain ⟨s, hs⟩ := c2 n2 G (cf_s h hA) (h.a A hA) f f1
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun z => absurd z hA⟩
  choose g hg using a
  obtain ⟨e, e1, e2, e3⟩ := en (Finset.card_pos.1 (by rw [h.d]; omega) : P.Nonempty)
    (fun A => (g A : ℝ)) (by
      intro A hA B hB z
      have z' : g A = g B := by exact_mod_cast z
      exact cf_q h hA hB (hg A hA).2.2.1 (by rw [z']; exact (hg B hB).2.2.1))
  rw [h.d] at e1 e2 e3
  have m : ∀ i : ℤ, 0 ≤ i % k ∧ i % k < k := fun i =>
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have m1 : ∀ i j : ℤ, 0 ≤ i → i < j → j < k → g (e i) < g (e j) := by
    intro i j x y z
    exact_mod_cast e2 i j x y z
  have m2 : ∀ i, e (i % k) ∈ P := fun i => e1 _ (m i).1 (m i).2
  have m3 : ∀ i j : ℤ, 0 ≤ i → i < k → 0 ≤ j → j < k → e i = e j → i = j := by
    intro i j i0 i1 j0 j1 z
    rcases lt_trichotomy i j with l | l | l
    · have := m1 i j i0 l j1
      rw [z] at this
      omega
    · exact l
    · have := m1 j i j0 l i1
      rw [z] at this
      omega
  have k1 : (1 : ℤ) ≤ k := by omega
  have m4 : ∀ i q : ℤ, (i + q * k) % k = i % k ∧ (i + q * k) / k = i / k + q := fun i q =>
    ⟨Int.add_mul_emod_self_right _ _ _, Int.add_mul_ediv_right _ _ (by omega)⟩
  refine ⟨fun i => g (e (i % k)) + i / k * (2 * n), fun i => e (i % k), fun i => ?_, ?_, m2,
    fun i i0 i1 => ?_, fun i => ?_, fun i x hx => ?_, fun i j i0 i1 j0 j1 z => ?_, fun t A hA ht => ?_⟩
  · have := m4 i 1
    rw [one_mul] at this
    simp only [this.1, this.2]
    ring
  · refine strictMono_int_of_lt_succ fun i => ?_
    show g (e (i % k)) + i / k * (2 * n) < g (e ((i + 1) % k)) + (i + 1) / k * (2 * n)
    have i2 := Int.emod_add_mul_ediv i k
    by_cases z : i % k + 1 < k
    · have z1 : (i + 1) % k = i % k + 1 ∧ (i + 1) / k = i / k := by
        have := m4 (i % k + 1) (i / k)
        rw [show i % k + 1 + i / k * k = i + 1 by linarith] at this
        rw [this.1, this.2, Int.emod_eq_of_lt (by have := (m i).1; omega) z,
          Int.ediv_eq_zero_of_lt (by have := (m i).1; omega) z, zero_add]
        exact ⟨rfl, rfl⟩
      rw [z1.1, z1.2]
      have := m1 (i % k) (i % k + 1) (m i).1 (by omega) z
      omega
    · have z1 : (i + 1) / k = i / k + 1 := by
        have := (m i).2
        have a := m4 0 (i / k + 1)
        rw [show 0 + (i / k + 1) * k = i + 1 by
          have : i % k + 1 = k := by omega
          linarith] at a
        rw [a.2, Int.zero_ediv, zero_add]
      rw [z1]
      have a1 := (hg _ (m2 i)).2.1
      have a2 := (hg _ (m2 (i + 1))).1
      have a3 : (i / k + 1) * (2 * n) = i / k * (2 * n) + 2 * n := by ring
      omega
  · show 0 ≤ g (e (i % k)) + i / k * (2 * n) ∧ g (e (i % k)) + i / k * (2 * n) < 2 * n
    have a1 := hg _ (m2 i)
    rw [Int.ediv_eq_zero_of_lt i0 i1, zero_mul, add_zero]
    exact ⟨a1.1, a1.2.1⟩
  · show u (g (e (i % k)) + i / k * (2 * n)) + p ∈ e (i % k)
    rw [G.q]
    exact (hg _ (m2 i)).2.2.1
  · obtain ⟨t, t1, t2, t3⟩ := (hg _ (m2 i)).2.2.2 x hx
    exact ⟨t + i / k * (2 * n), by show g (e (i % k)) + i / k * (2 * n) ≤ _; omega,
      by show _ < g (e (i % k)) + i / k * (2 * n) + n; omega, by rw [G.q]; exact t3⟩
  · have z' : e (i % k) = e (j % k) := z
    rw [Int.emod_eq_of_lt i0 i1, Int.emod_eq_of_lt j0 j1] at z'
    exact m3 i j i0 i1 j0 j1 z'
  · obtain ⟨i, i0, i1, i2⟩ := e3 A hA
    obtain ⟨t', t1, t2, t3⟩ := (hg A hA).2.2.2 _ ht
    obtain ⟨q, hq⟩ := ui n2 G.toGo (add_right_cancel t3)
    have a := m4 i q
    rw [Int.emod_eq_of_lt i0 i1, Int.ediv_eq_zero_of_lt i0 i1, zero_add] at a
    refine ⟨i + q * k, ?_, ?_, ?_⟩
    · show e ((i + q * k) % k) = A
      rw [a.1, i2]
    · show g (e ((i + q * k) % k)) + (i + q * k) / k * (2 * n) ≤ t
      rw [a.1, a.2, i2]
      omega
    · show t < g (e ((i + q * k) % k)) + (i + q * k) / k * (2 * n) + n
      rw [a.1, a.2, i2]
      omega

theorem c4 (n2 : 2 ≤ n) (k2 : 2 ≤ k) (G : Ge S p n u) (h : Cf S k P) (r : Rd p P) :
    ∃ b, Vd (Tt S p u) n k b ∧ Al (Tt S p u) n b ∧ pt S p u k b = P := by
  obtain ⟨s, e, s1, s2, e1, s3, s4, s5, e2, s6⟩ := c3 n2 k2 G h r
  have K : ∀ i t, Tt S p u t → s i ≤ t → t < s (i + 1) → u t + p ∈ e i ∧ t < s i + n := by
    intro i t t1 t2 t3
    obtain ⟨A, hA, hx⟩ := cf_x h t1
    obtain ⟨l, l1, l2, l3⟩ := s6 t A hA hx
    have l4 : l < i + 1 := s2.lt_iff_lt.1 (by omega)
    rcases eq_or_lt_of_le (Int.lt_add_one_iff.1 l4) with l5 | l5
    · rw [← l5, l1]
      exact ⟨hx, l3⟩
    · have l6 := s2 l5
      refine ⟨?_, by omega⟩
      rcases eq_or_lt_of_le t2 with t4 | t4
      · rw [← t4]
        exact s4 i
      · have := c1 G r hA (e1 i) l6 t4 l3 (by rw [← l1]; exact s4 l) (s4 i) hx
        rw [← this]
        exact hx
  have V : Vd (Tt S p u) n k fun i => s i - 1 := by
    refine ⟨fun i => ?_, fun i a t a1 t1 x y z => ?_, fun i => ⟨s i, ?_, ?_, ?_⟩⟩
    · show s (i + k) - 1 = s i - 1 + 2 * n
      rw [s1]
      ring
    · have := K i t t1 (by omega) (by omega)
      omega
    · exact cf_s h (e1 i) (s4 i)
    · show s i - 1 < s i
      omega
    · show s i ≤ s (i + 1) - 1
      have := s2 (show i < i + 1 by omega)
      omega
  refine ⟨_, V, ?_, ?_⟩
  · rcases G.g with g | g
    · exact Or.inl g
    · refine Or.inr ⟨g, ?_⟩
      show s 0 - 1 = -1
      obtain ⟨A, hA, hx⟩ := cf_x h (g 0 le_rfl (by omega))
      obtain ⟨l, _, l2, l3⟩ := s6 0 A hA hx
      have l4 : s l = 0 := by
        by_contra z
        have a := g (s l + n) (by omega) (by omega)
        rw [G.t] at a
        exact a (cf_s h (e1 l) (s4 l))
      have a1 := s3 0 le_rfl (by omega)
      have a2 : l ≤ 0 := s2.le_iff_le.1 (by omega)
      have a3 : 0 ≤ l := by
        by_contra z
        have b1 := s2.monotone (show l + k ≤ (k : ℤ) - 1 by omega)
        have b2 := s3 (k - 1) (by omega) (by omega)
        rw [s1] at b1
        omega
      have a4 : l = 0 := by omega
      rw [a4] at l4
      rw [l4]
      rfl
  · have q : ∀ i x, x ∈ bl S p u (fun i => s i - 1) i → x ∈ e i := by
      intro i x hx
      obtain ⟨t, t1, t2, t3, t4⟩ := bl_m.1 hx
      have := K i t t1 (by omega) (by omega)
      rw [← t4]
      exact this.1
    have q' : ∀ i : ℤ, 0 ≤ i → i < k → bl S p u (fun i => s i - 1) i = e i := by
      intro i i0 i1
      ext x
      refine ⟨q i x, fun hx => ?_⟩
      obtain ⟨j, j0, j1, hj⟩ := b7 n2 G V (cf_s h (e1 i) hx)
      have := e2 i j i0 i1 j0 j1 (cf_q h (e1 i) (e1 j) hx (q j x hj))
      rw [this]
      exact hj
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro A hA
      obtain ⟨i, i1, rfl⟩ := Finset.mem_image.1 hA
      rw [Finset.mem_Ico] at i1
      rw [q' i i1.1 i1.2]
      exact e1 i
    · rw [h.d, (b8 n2 G V).d]

end

end PG.Pl
