import PartitionGraphs.Pl6
import PartitionGraphs.Pl7

namespace PG.Pl

noncomputable section

variable {S : Finset (E 2)} {p : E 2} {u : ℤ → E 2} {n : ℤ} {k : ℕ} {P : Finset (Finset (E 2))}

def Qr (p : E 2) (A B : Finset (E 2)) : Prop :=
  ∃ f : E 2 →ₗ[ℝ] ℝ, (∀ x ∈ A, 0 < f (x - p)) ∧ ∀ x ∈ B, f (x - p) < 0

theorem Qr.s {A B : Finset (E 2)} (h : Qr p A B) : Qr p B A := by
  obtain ⟨f, f1, f2⟩ := h
  refine ⟨-f, fun x hx => ?_, fun x hx => ?_⟩
  · have := f2 x hx
    rw [LinearMap.neg_apply]
    linarith
  · have := f1 x hx
    rw [LinearMap.neg_apply]
    linarith

theorem Qr.m {A B A' B' : Finset (E 2)} (h : Qr p A B) (a : A' ⊆ A) (b : B' ⊆ B) : Qr p A' B' := by
  obtain ⟨f, f1, f2⟩ := h
  exact ⟨f, fun x hx => f1 x (a hx), fun x hx => f2 x (b hx)⟩

theorem c5 (n2 : 2 ≤ n) (G : Ge S p n u) (h : Cf S k P) (r : Rd p P) {A : Finset (E 2)}
    (hA : A ∈ P) (c : 1 < A.card) (f : E 2 →ₗ[ℝ] ℝ) (hf : ∀ x ∈ A, 0 < f (x - p)) :
    ∃ P', Cf S (k + 1) P' ∧ Rd p P' := by
  obtain ⟨s, _, _, s1, s2⟩ := c2 n2 G (cf_s h hA) (h.a A hA) f hf
  obtain ⟨x, hx⟩ : ∃ x, x = u s + p := ⟨_, rfl⟩
  rw [← hx] at s1
  have w : Qr p (A.erase x) {x} := by
    refine ⟨fo u s, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨y1, y2⟩ := Finset.mem_erase.1 hy
      obtain ⟨t, t1, t2, t3⟩ := s2 y y2
      rw [← t3, add_sub_cancel_right]
      refine G.f n2 (lt_of_le_of_ne t1 fun z => y1 ?_) (by omega)
      rw [← t3, ← z, hx]
    · rw [Finset.mem_singleton.1 hy, hx, add_sub_cancel_right]
      exact G.toGo.g n2 (by omega) le_rfl
  have n1 : (A.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem s1]
    omega
  have q1 : ∀ C ∈ P.erase A, Qr p (A.erase x) C := fun C hC =>
    Qr.m (r A hA C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC).symm)
      (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have q2 : ∀ C ∈ P.erase A, Qr p {x} C := fun C hC =>
    Qr.m (r A hA C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC).symm)
      (Finset.singleton_subset_iff.2 s1) (Finset.Subset.refl _)
  have R : Rd p (insert {x} (insert (A.erase x) (P.erase A))) := by
    intro B hB C hC e
    rw [Finset.mem_insert, Finset.mem_insert] at hB hC
    rcases hB with rfl | rfl | hB <;> rcases hC with rfl | rfl | hC
    · exact absurd rfl e
    · exact w.s
    · exact q2 C hC
    · exact w
    · exact absurd rfl e
    · exact q1 C hC
    · exact (q2 B hB).s
    · exact (q1 B hB).s
    · exact r B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC) e
  refine ⟨_, ⟨?_, fun B b C c n => (rs R B b C c n).dj, ?_, ?_⟩, R⟩
  · intro B hB
    rw [Finset.mem_insert, Finset.mem_insert] at hB
    rcases hB with rfl | rfl | hB
    · exact Finset.singleton_nonempty x
    · exact n1
    · exact h.a B (Finset.mem_of_mem_erase hB)
  · have e : P.biUnion id = S := h.c
    rw [← Finset.insert_erase hA, Finset.biUnion_insert] at e
    rw [Finset.biUnion_insert, Finset.biUnion_insert, ← Finset.union_assoc, ← e]
    congr 1
    show {x} ∪ A.erase x = A
    rw [← Finset.insert_eq, Finset.insert_erase s1]
  · have a1 : A.erase x ∉ P.erase A := by
      intro z
      obtain ⟨y, hy⟩ := n1
      exact Finset.ne_of_mem_erase z (cf_q h (Finset.mem_of_mem_erase z) hA hy
        (Finset.mem_of_mem_erase hy))
    have a2 : {x} ∉ insert (A.erase x) (P.erase A) := by
      intro z
      rcases Finset.mem_insert.1 z with z | z
      · have := Finset.mem_singleton_self x
        rw [z] at this
        exact Finset.notMem_erase x A this
      · exact Finset.ne_of_mem_erase z (cf_q h (Finset.mem_of_mem_erase z) hA
          (Finset.mem_singleton_self x) s1)
    rw [Finset.card_insert_of_notMem a2, Finset.card_insert_of_notMem a1,
      Finset.card_erase_of_mem hA, h.d]
    have := h.d
    have := Finset.card_pos.2 ⟨A, hA⟩
    omega

theorem c6 (n2 : 2 ≤ n) (G : Ge S p n u) (s : 2 ≤ S.card) : ∃ P, Cf S 2 P ∧ Rd p P := by
  have n0 : S.Nonempty := Finset.card_pos.1 (by omega)
  by_cases c : ∃ f : E 2 →ₗ[ℝ] ℝ, ∀ x ∈ S, 0 < f (x - p)
  · obtain ⟨f, hf⟩ := c
    refine c5 (k := 1) n2 G (one S n0) ?_ (Finset.mem_singleton_self S) s f hf
    intro A hA B hB e
    exact absurd ((Finset.mem_singleton.1 hA).trans (Finset.mem_singleton.1 hB).symm) e
  · have z : ∀ x ∈ S, fo u 0 (x - p) ≠ 0 := by
      intro x hx
      obtain ⟨t, ht⟩ := G.x x hx
      obtain ⟨q, q1, q2⟩ := sh (by omega : 1 ≤ n) t (-n)
      rw [← ht, ← G.q t q]
      by_cases y : t + q * (2 * n) ≤ 0
      · exact (G.toGo.g n2 (by omega) y).ne
      · exact (G.f n2 (by omega) (by omega)).ne'
    have w : Qr p (S.filter fun x => 0 < fo u 0 (x - p)) (S.filter fun x => fo u 0 (x - p) < 0) :=
      ⟨fo u 0, fun x hx => (Finset.mem_filter.1 hx).2, fun x hx => (Finset.mem_filter.1 hx).2⟩
    have a1 : (S.filter fun x => 0 < fo u 0 (x - p)).Nonempty := by
      by_contra y
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at y
      refine c ⟨-fo u 0, fun x hx => ?_⟩
      rw [LinearMap.neg_apply]
      have := lt_of_le_of_ne (not_lt.1 (y hx)) (z x hx)
      linarith
    have a2 : (S.filter fun x => fo u 0 (x - p) < 0).Nonempty := by
      by_contra y
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at y
      exact c ⟨fo u 0, fun x hx => lt_of_le_of_ne (not_lt.1 (y hx)) (z x hx).symm⟩
    have R : Rd p {S.filter fun x => 0 < fo u 0 (x - p), S.filter fun x => fo u 0 (x - p) < 0} := by
      intro B hB C hC e
      rw [Finset.mem_insert, Finset.mem_singleton] at hB hC
      rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
      · exact absurd rfl e
      · exact w
      · exact w.s
      · exact absurd rfl e
    refine ⟨_, ⟨?_, fun B b C c n => (rs R B b C c n).dj, ?_, ?_⟩, R⟩
    · intro B hB
      rw [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact a1
      · exact a2
    · rw [Finset.biUnion_insert, Finset.singleton_biUnion]
      ext x
      simp only [id, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (y | y)
        · exact y.1
        · exact y.1
      · intro hx
        rcases lt_or_gt_of_ne (z x hx) with y | y
        · exact Or.inr ⟨hx, y⟩
        · exact Or.inl ⟨hx, y⟩
    · refine Finset.card_pair fun e => ?_
      obtain ⟨x, hx⟩ := a1
      have h1 := (Finset.mem_filter.1 hx).2
      rw [e] at hx
      exact lt_asymm h1 (Finset.mem_filter.1 hx).2

theorem c7 (n2 : 2 ≤ n) (G : Ge S p n u) (k2 : 2 ≤ k) (s : k ≤ S.card) :
    ∃ P, Cf S k P ∧ Rd p P := by
  induction k, k2 using Nat.le_induction with
  | base => exact c6 n2 G s
  | succ k k2 ih =>
    obtain ⟨P, h, r⟩ := ih (by omega)
    have w : ∃ A ∈ P, 1 < A.card := by
      by_contra z
      push Not at z
      have a := Finset.card_biUnion_le (s := P) (t := id)
      have b : ∑ A ∈ P, (id A).card ≤ ∑ _A ∈ P, 1 := Finset.sum_le_sum fun A hA => z A hA
      rw [h.c] at a
      rw [Finset.sum_const, h.d, smul_eq_mul, mul_one] at b
      omega
    obtain ⟨A, hA, c⟩ := w
    obtain ⟨B, hB, e⟩ := Finset.exists_mem_ne (by rw [h.d]; omega : 1 < P.card) A
    obtain ⟨f, f1, _⟩ := r A hA B hB e.symm
    exact c5 n2 G h r hA c f f1

theorem ne8 (g : Gn S p) (k2 : 2 ≤ k) (s : k ≤ S.card) : ∃ P, Cf S k P ∧ Rd p P := by
  obtain ⟨u, G⟩ := ge g (by omega)
  exact c7 (by omega) G k2 s

theorem rp8 (g : Gn S p) (k2 : 2 ≤ k) (s : k < S.card) {Q : Finset (Finset (E 2))}
    (h : Cf S k P) (h' : Cf S k Q) (r : Rd p P) (r' : Rd p Q) : Rp S k p P Q := by
  obtain ⟨u, G⟩ := ge g (by omega)
  have n2 : (2 : ℤ) ≤ S.card := by omega
  obtain ⟨b, b1, b2, b3⟩ := c4 n2 k2 G h r
  obtain ⟨c, c1, c2, c3⟩ := c4 n2 k2 G h' r'
  rw [← b3, ← c3]
  exact rx n2 k2 G s b1 c1 b2 c2

theorem eq8 (s : k = S.card) (h : Cf S k P) : P = S.image fun x => {x} := by
  have w : ∀ A ∈ P, A.card = 1 := by
    have pd : ((P : Finset (Finset (E 2))) : Set (Finset (E 2))).PairwiseDisjoint id := by
      intro A a B b n
      show Disjoint A B
      exact Finset.disjoint_left.2 fun x x1 x2 =>
        n (cf_q h (Finset.mem_coe.1 a) (Finset.mem_coe.1 b) x1 x2)
    have a := Finset.card_biUnion pd
    rw [h.c, ← s, ← h.d, Finset.card_eq_sum_ones] at a
    have b := (Finset.sum_eq_sum_iff_of_le (s := P) (f := fun _ => 1) (g := fun A => (id A).card)
      fun A hA => Finset.card_pos.2 (h.a A hA)).1 a
    exact fun A hA => (b A hA).symm
  ext A
  rw [Finset.mem_image]
  constructor
  · intro hA
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (w A hA)
    exact ⟨x, cf_s h hA (by rw [hx]; exact Finset.mem_singleton_self x), hx.symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨B, hB, y⟩ := cf_x h hx
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (w B hB)
    rw [hz, Finset.mem_singleton] at y
    rw [y, ← hz]
    exact hB

theorem cn8 (S : Finset (E 2)) (p : E 2) (k : ℕ) (k2 : 2 ≤ k) (s : k ≤ S.card) (g : Gn S p) :
    (Gp S k p).Connected := by
  obtain ⟨P0, h0, r0⟩ := ne8 g k2 s
  have : Nonempty {P : Vx S k | Rd p P.1} := ⟨⟨⟨P0, h0⟩, r0⟩⟩
  refine ⟨?_⟩
  rintro ⟨⟨P, h⟩, r⟩ ⟨⟨Q, h'⟩, r'⟩
  have a : Rp S k p P Q := by
    rcases eq_or_lt_of_le s with s | s
    · have e : P = Q := (eq8 s h).trans (eq8 s h').symm
      subst e
      exact rp_r h r
    · exact rp8 g k2 s h h' r r'
  obtain ⟨_, _, _, _, w⟩ := a
  exact w

end

end PG.Pl

namespace PG

theorem p84 : P84 := fun k k2 S p s g => Pl.cn8 S p k k2 s.le g

end PG
