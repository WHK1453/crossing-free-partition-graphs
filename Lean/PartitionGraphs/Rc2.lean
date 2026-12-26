import PartitionGraphs.Rc1

open Topology Filter

namespace PG.Rc

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Ry (c : V) (A B : Finset V) : Prop :=
  ∃ (u : V) (h : V →ₗ[ℝ] ℝ) (r r' : ℝ), h u = 1 ∧ r < r' ∧
    (∀ x ∈ A, x - c = h (x - c) • u ∧ h (x - c) ≤ r) ∧
    ∀ x ∈ B, x - c = h (x - c) • u ∧ r' ≤ h (x - c)

def N2 (c : V) (A B : Finset V) : Prop := N1 c A B ∨ Ry c A B ∨ Ry c B A

theorem ryz {c : V} {A B : Finset V} (h : Ry c A B) : Sp A B := by
  obtain ⟨u, h, r, r', _, l, a, b⟩ := h
  refine ⟨h, (r + r') / 2 + h c, fun x hx => ?_, fun x hx => ?_⟩
  · have t := (a x hx).2
    rw [map_sub] at t
    linarith
  · have t := (b x hx).2
    rw [map_sub] at t
    linarith

theorem n2s {c : V} {A B : Finset V} (h : N2 c A B) : N2 c B A := by
  rcases h with h | h | h
  · exact Or.inl (n1s h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem n2m {c : V} {A B C : Finset V} (h : N2 c A B) (s : C ⊆ A) : N2 c C B := by
  rcases h with h | h | h
  · exact Or.inl (n1m h s)
  · obtain ⟨u, h, r, r', e, l, a, b⟩ := h
    exact Or.inr (Or.inl ⟨u, h, r, r', e, l, fun x hx => a x (s hx), b⟩)
  · obtain ⟨u, h, r, r', e, l, a, b⟩ := h
    exact Or.inr (Or.inr ⟨u, h, r, r', e, l, a, fun x hx => b x (s hx)⟩)

theorem n2z {c : V} {A B : Finset V} (h : N2 c A B) : Sp A B := by
  rcases h with h | h | h
  · exact n1z h
  · exact ryz h
  · exact (ryz h).symm

theorem ryn {S : Finset V} {c p : V} {A B : Finset V} (g : Gn S p) (sa : A ⊆ S) (sb : B ⊆ S)
    (na : A.Nonempty) (nb : B.Nonempty) (h : Ry c A B) : N1 p A B := by
  obtain ⟨u, h, r, r', e, l, a, b⟩ := h
  have u0 : u ≠ 0 := by
    intro q
    rw [q, map_zero] at e
    exact zero_ne_one e
  obtain ⟨x, hx⟩ := na
  obtain ⟨y, hy⟩ := nb
  obtain ⟨x1, x2⟩ := a x hx
  obtain ⟨y1, y2⟩ := b y hy
  have n : x ≠ y := by
    intro q
    rw [q] at x2
    linarith
  have k : ∀ s : ℝ, p - c ≠ s • u := by
    intro s q
    have x3 : x - p = (h (x - c) - s) • u := by
      rw [sub_smul, ← x1, ← q]
      abel
    have y3 : y - p = (h (y - c) - s) • u := by
      rw [sub_smul, ← y1, ← q]
      abel
    by_cases z : h (x - c) - s = 0
    · apply gl g (sb hy) (sa hx) n.symm 0
      rw [x3, z, zero_smul, zero_smul]
    · apply gl g (sa hx) (sb hy) n ((h (y - c) - s) * (h (x - c) - s)⁻¹)
      rw [x3, y3, smul_smul, mul_assoc, inv_mul_cancel₀ z, mul_one]
  obtain ⟨f, f1, f2⟩ := l2 u0 k (-1) (-((r + r') / 2))
  have f3 : ∀ z : V, z - c = h (z - c) • u → f (z - p) = -h (z - c) + (r + r') / 2 := by
    intro z hz
    have w : z - p = h (z - c) • u - (p - c) := by
      rw [← hz]
      abel
    rw [w, map_sub, map_smul, f1, f2, smul_eq_mul]
    ring
  refine ⟨f, fun z hz => ?_, fun z hz => ?_⟩
  · rw [f3 z (a z hz).1]
    linarith [(a z hz).2]
  · rw [f3 z (b z hz).1]
    linarith [(b z hz).2]

variable [DecidableEq V]

theorem n2d {c : V} {A : Finset V} (h : c ∉ A) (l : 1 < A.card) :
    ∃ B C : Finset V, B.Nonempty ∧ C.Nonempty ∧ B ∪ C = A ∧ N2 c B C := by
  by_cases q : ∀ x ∈ A, ∀ y ∈ A, ∃ s : ℝ, 0 < s ∧ y - c = s • (x - c)
  · obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    have x0 : x - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [← e]; exact hx)
    obtain ⟨j, hj⟩ := l1 x0
    have w : ∀ y ∈ A, y - c = j (y - c) • (x - c) := by
      intro y hy
      obtain ⟨s, _, e⟩ := q x hx y hy
      have e' : j (y - c) = s := by rw [e, map_smul, hj, smul_eq_mul, mul_one]
      rw [e']
      exact e
    obtain ⟨y, hy, m⟩ := Finset.exists_min_image A (fun z => j (z - c)) ⟨x, hx⟩
    have ne : (A.erase y).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hy]
      omega)
    obtain ⟨z, hz, m'⟩ := Finset.exists_min_image (A.erase y) (fun z => j (z - c)) ne
    have zA := Finset.mem_of_mem_erase hz
    refine ⟨{y}, A.erase y, Finset.singleton_nonempty y, ne, ?_, Or.inr (Or.inl
      ⟨x - c, j, j (y - c), j (z - c), hj, ?_, ?_, ?_⟩)⟩
    · rw [← Finset.insert_eq, Finset.insert_erase hy]
    · refine lt_of_le_of_ne (m z zA) fun e => Finset.ne_of_mem_erase hz ?_
      have t := w z zA
      rw [← e, ← w y hy] at t
      exact sub_left_injective t
    · intro t ht
      rw [Finset.mem_singleton.1 ht]
      exact ⟨w y hy, le_rfl⟩
    · intro t ht
      exact ⟨w t (Finset.mem_of_mem_erase ht), m' t ht⟩
  · push Not at q
    obtain ⟨x, hx, y, hy, n⟩ := q
    obtain ⟨B, C, a, b, e, r⟩ := n1d h hx hy n
    exact ⟨B, C, ⟨x, a⟩, ⟨y, b⟩, e, Or.inl r⟩

theorem q2 {S : Finset V} {c : V} (h : c ∉ S) : ∀ k, k + 1 ≤ S.card →
    ∃ P, Cf S (k + 1) P ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → N2 c A B := by
  intro k
  induction k with
  | zero =>
    intro l
    refine ⟨{S}, one S (Finset.card_pos.1 (by omega)), fun A a B b q => ?_⟩
    exact absurd ((Finset.mem_singleton.1 a).trans (Finset.mem_singleton.1 b).symm) q
  | succ k ih =>
    intro l
    obtain ⟨P, p, a⟩ := ih (by omega)
    obtain ⟨A, hA, x, _, y, _, xA, yA, q⟩ := ph p (Finset.Subset.refl S) (by omega)
    obtain ⟨B, C, b, b', e, r⟩ := n2d (fun j => h (cf_s p hA j))
      (Finset.one_lt_card.2 ⟨x, xA, y, yA, q⟩)
    obtain ⟨u, v⟩ := spl (N := N2 c) (fun _ _ => n2s) (fun _ _ _ => n2m) (fun _ _ => n2z) p a hA
      b b' e r
    exact ⟨_, u, v⟩

end A

variable {d : ℕ}

theorem n1o {c : E d} {A B : Finset (E d)} (h : N1 c A B) : ∀ᶠ p in 𝓝 c, N1 p A B := by
  obtain ⟨f, a, b⟩ := h
  have t : ∀ x : E d, Continuous fun p : E d => f (x - p) := fun x =>
    (LinearMap.continuous_of_finiteDimensional f).comp (continuous_const.sub continuous_id)
  have a' : ∀ᶠ p in 𝓝 c, ∀ x ∈ A, 0 < f (x - p) := (Finset.eventually_all A).2 fun x hx =>
    (t x).continuousAt.eventually (lt_mem_nhds (a x hx))
  have b' : ∀ᶠ p in 𝓝 c, ∀ x ∈ B, f (x - p) < 0 := (Finset.eventually_all B).2 fun x hx =>
    (t x).continuousAt.eventually (gt_mem_nhds (b x hx))
  filter_upwards [a', b'] with p u v
  exact ⟨f, u, v⟩

theorem rdo {c : E d} {P : Finset (Finset (E d))} (h : Rd c P) : ∀ᶠ p in 𝓝 c, Rd p P := by
  refine (Finset.eventually_all P).2 fun A a => (Finset.eventually_all P).2 fun B b => ?_
  by_cases n : A = B
  · exact Eventually.of_forall fun p q => absurd n q
  · filter_upwards [n1o (h A a B b n)] with p u _
    exact u

theorem lo {S : Finset (E d)} {c : E d} (h : c ∉ S) {k : ℕ} (a : 1 ≤ k) (b : k ≤ S.card) :
    ∃ P, Cf S k P ∧ ∀ᶠ p in 𝓝 c, Gn S p → Rd p P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' a
  obtain ⟨P, p, q⟩ := q2 h m b
  refine ⟨P, p, ?_⟩
  have t : ∀ᶠ y in 𝓝 c, ∀ A ∈ P, ∀ B ∈ P, Gn S y → A ≠ B → N1 y A B := by
    refine (Finset.eventually_all P).2 fun A a => (Finset.eventually_all P).2 fun B b => ?_
    by_cases n : A = B
    · exact Eventually.of_forall fun p _ q => absurd n q
    · rcases q A a B b n with r | r | r
      · filter_upwards [n1o r] with y u _ _
        exact u
      · exact Eventually.of_forall fun y g _ => ryn g (cf_s p a) (cf_s p b) (p.a A a) (p.a B b) r
      · exact Eventually.of_forall fun y g _ =>
          n1s (ryn g (cf_s p b) (cf_s p a) (p.a B b) (p.a A a) r)
  filter_upwards [t] with y u g A a B b n
  exact u A a B b g n

end

end PG.Rc
