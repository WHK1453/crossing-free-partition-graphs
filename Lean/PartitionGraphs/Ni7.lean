import PartitionGraphs.Ni6

namespace PG.Ni

set_option linter.unusedSectionVars false

noncomputable section

variable {d e : ℕ}

def Lg (P : Finset (Finset (E d))) : Prop :=
  ∃ X ∈ P, ∃ Y ∈ P, X ≠ Y ∧ ∃ x ∈ X, (X.erase x).Nonempty ∧
    Disjoint (hu (X.erase x)) (hu (insert x Y)) ∧
    ∀ Z ∈ P, Z ≠ X → Z ≠ Y → Disjoint (hu Z) (hu (insert x Y))

theorem l1 {S : Finset (E d)} {k : ℕ} {P Q : Finset (Finset (E d))} (p : Cf S k P)
    (q : Cf S k Q) (m : Mv P Q) : Lg P := by
  obtain ⟨R, A, B, x, xA, xB, e, e'⟩ := m
  have hX : insert x A ∈ P := by
    rw [e]
    exact Finset.mem_insert_self _ _
  have hY : B ∈ P := by
    rw [e]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hA : A ∈ Q := by
    rw [e']
    exact Finset.mem_insert_self _ _
  have hB : insert x B ∈ Q := by
    rw [e']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have xx : x ∈ insert x A := Finset.mem_insert_self _ _
  have xy : x ∈ insert x B := Finset.mem_insert_self _ _
  refine ⟨_, hX, B, hY, fun t => xB (by rw [← t]; exact xx), x, xx, ?_, ?_, fun Z hZ u v => ?_⟩
  · rw [Finset.erase_insert xA]
    exact q.a A hA
  · rw [Finset.erase_insert xA]
    exact q.b A hA _ hB fun t => xA (by rw [t]; exact xy)
  · have hZ' := hZ
    rw [e, Finset.mem_insert, Finset.mem_insert] at hZ'
    rcases hZ' with g | g | g
    · exact absurd g u
    · exact absurd g v
    · refine q.b Z ?_ _ hB fun t => u (cf_q p hZ hX (by rw [t]; exact xy) xx)
      rw [e']
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem g)

theorem l2 {S : Finset (E d)} {k : ℕ} {P Q : Finset (Finset (E d))} (r : Rb S k P Q)
    (n : P ≠ Q) : Lg P := by
  obtain ⟨p, q, ⟨w⟩⟩ := r
  cases w with
  | nil => exact absurd rfl n
  | @cons _ v _ a _ => exact l1 p v.2 a.2

theorem l3 {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))}
    (g : ∀ X ∈ P, 1 < X.card) {Q : Finset (Finset (E d))} {p : E d} (r : Rb S k P Q)
    (h : {p} ∈ Q) : Lg P := by
  refine l2 r fun t => ?_
  have := g {p} (by rw [t]; exact h)
  rw [Finset.card_singleton] at this
  omega

theorem l4 (h : P33) {T : Finset (E 3)} {P : Finset (Finset (E 3))} (c : Cf T 4 P)
    (g : ∀ X ∈ P, 1 < X.card) : Lg P := by
  have n : 4 < T.card := by
    obtain ⟨X, hX⟩ : P.Nonempty := Finset.card_pos.1 (by rw [c.d]; norm_num)
    have := ct c (Finset.singleton_subset_iff.2 hX)
    rw [Finset.sum_singleton] at this
    have := g X hX
    omega
  obtain ⟨p, e⟩ := ex_p (Finset.card_pos.1 (by omega : 0 < T.card))
  obtain ⟨N, n1, n2⟩ := hv (k := 3) e (by norm_num) (by omega)
  exact l3 g ⟨c, n1, (p34 h T n).preconnected _ _⟩ n2

theorem im (φ : E d →ₗ[ℝ] E e) (A : Finset (E d)) : hu (A.image φ) = φ '' hu A := by
  show convexHull ℝ _ = φ '' convexHull ℝ _
  rw [LinearMap.image_convexHull, Finset.coe_image]

theorem l5 {T : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf T k P)
    (φ : E d →ₗ[ℝ] E e) (U : Submodule ℝ (E d)) (o : E d) (hT : ∀ x ∈ T, x - o ∈ U)
    (hU : ∀ x ∈ U, φ x = 0 → x = 0) :
    Cf (T.image φ) k (P.image fun A => A.image φ) ∧
      (∀ X ∈ P, (X.image φ).card = X.card) ∧ (Lg (P.image fun A => A.image φ) → Lg P) := by
  have cv : Convex ℝ {x | x - o ∈ U} := by
    intro x hx y hy p q _ _ pq
    show p • x + q • y - o ∈ U
    have : p • x + q • y - o = p • (x - o) + q • (y - o) := by
      have : o = (p + q) • o := by rw [pq, one_smul]
      nth_rewrite 1 [this]
      module
    rw [this]
    exact U.add_mem (U.smul_mem p hx) (U.smul_mem q hy)
  have hl : ∀ A ∈ P, ∀ x ∈ hu A, x - o ∈ U := fun A a x hx =>
    convexHull_min (fun y hy => hT y (cf_s c a (Finset.mem_coe.1 hy))) cv hx
  have ie : ∀ x y, x - o ∈ U → y - o ∈ U → φ x = φ y → x = y := by
    intro x y hx hy h
    refine sub_eq_zero.1 (hU _ ?_ (by rw [map_sub, h, sub_self]))
    have := U.sub_mem hx hy
    rwa [sub_sub_sub_cancel_right] at this
  have i1 : ∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y := fun x hx y hy =>
    ie x y (hT x hx) (hT y hy)
  have i2 : ∀ A ∈ P, ∀ B ∈ P, A.image φ = B.image φ → A = B := by
    intro A a B b h
    obtain ⟨x, hx⟩ := c.a A a
    have t := Finset.mem_image_of_mem φ hx
    rw [h] at t
    obtain ⟨y, hy, g⟩ := Finset.mem_image.1 t
    have := i1 y (cf_s c b hy) x (cf_s c a hx) g
    rw [this] at hy
    exact cf_q c a b hx hy
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A' h
    obtain ⟨A, a, rfl⟩ := Finset.mem_image.1 h
    exact (c.a A a).image _
  · intro A' h B' h' n
    obtain ⟨A, a, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨B, b, rfl⟩ := Finset.mem_image.1 h'
    show Disjoint (hu (A.image φ)) (hu (B.image φ))
    rw [im, im]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, g⟩
    have := ie y x (hl B b y hy) (hl A a x hx) g
    rw [this] at hy
    exact Set.disjoint_left.1 (c.b A a B b fun t => n (by rw [t])) hx hy
  · ext y
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨A, a, rfl⟩, h⟩
      obtain ⟨x, hx, g⟩ := Finset.mem_image.1 h
      exact ⟨x, cf_s c a hx, g⟩
    · rintro ⟨x, hx, g⟩
      obtain ⟨A, a, h⟩ := cf_x c hx
      exact ⟨_, ⟨A, a, rfl⟩, Finset.mem_image.2 ⟨x, h, g⟩⟩
  · rw [Finset.card_image_of_injOn fun A a B b h => i2 A a B b h, c.d]
  · intro X hX
    exact Finset.card_image_of_injOn fun x hx y hy h =>
      i1 x (cf_s c hX hx) y (cf_s c hX hy) h
  · rintro ⟨X', h1, Y', h2, n, x', hx', m, d1, d2⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    have dd : ∀ A : Finset (E d), Disjoint (hu (A.image φ)) (hu (insert (φ x) (Y.image φ))) →
        Disjoint (hu A) (hu (insert x Y)) := by
      intro A h
      rw [← Finset.image_insert, im, im] at h
      exact Set.disjoint_left.2 fun y u v =>
        Set.disjoint_left.1 h (Set.mem_image_of_mem φ u) (Set.mem_image_of_mem φ v)
    refine ⟨X, hX, Y, hY, fun t => n (by rw [t]), x, hx, ?_, dd _ ?_, fun Z hZ u v => dd Z ?_⟩
    · obtain ⟨y', hy⟩ := m
      have hy := Finset.mem_erase.1 hy
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy.2
      exact ⟨y, Finset.mem_erase.2 ⟨fun t => hy.1 (by rw [t]), hy'⟩⟩
    · refine d1.mono_left (hu_mono fun y' hy' => ?_)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      have hy := Finset.mem_erase.1 hy
      exact Finset.mem_erase.2 ⟨fun t => hy.1 (i1 y (cf_s c hX hy.2) x (cf_s c hX hx) t),
        Finset.mem_image_of_mem φ hy.2⟩
    · exact d2 _ (Finset.mem_image_of_mem (fun A => A.image φ) hZ) (fun t => u (i2 Z hZ X hX t))
        fun t => v (i2 Z hZ Y hY t)

end

end PG.Ni
