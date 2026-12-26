import PartitionGraphs.Ra2

namespace PG.Ra

set_option linter.unusedSectionVars false

noncomputable section

variable {d r : ℕ}

def Po (S : Finset (E d)) (h : E d →ₗ[ℝ] ℝ) (p : E d) : Finset (E d) :=
  S.filter fun x => 0 < h (x - p)

def Nn (S : Finset (E d)) (h : E d →ₗ[ℝ] ℝ) (p : E d) : Finset (E d) :=
  S.filter fun x => h (x - p) < 0

theorem po {S : Finset (E d)} {h : E d →ₗ[ℝ] ℝ} {p x : E d} :
    x ∈ Po S h p ↔ x ∈ S ∧ 0 < h (x - p) := Finset.mem_filter

theorem ne {S : Finset (E d)} {h : E d →ₗ[ℝ] ℝ} {p x : E d} :
    x ∈ Nn S h p ↔ x ∈ S ∧ h (x - p) < 0 := Finset.mem_filter

theorem np {S : Finset (E d)} {h : E d →ₗ[ℝ] ℝ} {p : E d} (z : ∀ x ∈ S, h (x - p) ≠ 0) :
    Nn S h p ∪ Po S h p = S := by
  ext x
  rw [Finset.mem_union, po, ne]
  constructor
  · rintro (a | a)
    · exact a.1
    · exact a.1
  · intro a
    rcases lt_or_gt_of_ne (z x a) with b | b
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩

def Gd (S : Finset (E d)) (p : E d) (h : E d →ₗ[ℝ] ℝ) (a b : ℕ)
    (P : Finset (Finset (E d))) : Prop :=
  ∃ N R, Cf (Nn S h p) b N ∧ Rd p N ∧ Cf (Po S h p) a R ∧ Rd p R ∧ P = N ∪ R

theorem gd_v {S : Finset (E d)} {p : E d} {h : E d →ₗ[ℝ] ℝ} {a b : ℕ}
    {P : Finset (Finset (E d))} (z : ∀ x ∈ S, h (x - p) ≠ 0) (g : Gd S p h a b P) :
    Cf S (b + a) P ∧ Rd p P := by
  obtain ⟨N, R, a1, a2, b1, b2, rfl⟩ := g
  have t := jv (fun x hx => (ne.1 hx).2) (fun x hx => (po.1 hx).2) a1 b1 a2 b2
  rw [np z] at t
  exact t

theorem sl {S : Finset (E (d + 1))} {p : E (d + 1)} {h : E (d + 1) →ₗ[ℝ] ℝ} {a b : ℕ}
    {P Q : Finset (Finset (E (d + 1)))} (g : Gn S p) (z : ∀ x ∈ S, h (x - p) ≠ 0)
    (a1 : 1 ≤ a) (b1 : 1 ≤ b) (ca : Cn d a) (cb : Cn d b) (u : Gd S p h a b P)
    (v : Gd S p h a b Q) : Rp S (b + a) p P Q := by
  obtain ⟨N, R, n1, n2, r1, r2, rfl⟩ := u
  obtain ⟨N', R', n1', n2', r1', r2', rfl⟩ := v
  have hN : ∀ x ∈ Nn S h p, h (x - p) < 0 := fun x hx => (ne.1 hx).2
  have hP : ∀ x ∈ Po S h p, 0 < h (x - p) := fun x hx => (po.1 hx).2
  have mN : ∀ x ∈ Nn S h p, 0 < (-h) (x - p) := fun x hx => by
    rw [LinearMap.neg_apply]
    linarith [hN x hx]
  have mP : ∀ x ∈ Po S h p, (-h) (x - p) < 0 := fun x hx => by
    rw [LinearMap.neg_apply]
    linarith [hP x hx]
  have s := jr hN hP r1 r2 (cn b1 cb (gm g (Finset.filter_subset _ _)) mN n1 n1' n2 n2')
  have t := jr mP mN n1' n2' (cn a1 ca (gm g (Finset.filter_subset _ _)) hP r1 r1' r2 r2')
  rw [np z] at s
  rw [Finset.union_comm, np z, add_comm a b, Finset.union_comm R, Finset.union_comm R'] at t
  exact s.t t

theorem sb {S : Finset (E d)} {k : ℕ} {P Q : Finset (Finset (E d))} (c : Cf S k P)
    (h : Q ⊆ P) : Cf (Q.biUnion id) Q.card Q :=
  ⟨fun A a => c.a A (h a), fun A a B b => c.b A (h a) B (h b), rfl, rfl⟩

theorem pu {S : Finset (E d)} {k : ℕ} {p : E d} {h : E d →ₗ[ℝ] ℝ}
    {P : Finset (Finset (E d))} (c : Cf S k P) (r : Rd p P)
    (q : ∀ A ∈ P, (∀ x ∈ A, 0 < h (x - p)) ∨ ∀ x ∈ A, h (x - p) < 0)
    (u : ∃ A ∈ P, ∀ x ∈ A, 0 < h (x - p)) (v : ∃ A ∈ P, ∀ x ∈ A, h (x - p) < 0) :
    ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ b + a = k ∧ Gd S p h a b P := by
  classical
  let N := P.filter fun A => ∀ x ∈ A, h (x - p) < 0
  let R := P.filter fun A => ∀ x ∈ A, 0 < h (x - p)
  have mN : ∀ A, A ∈ N ↔ A ∈ P ∧ ∀ x ∈ A, h (x - p) < 0 := fun A => Finset.mem_filter
  have mR : ∀ A, A ∈ R ↔ A ∈ P ∧ ∀ x ∈ A, 0 < h (x - p) := fun A => Finset.mem_filter
  have e : P = N ∪ R := by
    ext A
    rw [Finset.mem_union, mN, mR]
    constructor
    · intro a
      rcases q A a with b | b
      · exact Or.inr ⟨a, b⟩
      · exact Or.inl ⟨a, b⟩
    · rintro (a | a)
      · exact a.1
      · exact a.1
  have dj : Disjoint N R := by
    refine Finset.disjoint_left.2 fun A a b => ?_
    obtain ⟨x, hx⟩ := c.a A ((mN A).1 a).1
    exact lt_asymm (((mN A).1 a).2 x hx) (((mR A).1 b).2 x hx)
  have sN : N ⊆ P := Finset.filter_subset _ _
  have sR : R ⊆ P := Finset.filter_subset _ _
  have eN : N.biUnion id = Nn S h p := by
    ext x
    rw [ne, Finset.mem_biUnion]
    constructor
    · rintro ⟨A, a, hx⟩
      exact ⟨cf_s c (sN a) hx, ((mN A).1 a).2 x hx⟩
    · rintro ⟨hx, l⟩
      obtain ⟨A, a, xA⟩ := cf_x c hx
      refine ⟨A, (mN A).2 ⟨a, ?_⟩, xA⟩
      rcases q A a with b | b
      · exact absurd (b x xA) (lt_asymm l)
      · exact b
  have eR : R.biUnion id = Po S h p := by
    ext x
    rw [po, Finset.mem_biUnion]
    constructor
    · rintro ⟨A, a, hx⟩
      exact ⟨cf_s c (sR a) hx, ((mR A).1 a).2 x hx⟩
    · rintro ⟨hx, l⟩
      obtain ⟨A, a, xA⟩ := cf_x c hx
      refine ⟨A, (mR A).2 ⟨a, ?_⟩, xA⟩
      rcases q A a with b | b
      · exact b
      · exact absurd (b x xA) (lt_asymm l)
  have cN := sb c sN
  have cR := sb c sR
  rw [eN] at cN
  rw [eR] at cR
  obtain ⟨A, a, hA⟩ := u
  obtain ⟨B, b, hB⟩ := v
  refine ⟨R.card, N.card, Finset.card_pos.2 ⟨A, (mR A).2 ⟨a, hA⟩⟩,
    Finset.card_pos.2 ⟨B, (mN B).2 ⟨b, hB⟩⟩, ?_, N, R, cN,
    fun A a B b => r A (sN a) B (sN b), cR, fun A a B b => r A (sR a) B (sR b), e⟩
  rw [← Finset.card_union_of_disjoint dj, ← e, c.d]

theorem gx {S : Finset (E (d + 1))} {p : E (d + 1)} {h : E (d + 1) →ₗ[ℝ] ℝ} {a b : ℕ}
    (g : Gn S p) (a1 : 1 ≤ a) (b1 : 1 ≤ b) (a2 : a ≤ (Po S h p).card)
    (b2 : b ≤ (Nn S h p).card) : ∃ P, Gd S p h a b P := by
  obtain ⟨R, r, r'⟩ := en a1 a2 (gm g (Finset.filter_subset _ _)) fun x hx => (po.1 hx).2
  obtain ⟨N, n, n'⟩ := en (h := -h) b1 b2 (gm g (Finset.filter_subset _ _)) fun x hx => by
    rw [LinearMap.neg_apply]
    linarith [(ne.1 hx).2]
  exact ⟨_, N, R, n, n', r, r', rfl⟩

theorem gt {S : Finset (E d)} {p : E d} {L : E d →ₗ[ℝ] E r} {c c' : E r →ₗ[ℝ] ℝ}
    (q : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      c (L (x - p)) * c' (L (y - p)) ≠ c (L (y - p)) * c' (L (x - p))) :
    (∀ x ∈ S, ∀ y ∈ S, L (x - p) = L (y - p) → x = y) ∧
      Gn (S.image fun x => L (x - p)) 0 := by
  constructor
  · intro x hx y hy e
    by_contra n
    exact q x hx y hy n (by rw [e])
  · intro u hu v hv n m
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    have w := q x hx y hy fun e => n (by rw [e])
    obtain ⟨t, e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 m
    rw [AffineMap.lineMap_apply_module] at e
    have e1 := congrArg c e
    have e2 := congrArg c' e
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at e1 e2
    have w' := sub_ne_zero.2 w
    have t1 : t = 0 := by
      apply (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_right w'
      linear_combination c (L (x - p)) * e2 - c' (L (x - p)) * e1
    have t2 : 1 - t = 0 := by
      apply (mul_eq_zero.1 (?_ : (1 - t) * _ = 0)).resolve_right w'
      linear_combination c' (L (y - p)) * e1 - c (L (y - p)) * e2
    linarith

theorem sq {S : Finset (E d)} {p : E d} {L : E d →ₗ[ℝ] E r} {σ : E r → E d}
    (l : ∀ x ∈ S, σ (L (x - p)) = x) (A B : Finset (E r))
    (hA : A ⊆ S.image fun x => L (x - p)) (hB : B ⊆ S.image fun x => L (x - p))
    (s : Sc 0 A B) : Sc p (A.image σ) (B.image σ) := by
  obtain ⟨f, u, v⟩ := s
  refine ⟨f.comp L, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hA hw)
    have t := u _ hw
    rw [sub_zero] at t
    show 0 < f (L (σ (L (x - p)) - p))
    rw [l x hx]
    exact t
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hB hw)
    have t := v _ hw
    rw [sub_zero] at t
    show f (L (σ (L (x - p)) - p)) < 0
    rw [l x hx]
    exact t

theorem im_u {V W : Type*} [DecidableEq V] [DecidableEq W] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {φ : V → W} (P Q : Finset (Finset V)) :
    im φ (P ∪ Q) = im φ P ∪ im φ Q := Finset.image_union _ _

theorem gl {S : Finset (E d)} {p : E d} {L : E d →ₗ[ℝ] E (r + 1)} {σ : E (r + 1) → E d}
    {c : E (r + 1) →ₗ[ℝ] ℝ} {a b : ℕ} (l : ∀ x ∈ S, σ (L (x - p)) = x)
    (z : ∀ x ∈ S, c (L (x - p)) ≠ 0)
    (g : Gn (S.image fun x => L (x - p)) 0) (a1 : 1 ≤ a) (b1 : 1 ≤ b)
    (a2 : a ≤ (Po S (c.comp L) p).card) (b2 : b ≤ (Nn S (c.comp L) p).card) :
    ∃ R, Cf (S.image fun x => L (x - p)) (b + a) R ∧ Rd 0 R ∧
      Gd S p (c.comp L) a b (im σ R) := by
  have i : ∀ x ∈ S, ∀ y ∈ S, L (x - p) = L (y - p) → x = y := fun x hx y hy e => by
    rw [← l x hx, ← l y hy, e]
  have eP : Po (S.image fun x => L (x - p)) c 0 = (Po S (c.comp L) p).image fun x => L (x - p) := by
    ext y
    rw [po, sub_zero, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, t⟩
      exact ⟨x, po.2 ⟨hx, t⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, (po.1 hx).1, rfl⟩, (po.1 hx).2⟩
  have eN : Nn (S.image fun x => L (x - p)) c 0 = (Nn S (c.comp L) p).image fun x => L (x - p) := by
    ext y
    rw [ne, sub_zero, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, t⟩
      exact ⟨x, ne.2 ⟨hx, t⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, (ne.1 hx).1, rfl⟩, (ne.1 hx).2⟩
  have lP : ∀ x ∈ Po S (c.comp L) p, σ (L (x - p)) = x := fun x hx => l x (po.1 hx).1
  have lN : ∀ x ∈ Nn S (c.comp L) p, σ (L (x - p)) = x := fun x hx => l x (ne.1 hx).1
  obtain ⟨R, hR⟩ := gx (h := c) g a1 b1 (by
    rw [eP, Finset.card_image_of_injOn fun x hx y hy e => i x (po.1 hx).1 y (po.1 hy).1 e]
    exact a2) (by
    rw [eN, Finset.card_image_of_injOn fun x hx y hy e => i x (ne.1 hx).1 y (ne.1 hy).1 e]
    exact b2)
  have v := gd_v (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [sub_zero]
    exact z x hx) hR
  refine ⟨R, v.1, v.2, ?_⟩
  obtain ⟨N, M, n1, n2, m1, m2, rfl⟩ := hR
  rw [eN] at n1
  rw [eP] at m1
  have y1 := vr (p := p) (iv_j lN) n1 fun A a B b n =>
    sq lN A B (cf_s n1 a) (cf_s n1 b) (n2 A a B b n)
  have y2 := vr (p := p) (iv_j lP) m1 fun A a B b n =>
    sq lP A B (cf_s m1 a) (cf_s m1 b) (m2 A a B b n)
  rw [iv_i lN] at y1
  rw [iv_i lP] at y2
  exact ⟨_, _, y1.1, y1.2, y2.1, y2.2, im_u _ _⟩

theorem ct {S : Finset (E d)} {p : E d} {h : E d →ₗ[ℝ] ℝ} {a b : ℕ}
    {P : Finset (Finset (E d))} (g : Gd S p h a b P) :
    a ≤ (Po S h p).card ∧ b ≤ (Nn S h p).card := by
  obtain ⟨N, R, n, _, r, _, _⟩ := g
  exact ⟨cf_c r, cf_c n⟩

end

end PG.Ra
