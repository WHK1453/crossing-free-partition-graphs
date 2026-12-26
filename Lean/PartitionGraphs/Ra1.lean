import PartitionGraphs.Com

namespace PG.Ra

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
  [AddCommGroup W] [Module ℝ W] [DecidableEq W]

def Sc (p : V) (A B : Finset V) : Prop :=
  ∃ f : V →ₗ[ℝ] ℝ, (∀ x ∈ A, 0 < f (x - p)) ∧ ∀ x ∈ B, f (x - p) < 0

theorem Sc.s {p : V} {A B : Finset V} (h : Sc p A B) : Sc p B A := by
  obtain ⟨f, a, b⟩ := h
  refine ⟨-f, fun x hx => ?_, fun x hx => ?_⟩
  · have := b x hx
    rw [LinearMap.neg_apply]
    linarith
  · have := a x hx
    rw [LinearMap.neg_apply]
    linarith

theorem Sc.m {p : V} {A B A' B' : Finset V} (h : Sc p A B) (a : A' ⊆ A) (b : B' ⊆ B) :
    Sc p A' B' := by
  obtain ⟨f, u, v⟩ := h
  exact ⟨f, fun x hx => u x (a hx), fun x hx => v x (b hx)⟩

theorem Sc.d {p : V} {A B : Finset V} (h : Sc p A B) : Disjoint (hu A) (hu B) := by
  obtain ⟨f, a, b⟩ := h
  have t : Sp B A := ⟨f, f p, fun x hx => by
    have := b x hx
    rw [map_sub] at this
    linarith, fun x hx => by
    have := a x hx
    rw [map_sub] at this
    linarith⟩
  exact t.dj.symm

def im (φ : V → W) (P : Finset (Finset V)) : Finset (Finset W) := P.image (Finset.image φ)

theorem im_m {φ : V → W} {P : Finset (Finset V)} {A : Finset W} (h : A ∈ im φ P) :
    ∃ B ∈ P, B.image φ = A := Finset.mem_image.1 h

theorem im_c {φ : V → W} {σ : W → V} {S : Finset V} {P : Finset (Finset V)}
    (l : ∀ x ∈ S, σ (φ x) = x) (h : ∀ A ∈ P, A ⊆ S) : im σ (im φ P) = P := by
  unfold im
  rw [Finset.image_image]
  have e : ∀ A ∈ P, (Finset.image σ ∘ Finset.image φ) A = id A := by
    intro A a
    show (A.image φ).image σ = A
    rw [Finset.image_image]
    have t : A.image (σ ∘ φ) = A.image id := Finset.image_congr fun x hx => l x (h A a hx)
    rw [t, Finset.image_id]
  have t : P.image (Finset.image σ ∘ Finset.image φ) = P.image id :=
    Finset.image_congr fun A a => e A a
  rw [t, Finset.image_id]

theorem vt {φ : V → W} {S : Finset V} {k : ℕ} {P : Finset (Finset V)}
    (i : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y) (c : Cf S k P)
    (s : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint (hu (A.image φ)) (hu (B.image φ))) :
    Cf (S.image φ) k (im φ P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨A, a, rfl⟩ := im_m hX
    exact (c.a A a).image φ
  · intro X hX Y hY n
    obtain ⟨A, a, rfl⟩ := im_m hX
    obtain ⟨B, b, rfl⟩ := im_m hY
    exact s A a B b fun e => n (by rw [e])
  · ext y
    rw [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨X, hX, hy⟩
      obtain ⟨A, a, rfl⟩ := im_m hX
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (show y ∈ A.image φ from hy)
      exact ⟨x, cf_s c a hx, e⟩
    · rintro ⟨x, hx, e⟩
      obtain ⟨A, a, xA⟩ := cf_x c hx
      exact ⟨A.image φ, Finset.mem_image_of_mem _ a, Finset.mem_image.2 ⟨x, xA, e⟩⟩
  · rw [← c.d]
    apply Finset.card_image_of_injOn
    intro A a B b e
    have a' : A ∈ P := a
    have b' : B ∈ P := b
    obtain ⟨x, hx⟩ := c.a A a'
    have t : φ x ∈ B.image φ := by
      have e' : A.image φ = B.image φ := e
      rw [← e']
      exact Finset.mem_image_of_mem φ hx
    obtain ⟨y, hy, q⟩ := Finset.mem_image.1 t
    have z := i y (cf_s c b' hy) x (cf_s c a' hx) q
    rw [z] at hy
    exact cf_q c a' b' hx hy

theorem mt {φ : V → W} {S : Finset V} {k : ℕ} {P Q : Finset (Finset V)}
    (i : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y) (c : Cf S k P) (m : Mv P Q) :
    Mv (im φ P) (im φ Q) := by
  obtain ⟨R, A, B, x, a, b, e, e'⟩ := m
  have h1 : insert x A ⊆ S := cf_s c (by rw [e]; exact Finset.mem_insert_self _ _)
  have h2 : B ⊆ S := cf_s c (by
    rw [e]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have xS : x ∈ S := h1 (Finset.mem_insert_self _ _)
  refine ⟨im φ R, A.image φ, B.image φ, φ x, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy, q⟩ := Finset.mem_image.1 h
    rw [i y (h1 (Finset.mem_insert_of_mem hy)) x xS q] at hy
    exact a hy
  · intro h
    obtain ⟨y, hy, q⟩ := Finset.mem_image.1 h
    rw [i y (h2 hy) x xS q] at hy
    exact b hy
  · rw [e]
    unfold im
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert]
  · rw [e']
    unfold im
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert]

theorem vr {φ : V → W} {S : Finset V} {k : ℕ} {p : W} {P : Finset (Finset V)}
    (i : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y) (c : Cf S k P)
    (s : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Sc p (A.image φ) (B.image φ)) :
    Cf (S.image φ) k (im φ P) ∧ Rd p (im φ P) := by
  refine ⟨vt i c fun A a B b n => (s A a B b n).d, ?_⟩
  intro X hX Y hY n
  obtain ⟨A, a, rfl⟩ := im_m hX
  obtain ⟨B, b, rfl⟩ := im_m hY
  exact s A a B b fun e => n (by rw [e])

theorem lr {φ : V → W} {S : Finset V} {k : ℕ} {q : V} {p : W} {P Q : Finset (Finset V)}
    (i : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y)
    (s : ∀ A B, A ⊆ S → B ⊆ S → Sc q A B → Sc p (A.image φ) (B.image φ)) (h : Rp S k q P Q) :
    Rp (S.image φ) k p (im φ P) (im φ Q) := by
  have t : ∀ R, Cf S k R → Rd q R → Cf (S.image φ) k (im φ R) ∧ Rd p (im φ R) :=
    fun R c r => vr i c fun A a B b n => s A B (cf_s c a) (cf_s c b) (r A a B b n)
  have a : ∀ u v : {P : Vx S k | Rd q P.1}, (Gp S k q).Walk u v →
      Rp (S.image φ) k p (im φ u.1.1) (im φ v.1.1) := by
    intro u v w
    induction w with
    | @nil u =>
      have z := t u.1.1 u.1.2 u.2
      exact rp_r z.1 z.2
    | @cons u v z b _ ih =>
      have m : Mv u.1.1 v.1.1 := b.2
      have y := t u.1.1 u.1.2 u.2
      have y' := t v.1.1 v.1.2 v.2
      exact (rp_m y.1 y'.1 y.2 y'.2 (mt i u.1.2 m)).t ih
  obtain ⟨_, _, _, _, ⟨w⟩⟩ := h
  exact a _ _ w

theorem lb {φ : V → W} {S : Finset V} {k : ℕ} {p : W} {P Q : Finset (Finset V)}
    (i : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y)
    (s : ∀ A B, A ⊆ S → B ⊆ S → Disjoint (hu A) (hu B) → Sc p (A.image φ) (B.image φ))
    (h : Rb S k P Q) : Rp (S.image φ) k p (im φ P) (im φ Q) := by
  have t : ∀ R, Cf S k R → Cf (S.image φ) k (im φ R) ∧ Rd p (im φ R) :=
    fun R c => vr i c fun A a B b n => s A B (cf_s c a) (cf_s c b) (c.b A a B b n)
  have a : ∀ u v : Vx S k, (G S k).Walk u v →
      Rp (S.image φ) k p (im φ u.1) (im φ v.1) := by
    intro u v w
    induction w with
    | @nil u =>
      have z := t u.1 u.2
      exact rp_r z.1 z.2
    | @cons u v z b _ ih =>
      have m : Mv u.1 v.1 := b.2
      have y := t u.1 u.2
      have y' := t v.1 v.2
      exact (rp_m y.1 y'.1 y.2 y'.2 (mt i u.2 m)).t ih
  obtain ⟨_, _, ⟨w⟩⟩ := h
  exact a _ _ w

theorem iv {φ : V → W} {S : Finset V} (i : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y) :
    ∃ σ : W → V, ∀ x ∈ S, σ (φ x) = x := by
  refine ⟨Function.invFunOn φ (S : Set V), fun x hx => ?_⟩
  have h : ∃ a ∈ (S : Set V), φ a = φ x := ⟨x, hx, rfl⟩
  exact i _ (Function.invFunOn_mem h) x hx (Function.invFunOn_eq h)

theorem iv_j {φ : V → W} {σ : W → V} {S : Finset V} (l : ∀ x ∈ S, σ (φ x) = x) :
    ∀ x ∈ S.image φ, ∀ y ∈ S.image φ, σ x = σ y → x = y := by
  intro x hx y hy e
  obtain ⟨u, a, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨v, b, rfl⟩ := Finset.mem_image.1 hy
  rw [l u a, l v b] at e
  rw [e]

theorem iv_i {φ : V → W} {σ : W → V} {S : Finset V} (l : ∀ x ∈ S, σ (φ x) = x) :
    (S.image φ).image σ = S := by
  rw [Finset.image_image]
  have t : S.image (σ ∘ φ) = S.image id := Finset.image_congr fun x hx => l x hx
  rw [t, Finset.image_id]

theorem jv {S T : Finset V} {k r : ℕ} {P R : Finset (Finset V)} {h : V →ₗ[ℝ] ℝ} {p : V}
    (hS : ∀ x ∈ S, h (x - p) < 0) (hT : ∀ x ∈ T, 0 < h (x - p)) (a : Cf S k P) (b : Cf T r R)
    (c : Rd p P) (e : Rd p R) : Cf (S ∪ T) (k + r) (P ∪ R) ∧ Rd p (P ∪ R) := by
  have H : Ae fun x => h (x - p) := ⟨h, h p, fun x => map_sub h x p⟩
  refine ⟨cf_j H hS hT a b, ?_⟩
  intro A u B v n
  have x : ∀ A ∈ P, ∀ B ∈ R, Sc p B A := fun A u B v =>
    ⟨h, fun x hx => hT x (cf_s b v hx), fun x hx => hS x (cf_s a u hx)⟩
  rcases Finset.mem_union.1 u with u | u
  · rcases Finset.mem_union.1 v with v | v
    · exact c A u B v n
    · exact (x A u B v).s
  · rcases Finset.mem_union.1 v with v | v
    · exact x B v A u
    · exact e A u B v n

theorem jr {S T : Finset V} {k r : ℕ} {P Q R : Finset (Finset V)} {h : V →ₗ[ℝ] ℝ} {p : V}
    (hS : ∀ x ∈ S, h (x - p) < 0) (hT : ∀ x ∈ T, 0 < h (x - p)) (b : Cf T r R) (e : Rd p R)
    (g : Rp S k p P Q) : Rp (S ∪ T) (k + r) p (P ∪ R) (Q ∪ R) := by
  have a : ∀ u v : {P : Vx S k | Rd p P.1}, (Gp S k p).Walk u v →
      Rp (S ∪ T) (k + r) p (u.1.1 ∪ R) (v.1.1 ∪ R) := by
    intro u v w
    induction w with
    | @nil u =>
      have z := jv hS hT u.1.2 b u.2 e
      exact rp_r z.1 z.2
    | @cons u v z c _ ih =>
      have m : Mv u.1.1 v.1.1 := c.2
      obtain ⟨R0, A, B, x, m, n, q, q'⟩ := m
      have y := jv hS hT u.1.2 b u.2 e
      have y' := jv hS hT v.1.2 b v.2 e
      refine Rp.t (rp_m y.1 y'.1 y.2 y'.2 ⟨R0 ∪ R, A, B, x, m, n, ?_, ?_⟩) ih
      · rw [q, Finset.insert_union, Finset.insert_union]
      · rw [q', Finset.insert_union, Finset.insert_union]
  obtain ⟨_, _, _, _, ⟨w⟩⟩ := g
  exact a _ _ w

end A

end

end PG.Ra
