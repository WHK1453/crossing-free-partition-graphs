import PartitionGraphs.Whole

namespace PG

def Al (d n k : ℕ) : Prop := ∀ S : Finset (Fin d → ℝ), S.card = n → (G S k).Connected

end PG

namespace PG.Te

open PG.Ra

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
  [AddCommGroup W] [Module ℝ W] [DecidableEq W]

def Ds (φ : V → W) (S : Finset V) : Prop :=
  ∀ A B, A ⊆ S → B ⊆ S → Disjoint (hu A) (hu B) → Disjoint (hu (A.image φ)) (hu (B.image φ))

theorem tr {φ : V → W} {S : Finset V} {k : ℕ} {P Q : Finset (Finset V)}
    (i : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y) (s : Ds φ S) (h : Rb S k P Q) :
    Rb (S.image φ) k (im φ P) (im φ Q) := by
  have t : ∀ R, Cf S k R → Cf (S.image φ) k (im φ R) :=
    fun R c => vt i c fun A a B b n => s A B (cf_s c a) (cf_s c b) (c.b A a B b n)
  have a : ∀ u v : Vx S k, (G S k).Walk u v → Rb (S.image φ) k (im φ u.1) (im φ v.1) := by
    intro u v w
    induction w with
    | @nil u => exact rb_r (t u.1 u.2)
    | @cons u v z b _ ih => exact (rb_m (t u.1 u.2) (t v.1 v.2) (mt i u.2 b.2)).t ih
  obtain ⟨_, _, ⟨w⟩⟩ := h
  exact a _ _ w

theorem ii {φ : V → W} {σ : W → V} {S : Finset V} (l : ∀ x ∈ S, σ (φ x) = x) {A : Finset W}
    (a : A ⊆ S.image φ) : A.image σ ⊆ S ∧ (A.image σ).image φ = A := by
  constructor
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (a hz)
    rw [l x hx]
    exact hx
  · rw [Finset.image_image]
    have t : A.image (φ ∘ σ) = A.image id := Finset.image_congr fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (a hz)
      show φ (σ (φ x)) = φ x
      rw [l x hx]
    rw [t, Finset.image_id]

theorem ds' {φ : V → W} {σ : W → V} {S : Finset V} (l : ∀ x ∈ S, σ (φ x) = x)
    (s : ∀ A B, A ⊆ S → B ⊆ S → Disjoint (hu (A.image φ)) (hu (B.image φ)) →
      Disjoint (hu A) (hu B)) : Ds σ (S.image φ) := by
  intro A B a b h
  refine s _ _ (ii l a).1 (ii l b).1 ?_
  rw [(ii l a).2, (ii l b).2]
  exact h

theorem hl (L : V →ₗ[ℝ] W) (A : Finset V) : hu (A.image L) = L '' hu A := by
  unfold hu
  rw [Finset.coe_image, LinearMap.image_convexHull]

theorem ba (L : V →ₗ[ℝ] W) {A B : Finset V} (h : Disjoint (hu (A.image L)) (hu (B.image L))) :
    Disjoint (hu A) (hu B) := by
  rw [hl, hl] at h
  exact Set.disjoint_left.2 fun x a b =>
    Set.disjoint_left.1 h (Set.mem_image_of_mem L a) (Set.mem_image_of_mem L b)

theorem pb (L : V →ₗ[ℝ] W) {S : Finset V} {k : ℕ} {P Q : Finset (Finset V)}
    (i : ∀ x ∈ S, ∀ y ∈ S, L x = L y → x = y) (p : Cf S k P) (q : Cf S k Q)
    (h : Rb (S.image L) k (im L P) (im L Q)) : Rb S k P Q := by
  obtain ⟨σ, l⟩ := iv i
  have t := tr (iv_j l) (ds' l fun A B _ _ => ba L) h
  rw [iv_i l, im_c l fun A => cf_s p, im_c l fun A => cf_s q] at t
  exact t

theorem ig {φ : V → W} {S : Finset V} (k : ℕ) (i : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y)
    (s : Ds φ S) (s' : ∀ A B, A ⊆ S → B ⊆ S → Disjoint (hu (A.image φ)) (hu (B.image φ)) →
      Disjoint (hu A) (hu B)) : Nonempty (G S k ≃g G (S.image φ) k) := by
  obtain ⟨σ, l⟩ := iv i
  have l' : ∀ y ∈ S.image φ, φ (σ y) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [l x hx]
  have t : ∀ R, Cf S k R → Cf (S.image φ) k (im φ R) :=
    fun R c => vt i c fun A a B b n => s A B (cf_s c a) (cf_s c b) (c.b A a B b n)
  have u : ∀ R, Cf (S.image φ) k R → Cf S k (im σ R) := by
    intro R c
    have v := vt (iv_j l) c fun A a B b n =>
      ds' l s' A B (cf_s c a) (cf_s c b) (c.b A a B b n)
    rw [iv_i l] at v
    exact v
  refine ⟨⟨⟨fun P => ⟨im φ P.1, t _ P.2⟩, fun Q => ⟨im σ Q.1, u _ Q.2⟩, fun P => ?_, fun Q => ?_⟩,
    ?_⟩⟩
  · exact Subtype.ext (im_c l fun A => cf_s P.2)
  · exact Subtype.ext (im_c l' fun A => cf_s Q.2)
  · intro P Q
    show (im φ P.1 ≠ im φ Q.1 ∧ Mv (im φ P.1) (im φ Q.1)) ↔ (P.1 ≠ Q.1 ∧ Mv P.1 Q.1)
    constructor
    · rintro ⟨n, m⟩
      refine ⟨fun e => n (by rw [e]), ?_⟩
      have w := mt (iv_j l) (t _ P.2) m
      rw [im_c l fun A => cf_s P.2, im_c l fun A => cf_s Q.2] at w
      exact w
    · rintro ⟨n, m⟩
      refine ⟨fun e => n ?_, mt i P.2 m⟩
      have w := congrArg (im σ) e
      rw [im_c l fun A => cf_s P.2, im_c l fun A => cf_s Q.2] at w
      exact w

theorem ic {L : V →ₗ[ℝ] W} (j : Function.Injective L) (S : Finset V) (k : ℕ) :
    Nonempty (G S k ≃g G (S.image L) k) := by
  refine ig k (fun x _ y _ e => j e) (fun A B _ _ h => ?_) fun A B _ _ => ba L
  rw [hl, hl]
  exact (Set.disjoint_image_iff j).2 h

theorem ng {X Y : Type*} {H : SimpleGraph X} {K : SimpleGraph Y} (e : H ≃g K) :
    H.Connected ↔ K.Connected := e.connected_iff

end A

theorem li {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
    (h : Module.finrank ℝ V ≤ m) : ∃ L : V →ₗ[ℝ] E m, Function.Injective L := by
  have e : V ≃ₗ[ℝ] E (Module.finrank ℝ V) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun])
  refine ⟨(Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h)).comp e.toLinearMap, ?_⟩
  have t : Function.Injective (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h)) :=
    fun x y a => Function.extend_injective (Fin.castLE_injective h) _ a
  exact t.comp e.injective

end

end PG.Te

namespace PG

theorem t0 {d d' : ℕ} (h : d ≤ d') (S : Finset (Fin d → ℝ)) (k : ℕ) :
    ∃ T : Finset (Fin d' → ℝ), T.card = S.card ∧ Nonempty (G S k ≃g G T k) := by
  obtain ⟨L, j⟩ := Te.li (V := E d) (m := d') (by rw [Module.finrank_fin_fun]; exact h)
  exact ⟨S.image L, Finset.card_image_of_injective S j, Te.ic j S k⟩

theorem t1 {d d' n k : ℕ} (h : d ≤ d') (a : Al d' n k) : Al d n k := by
  intro S s
  obtain ⟨T, t, ⟨e⟩⟩ := t0 h S k
  exact (Te.ng e).2 (a T (t.trans s))

end PG
