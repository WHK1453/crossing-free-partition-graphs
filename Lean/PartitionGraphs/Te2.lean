import PartitionGraphs.Te1

namespace PG.Te

open PG.Ra

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
  [AddCommGroup W] [Module ℝ W] [DecidableEq W] [AddCommGroup U] [Module ℝ U] [DecidableEq U]

def Aj (L : V →ₗ[ℝ] W) (P : Finset (Finset V)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint (hu (A.image L)) (hu (B.image L))

theorem aj {L : V →ₗ[ℝ] W} {P : Finset (Finset V)} (c : W →ₗ[ℝ] U) (h : Aj (c.comp L) P) :
    Aj L P := by
  intro A a B b n
  have t := h A a B b n
  have e : ∀ X : Finset V, X.image (c.comp L) = (X.image L).image c := fun X => by
    rw [Finset.image_image]
    rfl
  rw [e, e] at t
  exact ba c t

theorem co {L : V →ₗ[ℝ] W} {S : Finset V} {k : ℕ} {P Q : Finset (Finset V)}
    (i : ∀ x ∈ S, ∀ y ∈ S, L x = L y → x = y) (c : (G (S.image L) k).Connected)
    (p : Cf S k P) (q : Cf S k Q) (a : Aj L P) (b : Aj L Q) : Rb S k P Q :=
  pb L i p q ⟨vt i p a, vt i q b, c.preconnected _ _⟩

theorem ho {f : V →ₗ[ℝ] W} {S : Finset V} {k : ℕ} (i : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (a : 1 ≤ k) (b : k ≤ S.card) : ∃ N, Cf S k N ∧ Aj f N := by
  obtain ⟨⟨M, m⟩⟩ := ex (S.image f) k a (by
    rw [Finset.card_image_of_injOn fun x hx y hy e => i x hx y hy e]
    exact b)
  obtain ⟨σ, l⟩ := iv i
  have v := vt (iv_j l) m fun A a B b n =>
    ds' l (fun A B _ _ => ba f) A B (cf_s m a) (cf_s m b) (m.b A a B b n)
  rw [iv_i l] at v
  refine ⟨_, v, fun X hX Y hY n => ?_⟩
  obtain ⟨A, a, rfl⟩ := im_m hX
  obtain ⟨B, b, rfl⟩ := im_m hY
  rw [(ii l (cf_s m a)).2, (ii l (cf_s m b)).2]
  exact m.b A a B b fun e => n (by rw [e])

theorem hh {S : Finset V} {k : ℕ} (k1 : 1 ≤ k) {f g : V →ₗ[ℝ] E 1}
    (i : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) {P Q : Finset (Finset V)}
    (p : Cf S k P) (q : Cf S k Q) (a : Aj f P) (b : Aj g Q) : Rb S k P Q := by
  let L : V →ₗ[ℝ] E 2 := LinearMap.pi ![(LinearMap.proj 0).comp f, (LinearMap.proj 0).comp g]
  let c : Fin 2 → (E 2 →ₗ[ℝ] E 1) := fun t => LinearMap.pi fun _ => LinearMap.proj t
  have e0 : (c 0).comp L = f := by
    ext x t
    rw [Subsingleton.elim t 0]
    rfl
  have e1 : (c 1).comp L = g := by
    ext x t
    rw [Subsingleton.elim t 0]
    rfl
  have a' : Aj L P := aj (c 0) (by rw [e0]; exact a)
  have b' : Aj L Q := aj (c 1) (by rw [e1]; exact b)
  have i' : ∀ x ∈ S, ∀ y ∈ S, L x = L y → x = y := by
    intro x hx y hy h
    apply i x hx y hy
    rw [← e0]
    exact congrArg (c 0) h
  exact pb L i' p q (cnk p81 k k1 _ _ _ (vt i' p a') (vt i' q b'))

theorem f1 (S : Finset V) : ∃ f : V →ₗ[ℝ] E 1, ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := by
  obtain ⟨f, h⟩ := fi S
  exact ⟨LinearMap.pi fun _ => f, fun x hx y hy e => h x hx y hy (congrFun e 0)⟩

theorem pl (S : Finset V) {A B : Finset V} (a : A ⊆ S) (b : B ⊆ S) (s : Sp A B) :
    ∃ f : V →ₗ[ℝ] ℝ, (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) ∧
      Disjoint (hu (A.image f)) (hu (B.image f)) := by
  obtain ⟨f, r, u, v⟩ := s
  obtain ⟨h, h1, h2⟩ := Ra.pt (S.image fun x => ((x, r) : V × ℝ))
    (((S ×ˢ S).filter fun i => i.1 ≠ i.2).image fun i => i.1 - i.2)
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact sub_ne_zero.2 (Finset.mem_filter.1 hi).2) f
  refine ⟨h, fun x hx y hy e => ?_, ?_⟩
  · by_contra n
    refine h2 (x - y) (Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hx, hy⟩, n⟩, rfl⟩) ?_
    rw [map_sub, e, sub_self]
  · have w : ∀ x ∈ S, (r < f x → r < h x) ∧ (f x < r → h x < r) := fun x hx =>
      h1 (x, r) (Finset.mem_image_of_mem (fun x => ((x, r) : V × ℝ)) hx)
    refine Sp.dj ⟨LinearMap.id, r, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (w x (a hx)).2 (u x hx)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (w x (b hx)).1 (v x hx)

end A

variable {d : ℕ}

theorem sf {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (k2 : 2 ≤ k) (c : Cf S k P) :
    ∃ L : E d →ₗ[ℝ] E (k.choose 2), (∀ x ∈ S, ∀ y ∈ S, L x = L y → x = y) ∧ Aj L P := by
  have t : ∀ X : {X // X ∈ P.powersetCard 2}, ∃ f : E d →ₗ[ℝ] ℝ,
      (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) ∧ ∀ A B, X.1 = {A, B} → A ≠ B →
        Disjoint (hu (A.image f)) (hu (B.image f)) := by
    rintro ⟨X, hX⟩
    have hX' := Finset.mem_powersetCard.1 hX
    obtain ⟨A, B, n, e⟩ := Finset.card_eq_two.1 hX'.2
    have a : A ∈ P := hX'.1 (by rw [e]; exact Finset.mem_insert_self _ _)
    have b : B ∈ P := hX'.1 (by
      rw [e]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨f, i, j⟩ := pl S (cf_s c a) (cf_s c b) (cf_p c a b n)
    refine ⟨f, i, fun A' B' e' n' => ?_⟩
    have e2 : ({A, B} : Finset (Finset (E d))) = {A', B'} := e.symm.trans e'
    have mA : A' = A ∨ A' = B := by
      have : A' ∈ ({A, B} : Finset (Finset (E d))) := by
        rw [e2]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.1 h)
    have mB : B' = A ∨ B' = B := by
      have : B' ∈ ({A, B} : Finset (Finset (E d))) := by
        rw [e2]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.1 h)
    rcases mA with h | h
    · rcases mB with h' | h'
      · exact absurd (h.trans h'.symm) n'
      · rw [h, h']
        exact j
    · rcases mB with h' | h'
      · rw [h, h']
        exact j.symm
      · exact absurd (h.trans h'.symm) n'
  choose g g1 g2 using t
  have e := Finset.equivFinOfCardEq (s := P.powersetCard 2) (n := k.choose 2)
    (by rw [Finset.card_powersetCard, c.d])
  have z : 0 < k.choose 2 := Nat.choose_pos k2
  refine ⟨LinearMap.pi fun t => g (e.symm t), fun x hx y hy h => ?_, fun A a B b n => ?_⟩
  · exact g1 _ x hx y hy (congrFun h ⟨0, z⟩)
  · have m : ({A, B} : Finset (Finset (E d))) ∈ P.powersetCard 2 := by
      refine Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair n⟩
      intro X hX
      rcases Finset.mem_insert.1 hX with h | h
      · rw [h]
        exact a
      · rw [Finset.mem_singleton.1 h]
        exact b
    have w := g2 ⟨_, m⟩ A B rfl n
    have q : (LinearMap.proj (e ⟨_, m⟩)).comp
        (LinearMap.pi fun t => g (e.symm t) : E d →ₗ[ℝ] E (k.choose 2)) = g ⟨_, m⟩ := by
      ext x
      show g (e.symm (e ⟨_, m⟩)) _ = g ⟨_, m⟩ _
      rw [e.symm_apply_apply]
    refine aj (P := {A, B}) (LinearMap.proj (e ⟨_, m⟩)) ?_ A (Finset.mem_insert_self _ _) B
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) n
    rw [q]
    intro A' a' B' b' n'
    refine g2 ⟨_, m⟩ A' B' ?_ n'
    show ({A, B} : Finset (Finset (E d))) = {A', B'}
    rcases Finset.mem_insert.1 a' with h | h
    · rcases Finset.mem_insert.1 b' with h' | h'
      · exact absurd (h.trans h'.symm) n'
      · rw [h, Finset.mem_singleton.1 h']
    · rcases Finset.mem_insert.1 b' with h' | h'
      · rw [h', Finset.mem_singleton.1 h]
        exact Finset.pair_comm _ _
      · exact absurd ((Finset.mem_singleton.1 h).trans (Finset.mem_singleton.1 h').symm) n'

theorem q1 {n k : ℕ} (k2 : 2 ≤ k) (kn : k < n) (h : Al (k.choose 2) n k) : Al d n k := by
  intro S s
  have t : ∀ P, Cf S k P → ∃ (f : E d →ₗ[ℝ] E 1) (N : Finset (Finset (E d))),
      (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) ∧ Cf S k N ∧ Aj f N ∧ Rb S k P N := by
    intro P p
    obtain ⟨L, i, a⟩ := sf k2 p
    obtain ⟨l, j⟩ := f1 (S.image L)
    have i' : ∀ x ∈ S, ∀ y ∈ S, l.comp L x = l.comp L y → x = y := fun x hx y hy e =>
      i x hx y hy (j _ (Finset.mem_image_of_mem L hx) _ (Finset.mem_image_of_mem L hy) e)
    obtain ⟨N, n1, n2⟩ := ho (k := k) i' (by omega) (by omega)
    refine ⟨l.comp L, N, i', n1, n2, co i (h _ ?_) p n1 a (aj l n2)⟩
    rw [Finset.card_image_of_injOn fun x hx y hy e => i x hx y hy e]
    exact s
  refine Ni.cno (by omega) (by omega) fun P Q p q => ?_
  obtain ⟨f, N, i, n, a, r⟩ := t P p
  obtain ⟨g, M, _, m, b, u⟩ := t Q q
  exact (r.t (hh (by omega) i n m a b)).t u.s

theorem q2 {n k : ℕ} (k2 : 2 ≤ k) (kn : k < n) (h : Al (n - 2) n k) : Al d n k := by
  intro S s
  by_cases z : Module.finrank ℝ (vectorSpan ℝ (S : Set (E d))) ≤ n - 2
  · obtain ⟨L, j⟩ := li z
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
      (vectorSpan ℝ (S : Set (E d))).subtype (Submodule.ker_subtype _)
    have hp' : ∀ v ∈ vectorSpan ℝ (S : Set (E d)), L (p v) = 0 → v = 0 := by
      intro v hv e
      have t : p v = ⟨v, hv⟩ := LinearMap.congr_fun hp ⟨v, hv⟩
      rw [t] at e
      have := j (e.trans (map_zero L).symm)
      exact congrArg Subtype.val this
    have w : ∀ A ⊆ S, ∀ x ∈ hu A, x ∈ affineSpan ℝ (S : Set (E d)) := fun A a x hx =>
      convexHull_subset_affineSpan _ (hu_mono a hx)
    have i : ∀ A ⊆ S, ∀ B ⊆ S, ∀ x ∈ hu A, ∀ y ∈ hu B, L.comp p x = L.comp p y → x = y := by
      intro A a B b x hx y hy e
      have t := AffineSubspace.vsub_mem_direction (w A a x hx) (w B b y hy)
      rw [direction_affineSpan] at t
      refine sub_eq_zero.1 (hp' _ t ?_)
      show L.comp p (x - y) = 0
      rw [map_sub, e, sub_self]
    have i' : ∀ x ∈ S, ∀ y ∈ S, L.comp p x = L.comp p y → x = y := fun x hx y hy =>
      i S (Finset.Subset.refl _) S (Finset.Subset.refl _) x (hu_sub hx) y (hu_sub hy)
    obtain ⟨e⟩ := ig (φ := L.comp p) k i' (fun A B a b g => by
      rw [hl, hl]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      rw [i B b A a y hy x hx e] at hy
      exact Set.disjoint_left.1 g hx hy) fun A B _ _ => ba _
    refine (ng e).2 (h _ ?_)
    rw [Finset.card_image_of_injOn fun x hx y hy e => i' x hx y hy e]
    exact s
  · have r : Set.range (fun x : S => (x : E d)) = (S : Set (E d)) := Subtype.range_coe
    have a : AffineIndependent ℝ (fun x : S => (x : E d)) := by
      rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ _ (n := n - 2)
        (by rw [Fintype.card_coe]; omega), r]
      exact z
    have g : Gq S := fun T t _ => a.mono t
    have l := a.card_le_finrank_succ
    rw [Fintype.card_coe] at l
    have l' := Submodule.finrank_le (vectorSpan ℝ (Set.range fun x : S => (x : E d)))
    rw [Module.finrank_fin_fun] at l'
    exact Ni.cno (by omega) (by omega) fun P Q p q => Ni.b2 (by omega) g (by omega) p q

end

end PG.Te

namespace PG

theorem t2 {n k : ℕ} (a : 2 ≤ k) (b : k < n) (h : Al (min (n - 2) (k.choose 2)) n k) :
    ∀ d, Al d n k := by
  intro d
  rcases le_total (n - 2) (k.choose 2) with l | l
  · rw [min_eq_left l] at h
    exact Te.q2 a b h
  · rw [min_eq_right l] at h
    exact Te.q1 a b h

theorem t3 {n k : ℕ} (a : 2 ≤ k) (b : k < n) : (∀ d, Al d n k) ∨
    ∃ r, 3 ≤ r ∧ r ≤ min (n - 2) (k.choose 2) ∧ ∀ d, Al d n k ↔ d < r := by
  classical
  by_cases h : ∀ d, Al d n k
  · exact Or.inl h
  · push Not at h
    refine Or.inr ⟨Nat.find h, ?_, ?_, fun d => ⟨fun u => ?_, fun u => ?_⟩⟩
    · by_contra l
      exact Nat.find_spec h (t1 (d' := 2) (by omega) fun S s => w83 k a S (by omega))
    · refine Nat.find_min' h fun u => ?_
      obtain ⟨d, v⟩ := h
      exact v (t2 a b u d)
    · by_contra l
      exact Nat.find_spec h (t1 (by omega) u)
    · by_contra l
      exact Nat.find_min h u l

theorem t5 {d n k : ℕ} (a : 3 ≤ d) (b : 2 ≤ k) (c : k < n) :
    (n ≤ k + 4 → Al d n k) ∧
    ((k = 4 ∧ 4 ≤ d ∧ 26 ≤ n) ∨ (k = 5 ∧ 40 ≤ n) ∨ (6 ≤ k ∧ min (2 * k) (k + 12) ≤ n) →
      ¬Al d n k) := by
  constructor
  · intro h S s
    exact (w94 d k S b (by omega)).1 (by omega)
  · intro h u
    rcases h with ⟨rfl, h, l⟩ | ⟨rfl, l⟩ | ⟨h, l⟩
    · obtain ⟨S, s, _, _, _, _, t⟩ := w26' n l
      exact t (t1 h u S s)
    · obtain ⟨S, s, _, _, _, _, t⟩ := w13 3 5 n (by omega)
      exact t (t1 a u S s)
    · by_cases g : 2 * k ≤ n
      · obtain ⟨S, s, _, _, _, _, t⟩ := w13 3 k n (by omega)
        exact t (t1 a u S s)
      · obtain ⟨S, s, _, _, t, _⟩ := w72 3 k n (by omega) (by omega) (by omega)
        exact t (t1 a u S s)

end PG
