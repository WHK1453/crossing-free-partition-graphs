import PartitionGraphs.Com

namespace PG.Ap

noncomputable section

section A

set_option linter.unusedSectionVars false

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] [AddCommGroup W] [Module ℝ W]
  [DecidableEq W]

def im (g : V → W) (P : Finset (Finset V)) : Finset (Finset W) := P.image (Finset.image g)

theorem c_s {T : Finset V} {k : ℕ} {P : Finset (Finset V)} (c : Cf T k P) {A : Finset V}
    (a : A ∈ P) : A ⊆ T := by
  intro x hx
  rw [← c.c]
  exact Finset.mem_biUnion.2 ⟨A, a, hx⟩

theorem im_1 {g : V → W} {h : W → V} {A : Finset V} (e : ∀ x ∈ A, h (g x) = x) :
    (A.image g).image h = A := by
  rw [Finset.image_image]
  calc A.image (h ∘ g) = A.image id := Finset.image_congr fun x hx => e x hx
    _ = A := Finset.image_id

theorem im_2 {T : Finset V} {g : V → W} {h : W → V} (e : ∀ x ∈ T, h (g x) = x)
    {P : Finset (Finset V)} (s : ∀ A ∈ P, A ⊆ T) : im h (im g P) = P := by
  unfold im
  rw [Finset.image_image]
  calc P.image (Finset.image h ∘ Finset.image g) = P.image id :=
        Finset.image_congr fun A hA => im_1 fun x hx => e x (s A hA hx)
    _ = P := Finset.image_id

theorem im_c {T : Finset V} {g : V → W} {h : W → V} (e : ∀ x ∈ T, h (g x) = x) {k : ℕ}
    {P : Finset (Finset V)} (c : Cf T k P)
    (s : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint (hu (A.image g)) (hu (B.image g))) :
    Cf (T.image g) k (im g P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, b, rfl⟩ := Finset.mem_image.1 hA
    exact (c.a B b).image g
  · intro A hA B hB n
    obtain ⟨A, a, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨B, b, rfl⟩ := Finset.mem_image.1 hB
    exact s A a B b fun z => n (by rw [z])
  · ext y
    simp only [Finset.mem_biUnion, im, Finset.mem_image, id]
    constructor
    · rintro ⟨A, ⟨B, b, rfl⟩, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, c_s c b hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← c.c] at hx
      obtain ⟨B, b, hx⟩ := Finset.mem_biUnion.1 hx
      exact ⟨_, ⟨B, b, rfl⟩, Finset.mem_image_of_mem g hx⟩
  · unfold im
    rw [Finset.card_image_of_injOn, c.d]
    intro A a B b z
    have z' : A.image g = B.image g := z
    rw [← im_1 fun x hx => e x (c_s c a hx), ← im_1 fun x hx => e x (c_s c b hx), z']

theorem im_m {T : Finset V} {g : V → W} {h : W → V} (e : ∀ x ∈ T, h (g x) = x) {k : ℕ}
    {P Q : Finset (Finset V)} (c : Cf T k P) (c' : Cf T k Q) (m : Mv P Q) :
    Mv (im g P) (im g Q) := by
  obtain ⟨R, A, B, x, xA, xB, e1, e2⟩ := m
  have sA : insert x A ⊆ T := c_s c (by rw [e1]; exact Finset.mem_insert_self _ _)
  have sB : insert x B ⊆ T := c_s c' (by
    rw [e2]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx := sA (Finset.mem_insert_self _ _)
  have n : ∀ C : Finset V, insert x C ⊆ T → x ∉ C → g x ∉ C.image g := by
    intro C s t z
    obtain ⟨y, hy, r⟩ := Finset.mem_image.1 z
    apply t
    rw [← e x hx, ← r, e y (s (Finset.mem_insert_of_mem hy))]
    exact hy
  refine ⟨R.image (Finset.image g), A.image g, B.image g, g x, n A sA xA, n B sB xB, ?_, ?_⟩
  · rw [e1]
    simp only [im, Finset.image_insert]
  · rw [e2]
    simp only [im, Finset.image_insert]

end A

variable {d : ℕ}

def up (w : E d → ℝ) (x : E d) : E (d + 1) :=
  fun t => w x * if h : t.1 < d then x ⟨t.1, h⟩ else 1

def dn (y : E (d + 1)) : E d := fun t => y t.castSucc / y (Fin.last d)

theorem dn_u {w : E d → ℝ} (p : ∀ x, 0 < w x) (x : E d) : dn (up w x) = x := by
  funext t
  unfold dn up
  have a : t.castSucc.1 < d := t.2
  have b : ¬(Fin.last d).1 < d := lt_irrefl d
  rw [dite_eq_left a, dite_eq_right b, mul_one, mul_div_cancel_left₀ _ (p x).ne']
  rfl

theorem up_f (w : E d → ℝ) (x : E d) (f : E d →ₗ[ℝ] ℝ) (r : ℝ) :
    (r • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.last d) -
      f ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castSucc : Fin d → Fin (d + 1))) (up w x) =
      w x * (r - f x) := by
  have a : up w x (Fin.last d) = w x := by
    have b : ¬(Fin.last d).1 < d := lt_irrefl d
    unfold up
    rw [dite_eq_right b, mul_one]
  have b : LinearMap.funLeft ℝ ℝ (Fin.castSucc : Fin d → Fin (d + 1)) (up w x) = w x • x := by
    funext t
    have a : t.castSucc.1 < d := t.2
    show w x * (if h : t.castSucc.1 < d then x ⟨t.castSucc.1, h⟩ else 1) = w x * x t
    rw [dite_eq_left a]
    rfl
  rw [LinearMap.sub_apply, LinearMap.comp_apply, b, LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul]
  show r * up w x (Fin.last d) - w x * f x = _
  rw [a]
  ring

def ps (d : ℕ) : E d →ₗ[ℝ] E (d + 1) :=
  LinearMap.pi fun t => if h : t.1 < d then LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨t.1, h⟩ else 0

theorem up_e (w : E d → ℝ) (x : E d) :
    up w x = w x • (ps d x + Pi.single (Fin.last d) 1) := by
  funext t
  show w x * _ = w x * (ps d x t + (Pi.single (Fin.last d) (1 : ℝ) : E (d + 1)) t)
  congr 1
  by_cases h : t.1 < d
  · have n : t ≠ Fin.last d := fun z => by
      rw [z] at h
      exact lt_irrefl d h
    rw [dite_eq_left h, Pi.single_eq_of_ne n, add_zero]
    simp [ps, h]
  · have n : t = Fin.last d := Fin.ext (by
      show t.1 = d
      have := t.2
      omega)
    rw [dite_eq_right h, n, Pi.single_eq_same]
    simp [ps]

theorem r_u {w : E d → ℝ} (p : ∀ x, 0 < w x) {T : Finset (E d)} {k : ℕ}
    {P : Finset (Finset (E d))} (c : Cf T k P) : Rd 0 (im (up w) P) := by
  intro A hA B hB n
  obtain ⟨A, a, rfl⟩ := Finset.mem_image.1 hA
  obtain ⟨B, b, rfl⟩ := Finset.mem_image.1 hB
  obtain ⟨f, r, u, v⟩ := hb (c.b A a B b fun z => n (by rw [z]))
  refine ⟨r • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.last d) -
      f ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castSucc : Fin d → Fin (d + 1)),
    fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [sub_zero, up_f]
    exact mul_pos (p x) (sub_pos.2 (u x hx))
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [sub_zero, up_f]
    exact mul_neg_of_pos_of_neg (p x) (sub_neg.2 (v x hx))

theorem r_d {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Finset (Finset V)} (r : Rd 0 P) :
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint (hu A) (hu B) := by
  intro A a B b n
  obtain ⟨f, u, v⟩ := r A a B b n
  refine (Sp.dj ⟨f, 0, fun x hx => ?_, fun x hx => ?_⟩ : Disjoint (hu B) (hu A)).symm
  · have := v x hx
    rwa [sub_zero] at this
  · have := u x hx
    rwa [sub_zero] at this

theorem r_b {w : E d → ℝ} (p : ∀ x, 0 < w x) {A B : Finset (E d)} {f : E (d + 1) →ₗ[ℝ] ℝ}
    (u : ∀ x ∈ A, 0 < f (up w x)) (v : ∀ x ∈ B, f (up w x) < 0) : Sp A B := by
  have e : ∀ x, f (up w x) = w x * (f (ps d x) + f (Pi.single (Fin.last d) 1)) := by
    intro x
    rw [up_e, map_smul, map_add, smul_eq_mul]
  refine ⟨-(f ∘ₗ ps d), f (Pi.single (Fin.last d) 1), fun x hx => ?_, fun x hx => ?_⟩
  · have a := u x hx
    rw [e] at a
    have b := pos_of_mul_pos_right a (p x).le
    rw [LinearMap.neg_apply, LinearMap.comp_apply]
    linarith
  · have a := v x hx
    rw [e] at a
    have b := neg_of_mul_neg_right a (p x).le
    rw [LinearMap.neg_apply, LinearMap.comp_apply]
    linarith

theorem gi {w : E d → ℝ} (p : ∀ x, 0 < w x) (T : Finset (E d)) (k : ℕ) :
    ∃ F : Gp (T.image (up w)) k 0 ≃g G T k, ∀ P, (F.symm P).1.1 = im (up w) P.1 := by
  have e1 : ∀ x ∈ T, dn (up w x) = x := fun x _ => dn_u p x
  have e2 : ∀ y ∈ T.image (up w), up w (dn y) = y := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
    rw [dn_u p]
  have e3 : (T.image (up w)).image dn = T := im_1 e1
  have a1 : ∀ P, Cf T k P → Cf (T.image (up w)) k (im (up w) P) := fun P c => by
    refine im_c e1 c fun A a B b n => ?_
    refine r_d (r_u p c) _ (Finset.mem_image_of_mem _ a) _ (Finset.mem_image_of_mem _ b) fun z => n ?_
    rw [← im_1 fun x hx => e1 x (c_s c a hx), z, im_1 fun x hx => e1 x (c_s c b hx)]
  have a2 : ∀ Q, Cf (T.image (up w)) k Q → Rd 0 Q → Cf T k (im dn Q) := fun Q c r => by
    have t : Cf ((T.image (up w)).image dn) k (im dn Q) := by
      refine im_c e2 c fun A a B b n => ?_
      obtain ⟨f, u, v⟩ := r A a B b n
      refine (r_b (w := w) p (f := f) (fun x hx => ?_) fun x hx => ?_).dj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        rw [e2 y (c_s c a hy)]
        have := u y hy
        rwa [sub_zero] at this
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        rw [e2 y (c_s c b hy)]
        have := v y hy
        rwa [sub_zero] at this
    rwa [e3] at t
  have b1 : ∀ P, Cf T k P → im dn (im (up w) P) = P := fun P c => im_2 e1 fun A a => c_s c a
  have b2 : ∀ Q, Cf (T.image (up w)) k Q → im (up w) (im dn Q) = Q := fun Q c =>
    im_2 e2 fun A a => c_s c a
  let F : {P : Vx (T.image (up w)) k | Rd 0 P.1} ≃ Vx T k :=
    { toFun := fun Q => ⟨im dn Q.1.1, a2 _ Q.1.2 Q.2⟩
      invFun := fun P => ⟨⟨im (up w) P.1, a1 _ P.2⟩, r_u p P.2⟩
      left_inv := fun Q => Subtype.ext (Subtype.ext (b2 _ Q.1.2))
      right_inv := fun P => Subtype.ext (b1 _ P.2) }
  refine ⟨⟨F, ?_⟩, fun _ => rfl⟩
  intro P Q
  show ((im dn P.1.1 ≠ im dn Q.1.1) ∧ Mv (im dn P.1.1) (im dn Q.1.1)) ↔
    (P.1.1 ≠ Q.1.1 ∧ Mv P.1.1 Q.1.1)
  constructor
  · rintro ⟨n, m⟩
    refine ⟨fun z => n (by rw [z]), ?_⟩
    have t := im_m e1 (a2 _ P.1.2 P.2) (a2 _ Q.1.2 Q.2) m
    rwa [b2 _ P.1.2, b2 _ Q.1.2] at t
  · rintro ⟨n, m⟩
    refine ⟨fun z => n ?_, im_m e2 P.1.2 Q.1.2 m⟩
    rw [← b2 _ P.1.2, ← b2 _ Q.1.2, z]

end

end PG.Ap
