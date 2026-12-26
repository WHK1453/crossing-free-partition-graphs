import PartitionGraphs.Te3

namespace PG

def Hm {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (I : Fin (d + 1) → Fin n) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i => Fin.snoc (α := fun _ => ℝ) (x (I i)) 1

end PG

namespace PG.Te

open PG.Ra

noncomputable section

variable {d n : ℕ}

def hm (x : Fin n → E d) (i : Fin n) : E (d + 1) := Fin.snoc (α := fun _ => ℝ) (x i) 1

theorem hs {x : Fin n → E d} {c : Fin n → ℝ} :
    ∑ i, c i • hm x i = 0 ↔ ∑ i, c i • x i = 0 ∧ ∑ i, c i = 0 := by
  have a : ∀ t : Fin d, (∑ i, c i • hm x i) t.castSucc = (∑ i, c i • x i) t := by
    intro t
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show c i * (Fin.snoc (α := fun _ => ℝ) (x i) 1 : E (d + 1)) t.castSucc = c i * x i t
    rw [Fin.snoc_castSucc]
  have b : (∑ i, c i • hm x i) (Fin.last d) = ∑ i, c i := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show c i * (Fin.snoc (α := fun _ => ℝ) (x i) 1 : E (d + 1)) (Fin.last d) = c i
    rw [Fin.snoc_last, mul_one]
  constructor
  · intro h
    refine ⟨funext fun t => ?_, ?_⟩
    · rw [← a, h]
      rfl
    · rw [← b, h]
      rfl
  · rintro ⟨h, h'⟩
    refine funext fun t => ?_
    refine Fin.lastCases ?_ (fun t => ?_) t
    · rw [b, h']
      rfl
    · rw [a, h]
      rfl

def Dd (x : Fin n → E d) (A B : Finset (Fin n)) : Prop :=
  ∃ c : Fin n → ℝ, c ≠ 0 ∧ (∀ i, (0 < c i → i ∈ A) ∧ (c i < 0 → i ∈ B)) ∧
    ∑ i, c i • hm x i = 0

theorem d1 {x : Fin n → E d} {A B : Finset (Fin n)} (h : Dd x A B) :
    ¬Disjoint (hu (A.image x)) (hu (B.image x)) := by
  obtain ⟨c, c0, s, e⟩ := h
  obtain ⟨e1, e2⟩ := hs.1 e
  intro g
  obtain ⟨f, r, u, v⟩ := hb g
  have l : ∀ i, c i * (f (x i) - r) ≤ 0 := by
    intro i
    rcases lt_trichotomy (c i) 0 with p | p | p
    · have := v _ (Finset.mem_image_of_mem x ((s i).2 p))
      exact mul_nonpos_of_nonpos_of_nonneg p.le (by linarith)
    · rw [p, zero_mul]
    · have := u _ (Finset.mem_image_of_mem x ((s i).1 p))
      exact mul_nonpos_of_nonneg_of_nonpos p.le (by linarith)
  have t : ∑ i, c i * (f (x i) - r) = 0 := by
    have w := congrArg f e1
    rw [map_sum, map_zero] at w
    have w' : ∑ i, c i * f (x i) = 0 := by
      rw [← w]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => mul_sub (c i) _ r, Finset.sum_sub_distrib, w',
      ← Finset.sum_mul, e2, zero_mul, sub_zero]
  have z := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => l i).1 t
  apply c0
  funext i
  have q := z i (Finset.mem_univ i)
  by_contra p
  have p' : c i ≠ 0 := p
  have y := (mul_eq_zero.1 q).resolve_left p'
  rcases lt_or_gt_of_ne p' with p | p
  · have := v _ (Finset.mem_image_of_mem x ((s i).2 p))
    linarith
  · have := u _ (Finset.mem_image_of_mem x ((s i).1 p))
    linarith

theorem d2 {x : Fin n → E d} (j : Function.Injective x) {A B : Finset (Fin n)}
    (D : Disjoint A B) (h : ¬Disjoint (hu (A.image x)) (hu (B.image x))) : Dd x A B := by
  obtain ⟨p, a, b⟩ := Set.not_disjoint_iff.1 h
  obtain ⟨u, u1, u2, u3⟩ := Finset.mem_convexHull'.1 a
  obtain ⟨v, v1, v2, v3⟩ := Finset.mem_convexHull'.1 b
  rw [Finset.sum_image fun _ _ _ _ e => j e] at u2 u3 v2 v3
  have m : ∀ (X : Finset (Fin n)) (w : Fin n → ℝ),
      ∑ i, (if i ∈ X then w i else 0) = ∑ i ∈ X, w i := fun X w => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have m' : ∀ (X : Finset (Fin n)) (w : Fin n → ℝ),
      ∑ i, (if i ∈ X then w i else 0) • x i = ∑ i ∈ X, w i • x i := fun X w => by
    rw [← Finset.sum_subset (Finset.subset_univ X)]
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
    · intro i _ hi
      rw [ite_eq_right hi, zero_smul]
  have nA : ∀ i, i ∈ A → i ∉ B := fun i a => Finset.disjoint_left.1 D a
  refine ⟨fun i => (if i ∈ A then u (x i) else 0) - if i ∈ B then v (x i) else 0, ?_, ?_,
    hs.2 ⟨?_, ?_⟩⟩
  · intro z
    have t : ∑ i ∈ A, u (x i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have q : (if i ∈ A then u (x i) else 0) - (if i ∈ B then v (x i) else 0) = 0 := congrFun z i
      rwa [ite_eq_left hi, ite_eq_right (nA i hi), sub_zero] at q
    linarith
  · intro i
    constructor
    · intro (q : 0 < (if i ∈ A then u (x i) else 0) - if i ∈ B then v (x i) else 0)
      by_contra g
      rw [ite_eq_right g] at q
      split_ifs at q with g'
      · linarith [v1 _ (Finset.mem_image_of_mem x g')]
      · linarith
    · intro (q : (if i ∈ A then u (x i) else 0) - (if i ∈ B then v (x i) else 0) < 0)
      by_contra g
      rw [ite_eq_right g] at q
      split_ifs at q with g'
      · linarith [u1 _ (Finset.mem_image_of_mem x g')]
      · linarith
  · rw [Finset.sum_congr rfl fun i _ => sub_smul _ _ (x i), Finset.sum_sub_distrib,
      m' A fun i => u (x i), m' B fun i => v (x i), u3, v3, sub_self]
  · rw [Finset.sum_sub_distrib, m A fun i => u (x i), m B fun i => v (x i), u2, v2, sub_self]

theorem d3 {x y : Fin n → E d} (jx : Function.Injective x)
    (h : ∀ I, Sg (Hm x I).det (Hm y I).det) (z : ∃ I, (Hm x I).det ≠ 0) {A B : Finset (Fin n)}
    (g : Disjoint (hu (A.image y)) (hu (B.image y))) :
    Disjoint (hu (A.image x)) (hu (B.image x)) := by
  by_contra q
  obtain ⟨J, j⟩ := z
  have D : Disjoint A B := Finset.disjoint_left.2 fun i a b =>
    Set.disjoint_left.1 g (hu_sub (Finset.mem_image_of_mem y a))
      (hu_sub (Finset.mem_image_of_mem y b))
  obtain ⟨c, c0, s, e⟩ := d2 jx D q
  obtain ⟨c', c1, m, e'⟩ := dp (X := hm x) (Y := hm y) h (J := J) j c0 e
  exact d1 ⟨c', c1, fun i => ⟨fun p => (s i).1 ((m i).1 p), fun p => (s i).2 ((m i).2 p)⟩, e'⟩ g

theorem d4 {x y : Fin n → E d} (jx : Function.Injective x) (jy : Function.Injective y)
    (h : ∀ A B : Finset (Fin n), Disjoint (hu (A.image x)) (hu (B.image x)) →
      Disjoint (hu (A.image y)) (hu (B.image y))) {k : ℕ} {P : Finset (Finset (Fin n))}
    (c : Cf (Finset.univ.image x) k (P.image (Finset.image x))) :
    Cf (Finset.univ.image y) k (P.image (Finset.image y)) := by
  have f : ∀ X ∈ P.image (Finset.image y), ∃ A ∈ P, A.image y = X := fun X hX =>
    Finset.mem_image.1 hX
  have w : ∀ A ∈ P, A.image x ∈ P.image (Finset.image x) := fun A a =>
    Finset.mem_image_of_mem _ a
  refine ⟨fun X hX => ?_, fun X hX Y hY q => ?_, ?_, ?_⟩
  · obtain ⟨A, a, rfl⟩ := f X hX
    exact (Finset.image_nonempty.1 (c.a _ (w A a))).image y
  · obtain ⟨A, a, rfl⟩ := f X hX
    obtain ⟨B, b, rfl⟩ := f Y hY
    exact h A B (c.b _ (w A a) _ (w B b) fun e =>
      q (by rw [Finset.image_injective jx e]))
  · ext v
    rw [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨X, hX, hv⟩
      obtain ⟨A, a, rfl⟩ := f X hX
      obtain ⟨i, _, e⟩ := Finset.mem_image.1 (show v ∈ A.image y from hv)
      exact ⟨i, Finset.mem_univ i, e⟩
    · rintro ⟨i, _, e⟩
      obtain ⟨X, hX, hi⟩ := cf_x c (Finset.mem_image_of_mem x (Finset.mem_univ i))
      obtain ⟨A, a, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨i', hi', e'⟩ := Finset.mem_image.1 hi
      rw [jx e'] at hi'
      exact ⟨A.image y, Finset.mem_image_of_mem _ a, Finset.mem_image.2 ⟨i, hi', e⟩⟩
  · have u := c.d
    rw [Finset.card_image_of_injective _ (Finset.image_injective jx)] at u
    rw [Finset.card_image_of_injective _ (Finset.image_injective jy), u]

theorem d5 {x y : Fin n → E d} (jx : Function.Injective x) (jy : Function.Injective y)
    (h : ∀ A B : Finset (Fin n), Disjoint (hu (A.image x)) (hu (B.image x)) ↔
      Disjoint (hu (A.image y)) (hu (B.image y))) (k : ℕ) :
    Nonempty (G (Finset.univ.image x) k ≃g G (Finset.univ.image y) k) := by
  let φ : E d → E d := Function.extend x y 0
  have e : ∀ i, φ (x i) = y i := fun i => jx.extend_apply y 0 i
  have r : ∀ A : Finset (Fin n), (A.image x).image φ = A.image y := fun A => by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => e i
  have s : ∀ A ⊆ Finset.univ.image x, ∃ B : Finset (Fin n), B.image x = A := fun A a => by
    obtain ⟨B, _, hB⟩ := Finset.subset_image_iff.1 a
    exact ⟨B, hB⟩
  rw [← r]
  refine ig k ?_ ?_ ?_
  · intro u hu v hv q
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.1 hv
    rw [e, e] at q
    rw [jy q]
  · intro A B a b t
    obtain ⟨A, rfl⟩ := s A a
    obtain ⟨B, rfl⟩ := s B b
    rw [r, r]
    exact (h A B).1 t
  · intro A B a b t
    obtain ⟨A, rfl⟩ := s A a
    obtain ⟨B, rfl⟩ := s B b
    rw [r, r] at t
    exact (h A B).2 t

theorem sg {a b : ℝ} (h : SignType.sign a = SignType.sign b) : Sg a b :=
  ⟨by rw [← sign_eq_one_iff, h, sign_eq_one_iff], by
    rw [← sign_eq_neg_one_iff, h, sign_eq_neg_one_iff]⟩

end

end PG.Te

namespace PG

theorem t4 {d n : ℕ} (k : ℕ) {x y : Fin n → (Fin d → ℝ)} (jx : Function.Injective x)
    (jy : Function.Injective y)
    (h : ∀ I, SignType.sign (Hm x I).det = SignType.sign (Hm y I).det)
    (z : ∃ I, (Hm x I).det ≠ 0) :
    (∀ P : Finset (Finset (Fin n)), Cf (Finset.univ.image x) k (P.image (Finset.image x)) ↔
      Cf (Finset.univ.image y) k (P.image (Finset.image y))) ∧
    Nonempty (G (Finset.univ.image x) k ≃g G (Finset.univ.image y) k) := by
  have z' : ∃ I, (Hm y I).det ≠ 0 := by
    obtain ⟨I, i⟩ := z
    refine ⟨I, fun e => i ?_⟩
    have t := h I
    rw [e, sign_zero] at t
    exact sign_eq_zero_iff.1 t
  have u : ∀ A B : Finset (Fin n), Disjoint (hu (A.image x)) (hu (B.image x)) ↔
      Disjoint (hu (A.image y)) (hu (B.image y)) := fun A B =>
    ⟨Te.d3 jy (fun I => Te.sg (h I).symm) z', Te.d3 jx (fun I => Te.sg (h I)) z⟩
  exact ⟨fun P => ⟨Te.d4 jx jy fun A B => (u A B).1, Te.d4 jy jx fun A B => (u A B).2⟩,
    Te.d5 jx jy u k⟩

theorem t6 {d n k : ℕ} (a : 3 ≤ d) (b : 2 ≤ k) (c : k < n)
    (h : ¬((k = 4 ∧ 4 ≤ d ∧ 9 ≤ n ∧ n ≤ 25) ∨ (k = 5 ∧ 10 ≤ n ∧ n ≤ 39) ∨
      (6 ≤ k ∧ k ≤ 12 ∧ k + 5 ≤ n ∧ n ≤ 2 * k - 1) ∨
      (13 ≤ k ∧ k + 5 ≤ n ∧ n ≤ k + 11))) :
    Al d n k ↔ k ≤ 3 ∨ (d = 3 ∧ k = 4) ∨ n ≤ k + 4 := by
  have t := t5 a b c
  constructor
  · intro u
    by_contra q
    exact t.2 (by omega) u
  · intro u
    by_cases q : n ≤ k + 4
    · exact t.1 q
    · intro S s
      exact (h1 d k (by omega) b).2 (by omega) S (by omega)

end PG
