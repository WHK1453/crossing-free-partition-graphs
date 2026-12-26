import PartitionGraphs.Mb

open scoped Pointwise

namespace PG

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def hu (A : Finset V) : Set V := convexHull ℝ (A : Set V)

def Sp (A B : Finset V) : Prop :=
  ∃ (f : V →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ A, f x < r) ∧ ∀ x ∈ B, r < f x

def Rd (p : V) (P : Finset (Finset V)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
    ∃ f : V →ₗ[ℝ] ℝ, (∀ x ∈ A, 0 < f (x - p)) ∧ ∀ x ∈ B, f (x - p) < 0

def Gn (S : Finset V) (p : V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → p ∉ affineSpan ℝ ({x, y} : Set V)

theorem hu_sub {A : Finset V} {x : V} (h : x ∈ A) : x ∈ hu A :=
  subset_convexHull ℝ _ (Finset.mem_coe.2 h)

theorem hu_mono {A B : Finset V} (h : A ⊆ B) : hu A ⊆ hu B :=
  convexHull_mono (Finset.coe_subset.2 h)

theorem hu_cv (A : Finset V) : Convex ℝ (hu A) := convex_convexHull ℝ _

theorem Sp.symm {A B : Finset V} (h : Sp A B) : Sp B A := by
  obtain ⟨f, r, a, b⟩ := h
  refine ⟨-f, -r, fun x hx => ?_, fun x hx => ?_⟩
  · have t := b x hx
    rw [LinearMap.neg_apply]
    linarith
  · have t := a x hx
    rw [LinearMap.neg_apply]
    linarith

theorem Sp.dj {A B : Finset V} (h : Sp A B) : Disjoint (hu A) (hu B) := by
  obtain ⟨f, r, a, b⟩ := h
  have c : hu A ⊆ {x | f x < r} :=
    convexHull_min (fun x hx => a x (Finset.mem_coe.1 hx)) (convex_halfSpace_lt f.isLinear r)
  have e : hu B ⊆ {x | r < f x} :=
    convexHull_min (fun x hx => b x (Finset.mem_coe.1 hx)) (convex_halfSpace_gt f.isLinear r)
  refine Set.disjoint_left.2 fun x hx hy => ?_
  have hc : f x < r := c hx
  have he : r < f x := e hy
  linarith

def rs (x : ℕ → V) : List (ℕ × ℕ) → V
  | [] => 0
  | e :: l => (e.2 : ℝ) • x e.1 + rs x l

def wt : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: l => e.2 + wt l

theorem rs_mem {C : Set V} (h : Convex ℝ C) (n : C.Nonempty) (x : ℕ → V) :
    ∀ l : List (ℕ × ℕ), (∀ e ∈ l, x e.1 ∈ C) → rs x l ∈ ((wt l : ℕ) : ℝ) • C := by
  intro l
  induction l with
  | nil =>
    intro _
    obtain ⟨y, hy⟩ := n
    exact Set.mem_smul_set.2 ⟨y, hy, by simp [rs, wt]⟩
  | cons e l ih =>
    intro a
    have b : ((wt (e :: l) : ℕ) : ℝ) = (e.2 : ℝ) + ((wt l : ℕ) : ℝ) := by simp [wt]
    rw [b, h.add_smul (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    show (e.2 : ℝ) • x e.1 + rs x l ∈ (e.2 : ℝ) • C + ((wt l : ℕ) : ℝ) • C
    exact Set.add_mem_add (Set.smul_mem_smul_set (a e (by simp)))
      (ih fun f hf => a f (by simp [hf]))

theorem ne_of {C : Set V} {x : ℕ → V} {l : List (ℕ × ℕ)} (a : ∀ e ∈ l, x e.1 ∈ C)
    (p : 0 < wt l) : C.Nonempty := by
  cases l with
  | nil => simp [wt] at p
  | cons e l => exact ⟨_, a e (by simp)⟩

theorem meet {C D : Set V} (hC : Convex ℝ C) (hD : Convex ℝ D) (x : ℕ → V)
    {u v : List (ℕ × ℕ)} (a : ∀ e ∈ u, x e.1 ∈ C) (b : ∀ e ∈ v, x e.1 ∈ D)
    (z : rs x u = rs x v) (g : wt u = wt v) (p : 0 < wt v) : ¬Disjoint C D := by
  have p' : 0 < wt u := by omega
  obtain ⟨y, hy, e⟩ := Set.mem_smul_set.1 (rs_mem hC (ne_of a p') x u a)
  obtain ⟨y', hy', e'⟩ := Set.mem_smul_set.1 (rs_mem hD (ne_of b p) x v b)
  have t : ((wt v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have s : y = y' := by
    apply smul_right_injective V t
    show ((wt v : ℕ) : ℝ) • y = ((wt v : ℕ) : ℝ) • y'
    calc ((wt v : ℕ) : ℝ) • y = ((wt u : ℕ) : ℝ) • y := by rw [g]
      _ = rs x u := e
      _ = rs x v := z
      _ = ((wt v : ℕ) : ℝ) • y' := e'.symm
  intro h
  exact Set.disjoint_left.1 h hy (by rw [s]; exact hy')

theorem seg {C D : Set V} (hC : Convex ℝ C) (hD : Convex ℝ D) {z0 z1 p y0 y1 : V}
    {x y w s : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hw : 0 ≤ w) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (a : (1 - s) • z0 + s • z1 ∈ C) (b : p ∈ C) (c : y0 ∈ D) (e : y1 ∈ D)
    (f : (x + y) • y0 = x • z0 + y • p) (g : (x + w) • y1 = x • z1 + w • p) :
    ¬Disjoint C D := by
  have h2 : 0 ≤ 1 - s := by linarith
  have u : 0 ≤ (1 - s) * (x + y) := mul_nonneg h2 (by linarith)
  have v : 0 ≤ s * (x + w) := mul_nonneg h0 (by linarith)
  have u' : 0 ≤ (1 - s) * y + s * w := add_nonneg (mul_nonneg h2 hy) (mul_nonneg h0 hw)
  obtain ⟨z, hz, i⟩ := hD.exists_mem_add_smul_eq c e u v
  obtain ⟨z', hz', i'⟩ := hC.exists_mem_add_smul_eq a b hx.le u'
  have t : x + ((1 - s) * y + s * w) ≠ 0 := (add_pos_of_pos_of_nonneg hx u').ne'
  have r : z' = z := by
    apply smul_right_injective V t
    show (x + ((1 - s) * y + s * w)) • z' = (x + ((1 - s) * y + s * w)) • z
    calc (x + ((1 - s) * y + s * w)) • z'
        = x • ((1 - s) • z0 + s • z1) + ((1 - s) * y + s * w) • p := i'
      _ = (1 - s) • (x • z0 + y • p) + s • (x • z1 + w • p) := by module
      _ = (1 - s) • ((x + y) • y0) + s • ((x + w) • y1) := by rw [f, g]
      _ = ((1 - s) * (x + y)) • y0 + (s * (x + w)) • y1 := by module
      _ = ((1 - s) * (x + y) + s * (x + w)) • z := i.symm
      _ = (x + ((1 - s) * y + s * w)) • z := by module
  intro h
  exact Set.disjoint_left.1 h hz' (by rw [r]; exact hz)

theorem gn {S : Finset V} (f : V →ₗ[ℝ] ℝ) (p : V) (h : f p = 1) (z : ∀ x ∈ S, f x = 0) :
    Gn S p := by
  intro x hx y hy _ q
  obtain ⟨t, e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 q
  have k := congrArg f e
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, z x hx, z y hy, h] at k
  simp at k

theorem nc {W : Type*} {H : SimpleGraph W} {P Q : W} (h : H.IsIsolated P) (n : P ≠ Q) :
    ¬H.Connected := by
  intro c
  have h' : ∀ w, ¬H.Adj P w := h
  obtain ⟨w⟩ := c.preconnected P Q
  cases w with
  | nil => exact n rfl
  | cons a _ => exact h' _ a

end A

section B

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

structure Cf (S : Finset V) (k : ℕ) (P : Finset (Finset V)) : Prop where
  a : ∀ A ∈ P, A.Nonempty
  b : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint (hu A) (hu B)
  c : P.biUnion id = S
  d : P.card = k

def Mv (P Q : Finset (Finset V)) : Prop :=
  ∃ (R : Finset (Finset V)) (A B : Finset V) (x : V), x ∉ A ∧ x ∉ B ∧
    P = insert (insert x A) (insert B R) ∧ Q = insert A (insert (insert x B) R)

abbrev Vx (S : Finset V) (k : ℕ) := {P : Finset (Finset V) // Cf S k P}

def G (S : Finset V) (k : ℕ) : SimpleGraph (Vx S k) where
  Adj P Q := P.1 ≠ Q.1 ∧ Mv P.1 Q.1
  symm := ⟨fun P Q h => by
    obtain ⟨n, R, A, B, x, a, b, c, e⟩ := h
    exact ⟨n.symm, R, B, A, x, b, a, e.trans (Finset.insert_comm _ _ _),
      c.trans (Finset.insert_comm _ _ _)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Gp (S : Finset V) (k : ℕ) (p : V) : SimpleGraph {P : Vx S k | Rd p P.1} :=
  (G S k).induce {P : Vx S k | Rd p P.1}

def Gr (S : Finset V) (k : ℕ) : SimpleGraph {P : Vx S k | ∃ p, Rd p P.1} :=
  (G S k).induce {P : Vx S k | ∃ p, Rd p P.1}

theorem hk (f : V →ₗ[ℝ] ℝ) : ∀ (k : ℕ) (S : Finset V),
    (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) → k + 1 ≤ S.card →
    ∃ P, Cf S (k + 1) P ∧ (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Sp A B) ∧
      ∀ A ∈ P, ∀ B ∈ P, 1 < A.card → 1 < B.card → A = B := by
  intro k
  induction k with
  | zero =>
    intro S _ h
    have e : S.Nonempty := Finset.card_pos.1 (by omega)
    have t : ∀ A ∈ ({S} : Finset (Finset V)), ∀ B ∈ ({S} : Finset (Finset V)), A = B :=
      fun A a B b => (Finset.mem_singleton.1 a).trans (Finset.mem_singleton.1 b).symm
    refine ⟨{S}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro A a
      rw [Finset.mem_singleton.1 a]
      exact e
    · intro A a B b n
      exact absurd (t A a B b) n
    · simp
    · simp
    · intro A a B b n
      exact absurd (t A a B b) n
    · intro A a B b _ _
      exact t A a B b
  | succ k ih =>
    intro S i h
    have e : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, hp, m⟩ := Finset.exists_min_image S f e
    have l : ∀ y ∈ S.erase p, f p < f y := by
      intro y hy
      have y1 := Finset.mem_of_mem_erase hy
      have y2 := Finset.ne_of_mem_erase hy
      exact lt_of_le_of_ne (m y y1) fun q => y2 (i p hp y y1 q).symm
    have g : k + 1 ≤ (S.erase p).card := by
      rw [Finset.card_erase_of_mem hp]
      omega
    obtain ⟨P, c, s, t⟩ := ih (S.erase p)
      (fun x hx y hy => i x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) g
    have u : ∀ B ∈ P, ∀ y ∈ B, f p < f y := by
      intro B b y hy
      apply l y
      rw [← c.c]
      exact Finset.mem_biUnion.2 ⟨B, b, hy⟩
    have z : ∀ B ∈ P, Sp {p} B := by
      intro B b
      obtain ⟨y, hy, n⟩ := Finset.exists_min_image B f (c.a B b)
      have w := u B b y hy
      refine ⟨f, (f p + f y) / 2, fun x hx => ?_, fun x hx => ?_⟩
      · rw [Finset.mem_singleton.1 hx]
        linarith
      · have w' := n x hx
        linarith
    have v : ({p} : Finset V) ∉ P := fun a =>
      lt_irrefl _ (u _ a p (Finset.mem_singleton_self p))
    have w : ∀ A ∈ insert ({p} : Finset V) P, ∀ B ∈ insert ({p} : Finset V) P,
        A ≠ B → Sp A B := by
      intro A a B b n
      rcases Finset.mem_insert.1 a with a | a
      · rcases Finset.mem_insert.1 b with b | b
        · exact absurd (a.trans b.symm) n
        · rw [a]
          exact z B b
      · rcases Finset.mem_insert.1 b with b | b
        · rw [b]
          exact (z A a).symm
        · exact s A a B b n
    refine ⟨insert {p} P, ⟨?_, fun A a B b n => (w A a B b n).dj, ?_, ?_⟩, w, ?_⟩
    · intro A a
      rcases Finset.mem_insert.1 a with a | a
      · rw [a]
        exact Finset.singleton_nonempty p
      · exact c.a A a
    · rw [Finset.biUnion_insert, c.c]
      show {p} ∪ S.erase p = S
      rw [← Finset.insert_eq]
      exact Finset.insert_erase hp
    · rw [Finset.card_insert_of_notMem v, c.d]
    · intro A a B b g j
      rcases Finset.mem_insert.1 a with a | a
      · rw [a] at g
        simp at g
      · rcases Finset.mem_insert.1 b with b | b
        · rw [b] at j
          simp at j
        · exact t A a B b g j

theorem fi (S : Finset V) : ∃ f : V →ₗ[ℝ] ℝ, ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := by
  obtain ⟨f, h⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : {i : S × S // (i.1 : V) ≠ (i.2 : V)} => ((i.1.1 : V) - (i.1.2 : V)))
    (fun i => sub_ne_zero.2 i.2)
  refine ⟨f, fun x hx y hy e => ?_⟩
  by_contra n
  have t := h ⟨(⟨x, hx⟩, ⟨y, hy⟩), n⟩
  apply t
  show f (x - y) = 0
  rw [map_sub, e, sub_self]

theorem ex (S : Finset V) (k : ℕ) (a : 1 ≤ k) (b : k ≤ S.card) : Nonempty (Vx S k) := by
  obtain ⟨f, h⟩ := fi S
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' a
  obtain ⟨P, c, _⟩ := hk f m S h b
  exact ⟨⟨P, c⟩⟩

theorem rd {S : Finset V} {k : ℕ} {P : Finset (Finset V)} (c : Cf S k P)
    (s : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Sp A B) (g : V →ₗ[ℝ] ℝ) (p : V) (h : g p = 1)
    (z : ∀ x ∈ S, g x = 0) : Rd p P := by
  intro A a B b n
  obtain ⟨f, r, u, v⟩ := s A a B b n
  have m : ∀ X ∈ P, ∀ x ∈ X, g x = 0 := by
    intro X hX x hx
    apply z x
    rw [← c.c]
    exact Finset.mem_biUnion.2 ⟨X, hX, hx⟩
  have q : ∀ x, g x = 0 → ((f p - r) • g - f) (x - p) = r - f x := by
    intro x hx
    rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_sub, h, hx, smul_eq_mul]
    ring
  refine ⟨(f p - r) • g - f, fun x hx => ?_, fun x hx => ?_⟩
  · rw [q x (m A a x hx)]
    have t := u x hx
    linarith
  · rw [q x (m B b x hx)]
    have t := v x hx
    linarith

theorem iso' {I : Type*} [Fintype I] (k : ℕ) (e : Fintype.card I = k) (A : I → Finset V)
    (h1 : ∀ a, (A a).Nonempty) (h2 : ∀ a b, a ≠ b → Sp (A a) (A b))
    (h3 : ∀ a b, a ≠ b → ∀ x ∈ A a, ((A a).erase x).Nonempty →
      ∃ c, c ≠ b ∧ ¬Disjoint (hu (insert x (A b))) (hu ((A c).erase x)))
    (h4 : ∃ a b, a ≠ b ∧ 1 < (A a).card ∧ 1 < (A b).card) :
    k < (Finset.univ.biUnion A).card ∧ ∃ P Q : Vx (Finset.univ.biUnion A) k,
      P.1 = Finset.univ.image A ∧ P ≠ Q ∧
      (G (Finset.univ.biUnion A) k).IsIsolated P ∧
      (∀ X ∈ P.1, ∀ Y ∈ P.1, X ≠ Y → Sp X Y) ∧ ∀ X ∈ Q.1, ∀ Y ∈ Q.1, X ≠ Y → Sp X Y := by
  subst e
  have nd : ∀ a b x, a ≠ b → x ∈ A a → x ∈ A b → False := fun a b x n p q =>
    Set.disjoint_left.1 (h2 a b n).dj (hu_sub p) (hu_sub q)
  have ij : Function.Injective A := by
    intro a b e
    by_contra n
    obtain ⟨x, hx⟩ := h1 a
    exact nd a b x n hx (by rw [← e]; exact hx)
  have wi : ∀ X ∈ Finset.univ.image A, ∃ a, A a = X := by
    intro X h
    obtain ⟨a, _, e⟩ := Finset.mem_image.1 h
    exact ⟨a, e⟩
  have wm : ∀ a, A a ∈ Finset.univ.image A := fun a =>
    Finset.mem_image_of_mem A (Finset.mem_univ a)
  have sp : ∀ X ∈ Finset.univ.image A, ∀ Y ∈ Finset.univ.image A, X ≠ Y → Sp X Y := by
    intro X a Y b n
    obtain ⟨i, rfl⟩ := wi X a
    obtain ⟨j, rfl⟩ := wi Y b
    exact h2 i j fun e => n (by rw [e])
  have cf : Cf (Finset.univ.biUnion A) (Fintype.card I) (Finset.univ.image A) := by
    refine ⟨?_, fun X a Y b n => (sp X a Y b n).dj, ?_, ?_⟩
    · intro X a
      obtain ⟨i, rfl⟩ := wi X a
      exact h1 i
    · exact Finset.image_biUnion
    · rw [Finset.card_image_of_injective _ ij, Finset.card_univ]
  have pd : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint A := by
    intro i _ j _ n
    show Disjoint (A i) (A j)
    exact Finset.disjoint_left.2 fun x p q => nd i j x n p q
  obtain ⟨a0, b0, n0, u0, v0⟩ := h4
  have ca : Fintype.card I < (Finset.univ.biUnion A).card := by
    rw [Finset.card_biUnion pd]
    calc Fintype.card I = ∑ _i : I, 1 := by simp
      _ < ∑ i, (A i).card := Finset.sum_lt_sum (fun i _ => Finset.card_pos.2 (h1 i))
          ⟨a0, Finset.mem_univ a0, u0⟩
  have c0 : 0 < Fintype.card I := Fintype.card_pos_iff.2 ⟨a0⟩
  obtain ⟨f, fj⟩ := fi (Finset.univ.biUnion A)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card I = m + 1 := ⟨Fintype.card I - 1, by omega⟩
  obtain ⟨Q, q1, q2, q3⟩ := hk f m (Finset.univ.biUnion A) fj (by omega)
  rw [← hm] at q1
  refine ⟨ca, ⟨Finset.univ.image A, cf⟩, ⟨Q, q1⟩, rfl, ?_, ?_, sp, q2⟩
  · intro e
    have e' : Finset.univ.image A = Q := congrArg Subtype.val e
    have j : ∀ i, A i ∈ Q := by
      intro i
      rw [← e']
      exact wm i
    exact n0 (ij (q3 _ (j a0) _ (j b0) u0 v0))
  · show ∀ w, ¬(G (Finset.univ.biUnion A) (Fintype.card I)).Adj ⟨Finset.univ.image A, cf⟩ w
    rintro ⟨Q', w⟩ ⟨_, R, X, B, x, xa, xb, e1, e2⟩
    have e1' : Finset.univ.image A = insert (insert x X) (insert B R) := e1
    have e2' : Q' = insert X (insert (insert x B) R) := e2
    obtain ⟨a, ha⟩ := wi (insert x X) (by rw [e1']; exact Finset.mem_insert_self _ _)
    obtain ⟨b, hb⟩ := wi B (by
      rw [e1']
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have xA : x ∈ A a := by
      rw [ha]
      exact Finset.mem_insert_self _ _
    have ne : a ≠ b := by
      intro e
      apply xb
      rw [← hb, ← e]
      exact xA
    have er : (A a).erase x = X := by rw [ha, Finset.erase_insert xa]
    have XQ : X ∈ Q' := by
      rw [e2']
      exact Finset.mem_insert_self _ _
    have BQ : insert x B ∈ Q' := by
      rw [e2']
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    obtain ⟨c, cb, t⟩ := h3 a b ne x xA (by rw [er]; exact w.a X XQ)
    rw [hb] at t
    apply t
    have cP : A c ∈ Finset.univ.image A := wm c
    rw [e1', Finset.mem_insert, Finset.mem_insert] at cP
    obtain ⟨y, hy⟩ := h1 b
    have yB : y ∈ B := by
      rw [← hb]
      exact hy
    rcases cP with g | g | g
    · rw [g, Finset.erase_insert xa]
      refine w.b _ BQ _ XQ fun j => xa ?_
      rw [← j]
      exact Finset.mem_insert_self _ _
    · exact (nd c b y cb (by rw [g]; exact yB) hy).elim
    · have cQ : A c ∈ Q' := by
        rw [e2']
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem g)
      refine (w.b _ BQ _ cQ ?_).mono_right (hu_mono (Finset.erase_subset _ _))
      intro j
      exact nd c b y cb (by rw [← j]; exact Finset.mem_insert_of_mem yB) hy

theorem iso {I : Type*} [Fintype I] (k : ℕ) (e : Fintype.card I = k) (A : I → Finset V)
    (h1 : ∀ a, (A a).Nonempty) (h2 : ∀ a b, a ≠ b → Sp (A a) (A b))
    (h3 : ∀ a b, a ≠ b → ∀ x ∈ A a, ((A a).erase x).Nonempty →
      ∃ c, c ≠ b ∧ ¬Disjoint (hu (insert x (A b))) (hu ((A c).erase x)))
    (h4 : ∃ a b, a ≠ b ∧ 1 < (A a).card ∧ 1 < (A b).card) :
    k < (Finset.univ.biUnion A).card ∧ ∃ P Q : Vx (Finset.univ.biUnion A) k, P ≠ Q ∧
      (G (Finset.univ.biUnion A) k).IsIsolated P ∧
      (∀ X ∈ P.1, ∀ Y ∈ P.1, X ≠ Y → Sp X Y) ∧ ∀ X ∈ Q.1, ∀ Y ∈ Q.1, X ≠ Y → Sp X Y := by
  obtain ⟨c, P, Q, _, r⟩ := iso' k e A h1 h2 h3 h4
  exact ⟨c, P, Q, r⟩

def Bad (d m k : ℕ) : Prop :=
  ∃ S : Finset (Fin d → ℝ), k < S.card ∧ (∀ x ∈ S, ∀ t : Fin d, m ≤ t.1 → x t = 0) ∧
    ∃ P Q : Vx S k, P ≠ Q ∧ (G S k).IsIsolated P ∧
      (∀ X ∈ P.1, ∀ Y ∈ P.1, X ≠ Y → Sp X Y) ∧ ∀ X ∈ Q.1, ∀ Y ∈ Q.1, X ≠ Y → Sp X Y

theorem u1 {d m k : ℕ} (h : Bad d m k) : ∃ S : Finset (Fin d → ℝ), k < S.card ∧
    (∃ P, (G S k).IsIsolated P) ∧ ¬(G S k).Connected := by
  obtain ⟨S, c, _, P, Q, n, i, _⟩ := h
  exact ⟨S, c, ⟨P, i⟩, nc i n⟩

theorem u2 {d m k : ℕ} (l : m < d) (h : Bad d m k) :
    ∃ (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ), k < S.card ∧ Gn S p ∧
      ((∃ P, (Gp S k p).IsIsolated P) ∧ ¬(Gp S k p).Connected) ∧
      (∃ P, (Gr S k).IsIsolated P) ∧ ¬(Gr S k).Connected := by
  obtain ⟨S, c, z, P, Q, n, i, sP, sQ⟩ := h
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (⟨m, l⟩ : Fin d)
  let p : Fin d → ℝ := Pi.single ⟨m, l⟩ 1
  have hp : f p = 1 := by simp [f, p]
  have hz : ∀ x ∈ S, f x = 0 := fun x hx => z x hx ⟨m, l⟩ le_rfl
  have rP : Rd p P.1 := rd P.2 sP f p hp hz
  have rQ : Rd p Q.1 := rd Q.2 sQ f p hp hz
  have j : ∀ w, ¬(G S k).Adj P w := i
  have i1 : (Gp S k p).IsIsolated ⟨P, rP⟩ := by
    show ∀ w, ¬(Gp S k p).Adj ⟨P, rP⟩ w
    intro w a
    exact j w.1 a
  have i2 : (Gr S k).IsIsolated ⟨P, p, rP⟩ := by
    show ∀ w, ¬(Gr S k).Adj ⟨P, p, rP⟩ w
    intro w a
    exact j w.1 a
  have n1 : (⟨P, rP⟩ : {P : Vx S k | Rd p P.1}) ≠ ⟨Q, rQ⟩ := fun e =>
    n (congrArg Subtype.val e)
  have n2 : (⟨P, p, rP⟩ : {P : Vx S k | ∃ p, Rd p P.1}) ≠ ⟨Q, p, rQ⟩ := fun e =>
    n (congrArg Subtype.val e)
  exact ⟨S, p, c, gn f p hp hz, ⟨⟨_, i1⟩, nc i1 n1⟩, ⟨_, i2⟩, nc i2 n2⟩

end B

end

end PG
