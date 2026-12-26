import PartitionGraphs.Re2

namespace PG.Re

noncomputable section

open Finset

def u (i : Fin 3) : E 3 := Pi.single i 1

def R (i : Fin 3) : Finset (E 3) := {u i, (2 : ℝ) • u i}

def Sb : Finset (E 3) := univ.biUnion R

def Rc (i : Fin 3) : Finset (E 3) := (univ.erase i).biUnion R

def fi' (i : Fin 3) : E 3 →ₗ[ℝ] ℝ :=
  (2 : ℝ) • LinearMap.proj i - ∑ j, LinearMap.proj j

theorem fu (i j : Fin 3) : fi' i (u j) = if i = j then 1 else -1 := by
  have h : ∑ k : Fin 3, u j k = 1 := by simp [u]
  have e : fi' i (u j) = 2 * u j i - ∑ k, u j k := by simp [fi']
  rw [e, h]
  by_cases g : i = j
  · subst g
    simp [u]
    norm_num
  · simp [u, g]

theorem f1 (i : Fin 3) : ∀ x ∈ R i, 0 < fi' i x := by
  intro x hx
  simp only [R, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [fu]

theorem f2 (i : Fin 3) : ∀ x ∈ Rc i, fi' i x < 0 := by
  intro x hx
  obtain ⟨j, hj, h⟩ := mem_biUnion.1 hx
  have n : i ≠ j := (mem_erase.1 hj).1.symm
  simp only [R, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl <;> simp [fu, n]

theorem uR (i : Fin 3) : u i ∈ R i := mem_insert_self _ _

theorem tR (i : Fin 3) : (2 : ℝ) • u i ∈ R i := mem_insert_of_mem (mem_singleton_self _)

theorem rcu {i j : Fin 3} (h : j ≠ i) : R j ⊆ Rc i :=
  subset_biUnion_of_mem R (mem_erase.2 ⟨h, mem_univ j⟩)

theorem un (i : Fin 3) : R i ∪ Rc i = Sb := by
  rw [Sb, Rc, ← biUnion_insert, insert_erase (mem_univ i)]

theorem rcn (i : Fin 3) : (Rc i).Nonempty := by
  obtain ⟨j, h⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
  exact ⟨_, rcu h (uR j)⟩

theorem vc (i : Fin 3) : Cf Sb 2 {R i, Rc i} := by
  have t := cf2 ⟨_, uR i⟩ (rcn i) _ (f1 i) (f2 i)
  rwa [un] at t

theorem vr (i : Fin 3) : Rd 0 {R i, Rc i} := rd2 _ (f1 i) (f2 i)

theorem pa {P : Finset (Finset (E 3))} {k : ℕ} (c : Cf Sb k P) (r : Rd 0 P)
    {A : Finset (E 3)} (a : A ∈ P) (i : Fin 3) : u i ∈ A ↔ (2 : ℝ) • u i ∈ A := by
  have m1 : u i ∈ Sb := mem_biUnion.2 ⟨i, mem_univ i, uR i⟩
  have m2 : (2 : ℝ) • u i ∈ Sb := mem_biUnion.2 ⟨i, mem_univ i, tR i⟩
  obtain ⟨B, b, h1⟩ := cf_x c m1
  obtain ⟨C, e, h2⟩ := cf_x c m2
  have q : B = C := by
    by_contra n
    obtain ⟨f, g1, g2⟩ := r B b C e n
    have a1 := g1 _ h1
    have a2 := g2 _ h2
    rw [sub_zero] at a1 a2
    rw [map_smul, smul_eq_mul] at a2
    linarith
  subst q
  constructor
  · intro h
    rw [cf_q c a b h h1]
    exact h2
  · intro h
    rw [cf_q c a b h h2]
    exact h1

theorem un0 (i : Fin 3) : u i ≠ (2 : ℝ) • u i := by
  intro h
  have := congrFun h i
  simp [u] at this

theorem isl (P : {P : Vx Sb 2 | Rd 0 P.1}) : (Gp Sb 2 0).IsIsolated P := by
  show ∀ w, ¬(Gp Sb 2 0).Adj P w
  rintro ⟨⟨Q, q⟩, s⟩ ⟨_, T, A, B, x, xA, xB, e1, e2⟩
  obtain ⟨⟨P, p⟩, r⟩ := P
  have e1' : P = insert (insert x A) (insert B T) := e1
  have e2' : Q = insert A (insert (insert x B) T) := e2
  have a1 : insert x A ∈ P := by
    rw [e1']
    exact mem_insert_self _ _
  have a2 : A ∈ Q := by
    rw [e2']
    exact mem_insert_self _ _
  have a3 : insert x B ∈ Q := by
    rw [e2']
    exact mem_insert_of_mem (mem_insert_self _ _)
  have m := cf_s p a1 (mem_insert_self x A)
  obtain ⟨i, _, h⟩ := mem_biUnion.1 m
  have g1 := pa p r a1 i
  have g2 := pa q s a3 i
  have k : ∀ z, z ≠ x → z ∈ insert x A → z ∈ insert x B → False := by
    intro z n h1 h2
    have z1 := (mem_insert.1 h1).resolve_left n
    apply xA
    rw [cf_q q a2 a3 z1 h2]
    exact mem_insert_self _ _
  simp only [R, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact k _ (un0 i).symm (g1.1 (mem_insert_self _ _)) (g2.1 (mem_insert_self _ _))
  · exact k _ (un0 i) (g1.2 (mem_insert_self _ _)) (g2.2 (mem_insert_self _ _))

theorem b3' : ∀ χ : Fin 3 → Bool, (∃ i, χ i = true) → (∃ i, χ i = false) →
    ∃ i, ∀ j, j ≠ i → χ j ≠ χ i := by decide

theorem sR {P : Finset (Finset (E 3))} (c : Cf Sb 2 P) (r : Rd 0 P) {A : Finset (E 3)}
    (a : A ∈ P) {i : Fin 3} (h : ∀ j, u j ∈ A ↔ j = i) : A = R i := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, g⟩ := mem_biUnion.1 (cf_s c a hx)
    have e : j = i := by
      refine (h j).1 ?_
      have g' := g
      simp only [R, mem_insert, mem_singleton] at g'
      rcases g' with rfl | rfl
      · exact hx
      · exact (pa c r a j).2 hx
    rw [← e]
    exact g
  · intro hx
    have t := (h i).2 rfl
    simp only [R, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact t
    · exact (pa c r a i).1 t

theorem cR {P : Finset (Finset (E 3))} {A B : Finset (E 3)} (c : Cf Sb 2 P) (e : P = {A, B})
    (n : A ≠ B) {i : Fin 3} (h : A = R i) : P = {R i, Rc i} := by
  have m1 : A ∈ P := by simp [e]
  have m2 : B ∈ P := by simp [e]
  have q : B = Rc i := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, _, g⟩ := mem_biUnion.1 (cf_s c m2 hx)
      refine rcu (fun l => n ?_) g
      rw [l, ← h] at g
      exact cf_q c m1 m2 g hx
    · intro hx
      have y : x ∈ Sb := by
        rw [← un i]
        exact mem_union_right _ hx
      obtain ⟨C, d, z⟩ := cf_x c y
      rw [e, mem_insert, mem_singleton] at d
      rcases d with rfl | rfl
      · rw [h] at z
        have := f1 i x z
        have := f2 i x hx
        linarith
      · exact z
  rw [e, h, q]

theorem all {P : Finset (Finset (E 3))} (c : Cf Sb 2 P) (r : Rd 0 P) :
    ∃ i, P = {R i, Rc i} := by
  classical
  obtain ⟨A, B, n, e⟩ := card_eq_two.1 c.d
  have m1 : A ∈ P := by simp [e]
  have m2 : B ∈ P := by simp [e]
  have k : ∀ C ∈ P, ∃ i, u i ∈ C := by
    intro C h
    obtain ⟨x, hx⟩ := c.a C h
    obtain ⟨j, _, g⟩ := mem_biUnion.1 (cf_s c h hx)
    simp only [R, mem_insert, mem_singleton] at g
    rcases g with rfl | rfl
    · exact ⟨j, hx⟩
    · exact ⟨j, (pa c r h j).2 hx⟩
  have o : ∀ j, u j ∈ B ↔ u j ∉ A := by
    intro j
    constructor
    · intro h g
      exact n (cf_q c m1 m2 g h)
    · intro h
      obtain ⟨C, d, z⟩ := cf_x c (mem_biUnion.2 ⟨j, mem_univ j, uR j⟩ : u j ∈ Sb)
      rw [e, mem_insert, mem_singleton] at d
      rcases d with rfl | rfl
      · exact absurd z h
      · exact z
  obtain ⟨a, ha⟩ := k A m1
  obtain ⟨b, hb⟩ := k B m2
  obtain ⟨i, hi⟩ := b3' (fun j => decide (u j ∈ A)) ⟨a, by simpa using ha⟩
    ⟨b, by simpa using (o b).1 hb⟩
  refine ⟨i, ?_⟩
  by_cases h : u i ∈ A
  · refine cR c e n (sR c r m1 fun j => ⟨fun g => ?_, fun g => by rw [g]; exact h⟩)
    by_contra l
    exact hi j l (by simp [h, g])
  · refine cR c (by rw [e, pair_comm]) n.symm (sR c r m2 fun j => ⟨fun g => ?_, fun g => by
      rw [g]
      exact (o i).2 h⟩)
    by_contra l
    exact hi j l (by simp [h, (o j).1 g])

def vt (i : Fin 3) : {P : Vx Sb 2 | Rd 0 P.1} := ⟨⟨{R i, Rc i}, vc i⟩, vr i⟩

theorem vi : Function.Injective vt := by
  intro i j e
  have e' : ({R i, Rc i} : Finset (Finset (E 3))) = {R j, Rc j} :=
    congrArg (fun P : {P : Vx Sb 2 | Rd 0 P.1} => P.1.1) e
  by_contra n
  have m : R i ∈ ({R j, Rc j} : Finset (Finset (E 3))) := by
    rw [← e']
    simp
  rw [mem_insert, mem_singleton] at m
  have g : ∀ l, l ≠ i → u l ∉ R i := by
    intro l h q
    have := f1 i _ q
    have := f2 i _ (rcu h (uR l))
    linarith
  rcases m with m | m
  · exact g j (Ne.symm n) (by rw [m]; exact uR j)
  · obtain ⟨l, l1, l2⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := by
      clear * -
      revert i j
      decide
    exact g l l1 (by rw [m]; exact rcu l2 (uR l))

theorem e2 : ¬Gn Sb 0 ∧ Nat.card {P : Vx Sb 2 | Rd 0 P.1} = 3 ∧
    ∀ P, (Gp Sb 2 0).IsIsolated P := by
  refine ⟨fun h => ?_, ?_, isl⟩
  · refine h (u 0) (mem_biUnion.2 ⟨0, mem_univ _, uR 0⟩) ((2 : ℝ) • u 0)
      (mem_biUnion.2 ⟨0, mem_univ _, tR 0⟩) (un0 0)
      (mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨-1, ?_⟩)
    rw [AffineMap.lineMap_apply_module]
    module
  · rw [← Nat.card_eq_of_bijective vt ⟨vi, ?_⟩, Nat.card_eq_fintype_card, Fintype.card_fin]
    rintro ⟨⟨P, c⟩, r⟩
    obtain ⟨i, e⟩ := all c r
    exact ⟨i, Subtype.ext (Subtype.ext e.symm)⟩

end

end PG.Re
