import PartitionGraphs.Ga3

namespace PG.Ga

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

theorem is3 {I : Type*} [Fintype I] (k : ℕ) (e : Fintype.card I = k) (A : I → Finset V)
    (h1 : ∀ a, (A a).Nonempty) (h2 : ∀ a b, a ≠ b → Sp (A a) (A b))
    (h3 : ∀ a b, a ≠ b → ∀ x ∈ A a, ((A a).erase x).Nonempty →
      ∃ c, c ≠ b ∧ ¬Disjoint (hu (insert x (A b))) (hu ((A c).erase x))) :
    Function.Injective A ∧ ∃ P : Vx (Finset.univ.biUnion A) k,
      P.1 = Finset.univ.image A ∧ (G (Finset.univ.biUnion A) k).IsIsolated P := by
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
  have cf : Cf (Finset.univ.biUnion A) (Fintype.card I) (Finset.univ.image A) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X a
      obtain ⟨i, rfl⟩ := wi X a
      exact h1 i
    · intro X a Y b n
      obtain ⟨i, rfl⟩ := wi X a
      obtain ⟨j, rfl⟩ := wi Y b
      exact (h2 i j fun e => n (by rw [e])).dj
    · exact Finset.image_biUnion
    · rw [Finset.card_image_of_injective _ ij, Finset.card_univ]
  refine ⟨ij, ⟨Finset.univ.image A, cf⟩, rfl, ?_⟩
  show ∀ w, ¬(G (Finset.univ.biUnion A) (Fintype.card I)).Adj ⟨Finset.univ.image A, cf⟩ w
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

omit [DecidableEq V] in
theorem cm {J : Type*} [Fintype J] {C : Set V} (hC : Convex ℝ C) (w : J → ℝ) (y : J → V)
    (a : ∀ s, 0 ≤ w s) (b : ∑ s, w s = 1) (h : ∀ s, w s ≠ 0 → y s ∈ C) :
    ∑ s, w s • y s ∈ C := by
  classical
  have e : ∑ s ∈ Finset.univ.filter (fun s => w s ≠ 0), w s • y s = ∑ s, w s • y s := by
    refine Finset.sum_filter_of_ne fun s _ p q => p ?_
    rw [q, zero_smul]
  rw [← e]
  refine hC.sum_mem (fun s _ => a s) ?_ fun s hs => h s (Finset.mem_filter.1 hs).2
  rw [Finset.sum_filter_ne_zero, b]

end A

def pt {d N k : ℕ} (y : Fin N → E d) (c : Fin N → Fin k) (i : Fin k) : Finset (E d) :=
  (Finset.univ.filter fun t => c t = i).image y

theorem pt_m {d N k : ℕ} {y : Fin N → E d} {c : Fin N → Fin k} {i : Fin k} {p : E d} :
    p ∈ pt y c i ↔ ∃ t, c t = i ∧ y t = p := by
  simp [pt]

theorem fs {d N k : ℕ} {y : Fin N → E d} {c : Fin N → Fin k} (yi : Function.Injective y)
    (h1 : Function.Surjective c) (h2 : ∀ i j, i ≠ j → Sp (pt y c i) (pt y c j))
    (h3 : ∀ t j, c t ≠ j → (∃ s, s ≠ t ∧ c s = c t) → Wn y c t j) :
    Function.Injective (pt y c) ∧ ∃ P : Vx (Finset.univ.image y) k,
      P.1 = Finset.univ.image (pt y c) ∧ (G (Finset.univ.image y) k).IsIsolated P := by
  have e : Finset.univ.biUnion (pt y c) = Finset.univ.image y := by
    ext p
    simp [pt_m]
  have t := is3 (V := E d) k (Fintype.card_fin k) (pt y c) ?_ h2 ?_
  · rw [e] at t
    exact t
  · intro i
    obtain ⟨s, hs⟩ := h1 i
    exact ⟨y s, pt_m.2 ⟨s, hs, rfl⟩⟩
  · intro a b ab x hx ⟨z, hz⟩
    obtain ⟨t, ta, rfl⟩ := pt_m.1 hx
    obtain ⟨zt, z1⟩ := Finset.mem_erase.1 hz
    obtain ⟨s, sa, rfl⟩ := pt_m.1 z1
    obtain ⟨g, u, v, gb, u0, v0, us, vs, u1, v1, uv⟩ := h3 t b (by rw [ta]; exact ab)
      ⟨s, fun q => zt (by rw [q]), by rw [sa, ta]⟩
    refine ⟨g, gb, fun D => ?_⟩
    have m1 : ∑ s, u s • y s ∈ hu (insert (y t) (pt y c b)) := by
      refine cm (hu_cv _) u y u0 u1 fun s hs => hu_sub ?_
      rcases us s hs with q | q
      · rw [q]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (pt_m.2 ⟨s, q, rfl⟩)
    have m2 : ∑ s, v s • y s ∈ hu ((pt y c g).erase (y t)) := by
      refine cm (hu_cv _) v y v0 v1 fun s hs => hu_sub ?_
      obtain ⟨q, q'⟩ := vs s hs
      exact Finset.mem_erase.2 ⟨fun l => q (yi l), pt_m.2 ⟨s, q', rfl⟩⟩
    rw [← uv] at m2
    exact Set.disjoint_left.1 D m1 m2

end

end PG.Ga
