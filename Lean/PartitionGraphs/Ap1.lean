import PartitionGraphs.Com
import PartitionGraphs.Data

namespace PG.Ap

noncomputable section

def Xp (T : List (List ℤ)) (d i : ℕ) : E d := fun t => (((T.getD i []).getD t.1 0 : ℤ) : ℝ)

def Pt (T : List (List ℤ)) (C : List ℕ) (d : ℕ) (U : Finset ℕ) (a : ℕ) : Finset (E d) :=
  (U.filter fun i => C.getD i 0 = a).image (Xp T d)

def Ri (T : List (List ℤ)) (C : List ℕ) (d k : ℕ) (U : Finset ℕ) : Prop :=
  ∃ P : Vx (U.image (Xp T d)) k,
    P.1 = (Finset.range k).image (Pt T C d U) ∧ (G (U.image (Xp T d)) k).IsIsolated P

def pu (d : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (U : Finset ℕ) (a : ℕ) : Finset (E d) :=
  (U.filter fun i => c i = a).image (pt d q)

def ij (m n : ℕ) (q : ℕ → ℕ → ℤ) : Bool :=
  (List.range n).all fun i => (List.range i).all fun j => nq m q i j

variable {d m n k : ℕ} {q : ℕ → ℕ → ℤ} {c : ℕ → ℕ} {U : Finset ℕ}

theorem xp_pt (T : List (List ℤ)) : Xp T d = pt d (tb d T) := by
  funext i t
  simp [Xp, pt, tb, t.2]

theorem pt_pu (T : List (List ℤ)) (C : List ℕ) : Pt T C d U = pu d (tb d T) (gc C) U := by
  funext a
  unfold Pt pu gc
  rw [xp_pt]

theorem pu_m {a : ℕ} {x : E d} : x ∈ pu d q c U a ↔ ∃ i, i ∈ U ∧ c i = a ∧ pt d q i = x := by
  unfold pu
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, h, e⟩
    rw [Finset.mem_filter] at h
    exact ⟨i, h.1, h.2, e⟩
  · rintro ⟨i, h, g, e⟩
    exact ⟨i, Finset.mem_filter.2 ⟨h, g⟩, e⟩

theorem ij_s (h : ij d n q = true) (u : U ⊆ Finset.range n) : ∀ i ∈ U, ∀ j ∈ U,
    pt d q i = pt d q j → i = j := by
  have t : ∀ i, i < n → ∀ j, j < i → pt d q i ≠ pt d q j := by
    intro i hi j hj
    simp only [ij, List.all_eq_true, List.mem_range] at h
    exact nq_ne le_rfl (h i hi j hj)
  intro i hi j hj e
  have hi' := Finset.mem_range.1 (u hi)
  have hj' := Finset.mem_range.1 (u hj)
  rcases Nat.lt_trichotomy i j with r | r | r
  · exact absurd e.symm (t j hj' i r)
  · exact r
  · exact absurd e (t i hi' j r)

theorem sp_m {A B A' B' : Finset (E d)} (h : Sp A B) (a : A' ⊆ A) (b : B' ⊆ B) : Sp A' B' := by
  obtain ⟨f, r, u, v⟩ := h
  exact ⟨f, r, fun x hx => u x (a hx), fun x hx => v x (b hx)⟩

theorem cf_u (i : ∀ i ∈ U, ∀ j ∈ U, pt d q i = pt d q j → i = j) (h : ∀ i ∈ U, c i < k)
    (e : ∀ a, a < k → ∃ i ∈ U, c i = a)
    (s : ∀ a, a < k → ∀ b, b < k → a ≠ b → Sp (pu d q c U a) (pu d q c U b)) :
    Cf (U.image (pt d q)) k ((Finset.range k).image (pu d q c U)) := by
  have ne : ∀ a, a < k → (pu d q c U a).Nonempty := by
    intro a ha
    obtain ⟨i, u, v⟩ := e a ha
    exact ⟨_, pu_m.2 ⟨i, u, v, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
    exact ne a (Finset.mem_range.1 ha)
  · intro A hA B hB n
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hB
    exact (s a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) fun z => n (by rw [z])).dj
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, id]
    constructor
    · rintro ⟨A, ⟨a, _, rfl⟩, hx⟩
      obtain ⟨i, u, _, w⟩ := pu_m.1 hx
      exact ⟨i, u, w⟩
    · rintro ⟨i, u, w⟩
      exact ⟨_, ⟨c i, h i u, rfl⟩, pu_m.2 ⟨i, u, rfl, w⟩⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb z
    obtain ⟨j, u, v⟩ := e a (Finset.mem_range.1 (Finset.mem_coe.1 ha))
    have w : pt d q j ∈ pu d q c U a := pu_m.2 ⟨j, u, v, rfl⟩
    have z' : pu d q c U a = pu d q c U b := z
    rw [z'] at w
    obtain ⟨j', u', v', w'⟩ := pu_m.1 w
    rw [← v, ← v', i j' u' j u w']

theorem ok_u (h0 : ∀ i t, d ≤ t → q i t = 0) {w : Rw} (h : ok d n k q c w = true)
    (a : ∀ e ∈ w.u, e.1 = w.i ∨ e.1 ∈ U) (b : ∀ e ∈ w.v, e.1 ∈ U) :
    w.b ≠ w.j ∧ w.b < k ∧ ¬Disjoint (hu (insert (pt d q w.i) (pu d q c U w.j)))
      (hu ((pu d q c U w.b).erase (pt d q w.i))) := by
  simp only [ok, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨a', b', e, f, g, p, r⟩ := h
  refine ⟨e, f, meet (hu_cv _) (hu_cv _) (pt d q) (u := w.u) (v := w.v) ?_ ?_ (rs_eq h0 r) g p⟩
  · intro x hx
    apply hu_sub
    by_cases y : x.1 = w.i
    · rw [y]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (pu_m.2 ⟨_, (a x hx).resolve_left y, ((a' x hx).resolve_left y).2, rfl⟩)
  · intro x hx
    obtain ⟨_, z, s⟩ := b' x hx
    exact hu_sub (Finset.mem_erase.2 ⟨nq_ne le_rfl s, pu_m.2 ⟨_, b x hx, z, rfl⟩⟩)

theorem is_u (hk : 1 < k) (e : ∀ a, a < k → ∃ i ∈ U, c i = a) (h : ∀ i ∈ U, c i < k)
    (s : ∀ a, a < k → ∀ b, b < k → a ≠ b → Sp (pu d q c U a) (pu d q c U b))
    (w : ∀ i ∈ U, ∀ j, j < k → c i ≠ j → ∃ b, b < k ∧ b ≠ j ∧
      ¬Disjoint (hu (insert (pt d q i) (pu d q c U j))) (hu ((pu d q c U b).erase (pt d q i))))
    (t0 : 1 < (pu d q c U 0).card) (t1 : 1 < (pu d q c U 1).card) :
    ∃ P : Vx (U.image (pt d q)) k, P.1 = (Finset.range k).image (pu d q c U) ∧
      (G (U.image (pt d q)) k).IsIsolated P ∧ ∃ Q, P ≠ Q := by
  have r := iso' k (Fintype.card_fin k) (fun x : Fin k => pu d q c U x.1)
    (fun x => by
      obtain ⟨i, u, v⟩ := e x.1 x.2
      exact ⟨_, pu_m.2 ⟨i, u, v, rfl⟩⟩)
    (fun x y g => s x.1 x.2 y.1 y.2 fun z => g (Fin.ext z))
    (by
      intro x y g z hz _
      obtain ⟨i, i1, i2, rfl⟩ := pu_m.1 hz
      obtain ⟨o, o1, o2, o3⟩ := w i i1 y.1 y.2 fun z => g (Fin.ext (i2.symm.trans z))
      exact ⟨⟨o, o1⟩, fun z => o2 (congrArg Fin.val z), o3⟩)
    ⟨⟨0, by omega⟩, ⟨1, hk⟩, fun z => Nat.zero_ne_one (congrArg Fin.val z), t0, t1⟩
  have e1 : (Finset.univ.biUnion fun x : Fin k => pu d q c U x.1) = U.image (pt d q) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, hx⟩
      obtain ⟨i, u, _, w⟩ := pu_m.1 hx
      exact ⟨i, u, w⟩
    · rintro ⟨i, u, w⟩
      exact ⟨⟨c i, h i u⟩, pu_m.2 ⟨i, u, rfl, w⟩⟩
  have e2 : (Finset.univ.image fun x : Fin k => pu d q c U x.1) =
      (Finset.range k).image (pu d q c U) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨a, hx⟩
      exact ⟨a.1, a.2, hx⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨⟨a, ha⟩, hx⟩
  rw [e1, e2] at r
  obtain ⟨_, P, Q, r1, n, r2, _⟩ := r
  exact ⟨P, r1, r2, Q, n⟩

end

end PG.Ap
