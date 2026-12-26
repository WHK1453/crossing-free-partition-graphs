import PartitionGraphs.Ap1

namespace PG.Ap

structure Ar where
  t : ℕ
  r : ℕ
  j : ℕ
  l : List Sr

def cr (k : ℕ) (c : ℕ → ℕ) (t r j : ℕ) (i : ℕ) : ℕ := if i = r then k else if i = t then j else c i

def ao (m n k : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (A : Ar) : Bool :=
  decide (A.t < n) && (decide (A.r < n) && (decide (A.t ≠ A.r) && (decide (A.j < k) &&
  (decide (c A.t ≠ A.j) && (List.range k).all fun b => decide (b = A.j) ||
    A.l.any fun s => decide (s.a = b) && (decide (s.b = A.j) &&
      so m n q (cr k c A.t A.r A.j) s)))))

def sb (m n k : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (N : List Sr) : Bool :=
  (List.range n).all (fun i => decide (c i < k)) &&
  (List.range k).all fun a => (List.range k).all fun b => decide (b ≤ a) ||
    N.any fun s => decide (s.a = a) && (decide (s.b = b) && so m n q c s)

noncomputable section

variable {d m n k : ℕ} {q : ℕ → ℕ → ℤ} {c : ℕ → ℕ} {U : Finset ℕ}

theorem sb_s {N : List Sr} (h : sb d n k q c N = true) :
    (∀ i, i < n → c i < k) ∧
    ∀ x, x < k → ∀ y, y < k → x ≠ y → Sp (pa d n q c x) (pa d n q c y) := by
  simp only [sb, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨a, b⟩ := h
  have z : ∀ x, x < k → ∀ y, y < k → x < y → Sp (pa d n q c x) (pa d n q c y) := by
    intro x hx y hy g
    rcases b x hx y hy with r | ⟨s, _, g1, g2, g3⟩
    · omega
    · have r := so_s (d := d) le_rfl g3
      rw [g1, g2] at r
      exact r
  refine ⟨a, fun x hx y hy g => ?_⟩
  rcases Nat.lt_or_gt_of_ne g with r | r
  · exact z x hx y hy r
  · exact (z y hy x hx r).symm

theorem pu_pa (u : U ⊆ Finset.range n) (a : ℕ) : pu d q c U a ⊆ pa d n q c a := by
  intro x hx
  obtain ⟨i, u', v, w⟩ := pu_m.1 hx
  exact pa_mem.2 ⟨i, Finset.mem_range.1 (u u'), v, w⟩

theorem im2 {W : Type*} [DecidableEq W] (f : ℕ → W) {a b : ℕ} (ha : a < k) (hb : b < k) :
    (Finset.range k).image f =
      insert (f a) (insert (f b) (((Finset.range k).filter fun i => i ≠ a ∧ i ≠ b).image f)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i = a
    · exact Or.inl (by rw [h])
    · by_cases g : i = b
      · exact Or.inr (Or.inl (by rw [g]))
      · exact Or.inr (Or.inr ⟨i, ⟨hi, h, g⟩, rfl⟩)
  · rintro (h | h | ⟨i, hi, h⟩)
    · exact ⟨a, ha, h.symm⟩
    · exact ⟨b, hb, h.symm⟩
    · exact ⟨i, hi.1, h⟩

theorem ar_s {A : Ar} {N : List Sr} (h : ao d n k q c A = true) (hN : sb d n k q c N = true)
    (i : ij d n q = true) (u : U ⊆ Finset.range n) (e : ∀ a, a < k → ∃ i ∈ U, c i = a)
    {s : ℕ} (ht : A.t ∈ U) (hs : s ∈ U) (st : s ≠ A.t) (cs : c s = c A.t)
    (I : ∃ P : Vx (U.image (pt d q)) k, P.1 = (Finset.range k).image (pu d q c U) ∧
      (G (U.image (pt d q)) k).IsIsolated P) : A.r ∈ U := by
  by_contra hr
  obtain ⟨P, eP, I⟩ := I
  obtain ⟨t, r, j, l⟩ := A
  have i' := ij_s i u
  obtain ⟨ck, S⟩ := sb_s hN
  simp only [ao, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨_, _, _, jk, ctj, L⟩ := h
  simp only at ht st cs hr jk ctj L
  have ctk : c t < k := ck t (Finset.mem_range.1 (u ht))
  have nr : ∀ x ∈ U, x ≠ r := fun x hx z => hr (by rw [← z]; exact hx)
  have c1 : cr k c t r j t = j := by
    unfold cr
    rw [ite_eq_right (nr t ht), ite_eq_left rfl]
  have c2 : ∀ x ∈ U, x ≠ t → cr k c t r j x = c x := by
    intro x hx z
    unfold cr
    rw [ite_eq_right (nr x hx), ite_eq_right z]
  have B : ∀ b, b < k → b ≠ j → Sp (pu d q (cr k c t r j) U b) (pu d q (cr k c t r j) U j) := by
    intro b hb g
    rcases L b hb with z | ⟨o, _, g1, g2, g3⟩
    · exact absurd z g
    · have z := so_s (d := d) le_rfl g3
      rw [g1, g2] at z
      exact sp_m z (pu_pa u b) (pu_pa u j)
  have E0 : ∀ b, b ≠ j → pu d q (cr k c t r j) U b ⊆ pu d q c U b := by
    intro b g x hx
    obtain ⟨y, y1, y2, y3⟩ := pu_m.1 hx
    have z : y ≠ t := by
      intro z
      rw [z, c1] at y2
      exact g y2.symm
    exact pu_m.2 ⟨y, y1, by rw [← c2 y y1 z]; exact y2, y3⟩
  have cQ : Cf (U.image (pt d q)) k ((Finset.range k).image (pu d q (cr k c t r j) U)) := by
    refine cf_u i' ?_ ?_ ?_
    · intro x hx
      by_cases z : x = t
      · rw [z, c1]
        exact jk
      · rw [c2 x hx z]
        exact ck x (Finset.mem_range.1 (u hx))
    · intro a ha
      by_cases z : a = c t
      · exact ⟨s, hs, by rw [c2 s hs st, cs, z]⟩
      · obtain ⟨x, hx, g⟩ := e a ha
        exact ⟨x, hx, by rw [c2 x hx fun y => z (by rw [← g, y]), g]⟩
    · intro a ha b hb g
      by_cases x : a = j
      · subst x
        exact (B b hb g.symm).symm
      · by_cases y : b = j
        · subst y
          exact B a ha g
        · exact sp_m (S a ha b hb g) ((E0 a x).trans (pu_pa u a)) ((E0 b y).trans (pu_pa u b))
  have x1 : pt d q t ∉ pu d q (cr k c t r j) U (c t) := by
    intro x
    obtain ⟨y, y1, y2, y3⟩ := pu_m.1 x
    rw [i' y y1 t ht y3, c1] at y2
    exact ctj y2.symm
  have x2 : pt d q t ∉ pu d q c U j := by
    intro x
    obtain ⟨y, y1, y2, y3⟩ := pu_m.1 x
    rw [i' y y1 t ht y3] at y2
    exact ctj y2
  have f1 : pu d q c U (c t) = insert (pt d q t) (pu d q (cr k c t r j) U (c t)) := by
    ext x
    rw [Finset.mem_insert]
    constructor
    · intro hx
      obtain ⟨y, y1, y2, y3⟩ := pu_m.1 hx
      by_cases z : y = t
      · exact Or.inl (by rw [← y3, z])
      · exact Or.inr (pu_m.2 ⟨y, y1, by rw [c2 y y1 z, y2], y3⟩)
    · rintro (hx | hx)
      · exact pu_m.2 ⟨t, ht, rfl, hx.symm⟩
      · exact E0 _ ctj hx
  have f2 : pu d q (cr k c t r j) U j = insert (pt d q t) (pu d q c U j) := by
    ext x
    rw [Finset.mem_insert]
    constructor
    · intro hx
      obtain ⟨y, y1, y2, y3⟩ := pu_m.1 hx
      by_cases z : y = t
      · exact Or.inl (by rw [← y3, z])
      · exact Or.inr (pu_m.2 ⟨y, y1, by rw [← c2 y y1 z, y2], y3⟩)
    · rintro (hx | hx)
      · exact pu_m.2 ⟨t, ht, c1, hx.symm⟩
      · obtain ⟨y, y1, y2, y3⟩ := pu_m.1 hx
        exact pu_m.2 ⟨y, y1, by rw [c2 y y1 fun z => ctj (by rw [← z, y2]), y2], y3⟩
  have f3 : ((Finset.range k).filter fun i => i ≠ c t ∧ i ≠ j).image (pu d q (cr k c t r j) U) =
      ((Finset.range k).filter fun i => i ≠ c t ∧ i ≠ j).image (pu d q c U) := by
    apply Finset.image_congr
    intro a ha
    obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    refine Finset.Subset.antisymm (E0 a a2) fun x hx => ?_
    obtain ⟨y, y1, y2, y3⟩ := pu_m.1 hx
    exact pu_m.2 ⟨y, y1, by rw [c2 y y1 fun z => a1 (by rw [← y2, z]), y2], y3⟩
  have M : Mv P.1 ((Finset.range k).image (pu d q (cr k c t r j) U)) := by
    refine ⟨((Finset.range k).filter fun i => i ≠ c t ∧ i ≠ j).image (pu d q c U),
      _, _, pt d q t, x1, x2, ?_, ?_⟩
    · rw [eP, im2 _ ctk jk, f1]
    · rw [im2 _ ctk jk, f2, f3]
  have w : ∀ w, ¬(G (U.image (pt d q)) k).Adj P w := I
  refine w ⟨_, cQ⟩ ⟨?_, M⟩
  intro z
  have z' : (Finset.range k).image (pu d q c U) =
      (Finset.range k).image (pu d q (cr k c t r j) U) := eP.symm.trans z
  have m1 : pu d q c U j ∈ P.1 := by
    rw [eP]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 jk)
  have m2 : pu d q (cr k c t r j) U j ∈ P.1 := by
    rw [eP, z']
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 jk)
  obtain ⟨y, y1, y2⟩ := e j jk
  have y3 : pt d q y ∈ pu d q c U j := pu_m.2 ⟨y, y1, y2, rfl⟩
  by_cases g : pu d q c U j = pu d q (cr k c t r j) U j
  · apply x2
    rw [g, f2]
    exact Finset.mem_insert_self _ _
  · refine Set.disjoint_left.1 (P.2.b _ m1 _ m2 g) (hu_sub y3) (hu_sub ?_)
    rw [f2]
    exact Finset.mem_insert_of_mem y3

end

end PG.Ap
