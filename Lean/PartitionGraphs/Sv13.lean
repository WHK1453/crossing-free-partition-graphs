import PartitionGraphs.Sv12

namespace PG.Sv

noncomputable section

def ro : ℕ → ℕ := g [0, 1, 2, 3, 4, 0, 1, 7, 7, 9, 9, 2, 3]

def pn : ℕ → ℕ := g [5, 6, 11, 12, 0, 0, 0, 8, 0, 10]

def Rp : Finset ℕ := {0, 1, 2, 3, 7, 9}

variable {f h : ℕ → ℕ}

theorem r1 : ∀ i, i < 13 → i ≠ 4 → ro i ∈ Rp := by decide +kernel

theorem r2 : ∀ u ∈ Rp, u < 13 ∧ u ≠ 4 ∧ ro u = u ∧ pn u < 13 ∧ pn u ≠ 4 ∧ ro (pn u) = u := by
  decide +kernel

theorem q1 (p : Pe f) : ∀ i, i < 13 → i ≠ 4 → f i = f (ro i) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := p
  intro i hi n
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl n
  · exact p1.symm
  · exact p2.symm
  · rfl
  · exact p3.symm
  · rfl
  · exact p4.symm
  · exact p5.symm
  · exact p6.symm

theorem q2 (p : Pe f) : ∃ u ∈ Rp, f 4 = f u := by
  obtain ⟨_, _, _, _, _, _, p | p | p | p | p | p⟩ := p
  · exact ⟨0, by decide, p.symm⟩
  · exact ⟨1, by decide, p.symm⟩
  · exact ⟨2, by decide, p.symm⟩
  · exact ⟨3, by decide, p.symm⟩
  · exact ⟨7, by decide, p⟩
  · exact ⟨9, by decide, p⟩

theorem q3 (a : ∀ i, i < 13 → i ≠ 4 → f i = f (ro i)) (b : ∃ u ∈ Rp, f 4 = f u) : Pe f := by
  refine ⟨(a 5 (by omega) (by omega)).symm, (a 6 (by omega) (by omega)).symm,
    (a 8 (by omega) (by omega)).symm, (a 10 (by omega) (by omega)).symm,
    (a 11 (by omega) (by omega)).symm, (a 12 (by omega) (by omega)).symm, ?_⟩
  obtain ⟨u, hu, e⟩ := b
  simp only [Rp, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with r | r | r | r | r | r <;> rw [r] at e
  · exact Or.inl e.symm
  · exact Or.inr (Or.inl e.symm)
  · exact Or.inr (Or.inr (Or.inl e.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))

theorem q4 (p : Pe f) (s : Su f) : ∀ b, b < 6 → ∃ u ∈ Rp, f u = b := by
  intro b hb
  obtain ⟨i, hi, e⟩ := s b hb
  by_cases n : i = 4
  · obtain ⟨u, hu, r⟩ := q2 p
    exact ⟨u, hu, by rw [← r, ← n, e]⟩
  · exact ⟨ro i, r1 i hi n, by rw [← q1 p i hi n, e]⟩

theorem q5 (p : Pe f) (s : Su f) : ∀ u ∈ Rp, ∀ v ∈ Rp, f u = f v → u = v := by
  have : Set.InjOn f (Rp : Set ℕ) := by
    apply Finset.injOn_of_card_image_eq
    apply le_antisymm Finset.card_image_le
    have a : Finset.range 6 ⊆ Rp.image f := by
      intro b hb
      obtain ⟨u, hu, e⟩ := q4 p s b (Finset.mem_range.1 hb)
      exact Finset.mem_image.2 ⟨u, hu, e⟩
    exact (show Rp.card ≤ (Finset.range 6).card by decide).trans (Finset.card_le_card a)
  exact fun u hu v hv e => this (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) e

def i3 (a b c x : ℕ) : Bool := Nat.beq x a || (Nat.beq x b || Nat.beq x c)

def kc (p u : ℕ) : Bool := F.any fun e => (i3 p u (pn u) e.a && (i3 p u (pn u) e.b &&
  i3 p u (pn u) e.c)) && [0, 1, 2, 3, 7, 9].any fun v => !Nat.beq v u && (!Nat.beq v (ro p) &&
    (i3 v v (pn v) e.x && (i3 v v (pn v) e.y && i3 v v (pn v) e.z)))

def kb : Bool := (List.range 13).all fun p => Nat.beq p 4 ||
  [0, 1, 2, 3, 7, 9].all fun u => Nat.beq u (ro p) || kc p u

theorem kbt : kb = true := by decide +kernel

theorem i3s {a b c x : ℕ} (k : i3 a b c x = true) : x = a ∨ x = b ∨ x = c := by
  simp only [i3, Bool.or_eq_true] at k
  exact k.imp Nat.eq_of_beq_eq_true (Or.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true)

theorem n0 {a b : ℕ} (k : (!Nat.beq a b) = true) : a ≠ b := by
  intro e
  rw [e1 e] at k
  exact Bool.false_ne_true k

theorem Rl' {u : ℕ} (hu : u ∈ Rp) : u ∈ [0, 1, 2, 3, 7, 9] := by
  simpa [Rp] using hu

theorem q6 (p : Pe f) (s : Su f) {i b : ℕ} (hi : i < 13) (n : i ≠ 4) (hb : b < 6)
    (nb : b ≠ f i) : Bd (Function.update f i b) := by
  obtain ⟨u, hu, e⟩ := q4 p s b hb
  have k := kbt
  simp only [kb, List.all_eq_true, List.mem_range] at k
  have k := k i hi
  rw [e0 n, Bool.false_or, List.all_eq_true] at k
  have k := k u (Rl' hu)
  have nu : u ≠ ro i := fun z => nb (by rw [← e, z, ← q1 p i hi n])
  rw [e0 nu, Bool.false_or] at k
  obtain ⟨o, ho, k⟩ := List.any_eq_true.1 k
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at k
  obtain ⟨⟨ka, kb', kc'⟩, k⟩ := k
  obtain ⟨v, hv, k⟩ := List.any_eq_true.1 k
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at k
  obtain ⟨vu, vi', kx, ky, kz⟩ := k
  have hv' : v ∈ Rp := by simpa [Rp] using hv
  have w : ∀ t ∈ Rp, t ≠ ro i → ∀ x, x = t ∨ x = pn t → Function.update f i b x = f t := by
    intro t ht nt x hx
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r2 t ht
    rcases hx with r | r
    · have : x ≠ i := fun z => nt (by rw [← z, r, a3])
      rw [Function.update_of_ne this, r]
    · have : x ≠ i := fun z => nt (by rw [← z, r, a6])
      rw [Function.update_of_ne this, r, q1 p _ a4 a5, a6]
  have w1 : ∀ x, i3 i u (pn u) x = true → Function.update f i b x = b := by
    intro x hx
    rcases i3s hx with r | r | r
    · rw [r, Function.update_self]
    · rw [w u hu nu x (Or.inl r), e]
    · rw [w u hu nu x (Or.inr r), e]
  have w2 : ∀ x, i3 v v (pn v) x = true → Function.update f i b x = f v := by
    intro x hx
    rcases i3s hx with r | r | r
    · exact w v hv' (n0 vi') x (Or.inl r)
    · exact w v hv' (n0 vi') x (Or.inl r)
    · exact w v hv' (n0 vi') x (Or.inr r)
  refine ⟨o, ho, ?_, ?_, ?_, ?_⟩
  · rw [w1 _ ka, w1 _ kb']
  · rw [w1 _ ka, w1 _ kc']
  · rw [w2 _ kx, w2 _ ky]
  · rw [w2 _ kz, w1 _ ka, ← e]
    exact fun z => n0 vu (q5 p s v hv' u hu z)

theorem q7 (p : Pe f) (p' : Pe h) (s : Su f) (s' : Su h) (l : ∀ p, f p < 6)
    (c : Cf S 6 (Pf f)) (c' : Cf S 6 (Pf h)) : Rb S 6 (Pf f) (Pf h) := by
  obtain ⟨u, hu, e⟩ := q2 p'
  have u4 := (r2 u hu).2.1
  have k : Pf h = Pf (Function.update f 4 (f u)) := by
    have ha : ∀ i, i < 13 → ∃ t ∈ Rp, h i = h t ∧ Function.update f 4 (f u) i = f t := by
      intro i hi
      by_cases n : i = 4
      · exact ⟨u, hu, by rw [n, e], by rw [n, Function.update_self]⟩
      · exact ⟨ro i, r1 i hi n, q1 p' i hi n, by rw [Function.update_of_ne n]; exact q1 p i hi n⟩
    refine ke (fun j => ?_) s' fun i hi j hj => ?_
    · by_cases n : j = 4
      · rw [n, Function.update_self]
        exact l u
      · rw [Function.update_of_ne n]
        exact l j
    · obtain ⟨t, ht, a1, a2⟩ := ha i hi
      obtain ⟨t', ht', b1, b2⟩ := ha j hj
      rw [a1, a2, b1, b2]
      constructor
      · intro z
        rw [q5 p' s' t ht t' ht' z]
      · intro z
        rw [q5 p s t ht t' ht' z]
  have c2 := c'
  rw [k] at c2
  rw [k]
  exact mv (by omega) (l u) l c c2

theorem q8 (p : Pe f) (l : ∀ p, f p < 6) (c : Cf S 6 (Pf f)) {Q : Finset (Finset (E 3))}
    (cQ : Cf S 6 Q) (m : Mv (Pf f) Q) : ∃ h : ℕ → ℕ, (∀ p, h p < 6) ∧ Pe h ∧ Pf h = Q := by
  have s := cf_u c
  obtain ⟨R, A, B, x, xA, xB, e1', e2'⟩ := m
  have a1 : insert x A ∈ Pf f := by
    rw [e1']
    exact Finset.mem_insert_self _ _
  have b1 : B ∈ Pf f := by
    rw [e1']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨i, hi, rfl⟩ := S_m.1 (cf_s c a1 (Finset.mem_insert_self x A))
  obtain ⟨a, ha, a2⟩ := Pm.1 a1
  obtain ⟨b, hb, b2⟩ := Pm.1 b1
  have fa : f i = a := (bm hi).1 (by rw [a2]; exact Finset.mem_insert_self _ _)
  have nb : b ≠ f i := by
    intro z
    apply xB
    rw [← b2]
    exact (bm hi).2 z.symm
  let h := Function.update f i b
  have hl : ∀ p, h p < 6 := by
    intro j
    show Function.update f i b j < 6
    by_cases n : j = i
    · rw [n, Function.update_self]
      exact hb
    · rw [Function.update_of_ne n]
      exact l j
  have h1 : ∀ d j, j < 13 → (y j ∈ bk h d ↔ if j = i then b = d else y j ∈ bk f d) := by
    intro d j hj
    rw [bm hj, bm hj]
    show Function.update f i b j = d ↔ _
    by_cases n : j = i
    · rw [ite_eq_left n, n, Function.update_self]
    · rw [ite_eq_right n, Function.update_of_ne n]
  have ex : ∀ X Y : Finset (E 3), X ⊆ S → Y ⊆ S → (∀ j, j < 13 → (y j ∈ X ↔ y j ∈ Y)) → X = Y := by
    intro X Y hX hY z
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := S_m.1 (hX hx)
      exact (z j hj).1 hx
    · intro hx
      obtain ⟨j, hj, rfl⟩ := S_m.1 (hY hx)
      exact (z j hj).2 hx
  have bS : ∀ d, bk h d ⊆ S := by
    intro d x hx
    obtain ⟨j, hj, _, r⟩ := pa_mem.1 hx
    exact S_m.2 ⟨j, hj, r⟩
  have AQ : A ∈ Q := by
    rw [e2']
    exact Finset.mem_insert_self _ _
  have BQ : insert (y i) B ∈ Q := by
    rw [e2']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have sub : ∀ d, d < 6 → bk h d ∈ Q := by
    intro d hd
    by_cases da : d = a
    · have : bk h d = A := by
        refine ex _ _ (bS d) (fun x hx => cf_s cQ AQ hx) fun j hj => ?_
        rw [h1 d j hj]
        by_cases n : j = i
        · rw [ite_eq_left n, n]
          exact ⟨fun z => absurd (by omega) nb, fun z => absurd z xA⟩
        · rw [ite_eq_right n, da, a2, Finset.mem_insert]
          exact ⟨fun z => z.resolve_left fun z => n (yi hj hi z), Or.inr⟩
      rw [this]
      exact AQ
    by_cases db : d = b
    · have : bk h d = insert (y i) B := by
        refine ex _ _ (bS d) (fun x hx => cf_s cQ BQ hx) fun j hj => ?_
        rw [h1 d j hj]
        by_cases n : j = i
        · rw [ite_eq_left n, n]
          exact ⟨fun _ => Finset.mem_insert_self _ _, fun _ => db.symm⟩
        · rw [ite_eq_right n, db, b2, Finset.mem_insert]
          exact ⟨Or.inr, fun z => z.resolve_left fun z => n (yi hj hi z)⟩
      rw [this]
      exact BQ
    · have r : bk f d ∈ R := by
        have : bk f d ∈ Pf f := Pm.2 ⟨d, hd, rfl⟩
        rw [e1', Finset.mem_insert, Finset.mem_insert, ← a2, ← b2] at this
        rcases this with z | z | z
        · exact absurd (bj s hd z) da
        · exact absurd (bj s hd z) db
        · exact z
      have rQ : bk f d ∈ Q := by
        rw [e2']
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem r)
      have : bk h d = bk f d := by
        refine ex _ _ (bS d) (fun x hx => cf_s cQ rQ hx) fun j hj => ?_
        rw [h1 d j hj]
        by_cases n : j = i
        · rw [ite_eq_left n, n, bm hi]
          exact ⟨fun z => absurd z.symm db, fun z => absurd (z.symm.trans fa) da⟩
        · rw [ite_eq_right n]
      rw [this]
      exact rQ
  have sh : Su h := by
    intro d hd
    obtain ⟨x, hx⟩ := cQ.a _ (sub d hd)
    obtain ⟨j, hj, e, _⟩ := pa_mem.1 hx
    exact ⟨j, hj, e⟩
  have PQ : Pf h = Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro X hX
      obtain ⟨d, hd, rfl⟩ := Pm.1 hX
      exact sub d hd
    · rw [Pc sh, cQ.d]
  refine ⟨h, hl, ?_, PQ⟩
  by_cases n : i = 4
  · obtain ⟨u, hu, e⟩ := q4 p s b hb
    have u4 := (r2 u hu).2.1
    have k : ∀ j, j ≠ 4 → h j = f j := fun j hj => Function.update_of_ne (by omega) _ _
    refine q3 (fun j hj z => ?_) ⟨u, hu, ?_⟩
    · rw [k j z, k _ (r2 _ (r1 j hj z)).2.1]
      exact q1 p j hj z
    · rw [k u u4, e, ← n]
      exact Function.update_self _ _ _
  · refine absurd (q6 p s hi n hb nb) (cf_b hl ?_)
    rw [PQ]
    exact cQ

end

end PG.Sv
