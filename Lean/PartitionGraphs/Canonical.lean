import PartitionGraphs.RotSound
namespace PG.Sv
noncomputable section
variable {f h : ℕ → ℕ} {p b : ℕ}
def first (r : Bool) (B : Finset (E 3)) : ℕ := sInf {i | i < 13 ∧ y (swp r i) ∈ B}

theorem canon (r : Bool) {P : Finset (Finset (E 3))} (c : Cf S 6 P) :
    ∃ f : ℕ → ℕ, (∀ p, f p < 6) ∧ Cn f 13 ∧ Pf (perm r f) = P := by
  have m1 : ∀ B ∈ P, (first r) B < 13 ∧ y (swp r ((first r) B)) ∈ B := by
    intro B hB
    obtain ⟨x, hx⟩ := c.a B hB
    obtain ⟨i, hi, rfl⟩ := S_m.1 (cf_s c hB hx)
    exact Nat.sInf_mem (s := {i | i < 13 ∧ y (swp r i) ∈ B}) ⟨swp r i, sc r hi, by rw [ss]; exact hx⟩
  have m2 : ∀ B i, i < 13 → y (swp r i) ∈ B → (first r) B ≤ i := fun B i hi hx =>
    Nat.sInf_le (s := {i | i < 13 ∧ y (swp r i) ∈ B}) ⟨hi, hx⟩
  have m3 : ∀ B ∈ P, ∀ B' ∈ P, (first r) B = (first r) B' → B = B' := by
    intro B hB B' hB' e
    refine cf_q c hB hB' (m1 B hB).2 ?_
    rw [e]
    exact (m1 B' hB').2
  have hM : (P.image (first r)).card = 6 := by
    rw [Finset.card_image_of_injOn fun B hB B' hB' e =>
      m3 B (Finset.mem_coe.1 hB) B' (Finset.mem_coe.1 hB') e, c.d]
  have e1 : ∀ k : Fin 6, ∃ B ∈ P, (first r) B = (P.image (first r)).orderEmbOfFin hM k := fun k =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hM k)
  have e2 : ∀ B ∈ P, ∃ k : Fin 6, (P.image (first r)).orderEmbOfFin hM k = (first r) B := by
    intro B hB
    have : (first r) B ∈ Finset.univ.map ((P.image (first r)).orderEmbOfFin hM).toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
      exact Finset.mem_image_of_mem _ hB
    obtain ⟨k, _, r⟩ := Finset.mem_map.1 this
    exact ⟨k, r⟩
  generalize (P.image (first r)).orderEmbOfFin hM = e at *
  have fx : ∀ i, ∃ n, n < 6 ∧ (i < 13 → ∃ B ∈ P, ∃ k : Fin 6, y (swp r i) ∈ B ∧ e k = (first r) B ∧ n = k.1) := by
    intro i
    by_cases hi : i < 13
    · obtain ⟨B, hB, r1⟩ := cf_x c (S_m.2 ⟨_, sc r hi, rfl⟩)
      obtain ⟨k, hk⟩ := e2 B hB
      exact ⟨k.1, k.2, fun _ => ⟨B, hB, k, r1, hk, rfl⟩⟩
    · exact ⟨0, by omega, fun h => absurd h hi⟩
  choose f f1 f2 using fx
  have f3 : ∀ i, i < 13 → ∀ B ∈ P, y (swp r i) ∈ B → ∀ k : Fin 6, e k = (first r) B → f i = k.1 := by
    intro i hi B hB r k hk
    obtain ⟨B', hB', k', r', hk', o⟩ := f2 i hi
    have : B' = B := cf_q c hB' hB r' r
    rw [this, ← hk] at hk'
    rw [o, e.injective hk']
  have f4 : ∀ k : Fin 6, e k < 13 ∧ f (e k) = k.1 := by
    intro k
    obtain ⟨B, hB, r⟩ := e1 k
    obtain ⟨u, v⟩ := m1 B hB
    rw [← r]
    exact ⟨u, f3 _ u B hB v k r.symm⟩
  have su : Su f := fun b hb => ⟨e ⟨b, hb⟩, f4 ⟨b, hb⟩⟩
  refine ⟨f, f1, ?_, ?_⟩
  · intro p hp a ha
    obtain ⟨B, hB, k, r, hk, o⟩ := f2 p hp
    have a6 : a < 6 := by
      have := k.2
      omega
    refine ⟨e ⟨a, a6⟩, ?_, (f4 ⟨a, a6⟩).2⟩
    have : e ⟨a, a6⟩ < e k := e.strictMono (Fin.lt_def.2 (by show a < k.1; omega))
    have := m2 B p hp r
    omega
  · apply Finset.eq_of_subset_of_card_le
    · intro X hX
      obtain ⟨a, ha, rfl⟩ := Pm.1 hX
      obtain ⟨B, hB, re⟩ := e1 ⟨a, ha⟩
      have : bk (perm r f) a = B := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi, u, rfl⟩ := pa_mem.1 hx
          obtain ⟨B', hB', k, r', hk, o⟩ := f2 (swp r i) (sc r hi)
          rw [ss] at r'
          have w : k = ⟨a, ha⟩ := Fin.ext (o.symm.trans u)
          rw [w, ← re] at hk
          rw [m3 B hB B' hB' hk]
          exact r'
        · intro hx
          obtain ⟨i, hi, rfl⟩ := S_m.1 (cf_s c hB hx)
          exact (bm hi).2 (f3 _ (sc _ hi) B hB (by rw [ss]; exact hx) ⟨a, ha⟩ re.symm)
      rw [this]
      exact hB
    · rw [Pc ((ps _).1 su), c.d]

theorem unq (r : Bool) (a : ∀ i, f i < 6) (b : ∀ i, h i < 6)
    (c : Cn f 13) (d : Cn h 13) (g : Cf S 6 (Pf (perm r f)))
    (q : Pf (perm r f) = Pf (perm r h)) : ∀ i, i < 13 → f i = h i := by
  apply uq a b c d
  refine ke b ((ps r).2 (cf_u g)) fun i hi j hj => ?_
  have x := kf (f := perm r f) (fun _ => a _) q (sc r hi) (sc r hj)
  have z := kf (f := perm r h) (fun _ => b _) q.symm (sc r hi) (sc r hj)
  simp only [perm,ss] at x z
  exact ⟨x,z⟩

theorem forward (hp : p < 13) (hb : b < 6) (l : ∀ p, f p < 6) (_c : Cf S 6 (Pf f))
    (n : f p ≠ b) : Mv (Pf f) (Pf (Function.update f p b)) := by
  have e := Ne.symm n
  refine ⟨(((Finset.range 6).erase (f p)).erase b).image (bk f),
    bk (Function.update f p b) (f p), bk f b, y p, ?_, ?_, ?_, ?_⟩
  · rw [bm hp, Function.update_self]
    exact e
  · rw [bm hp]
    exact fun k => e k.symm
  · have r : insert (y p) (bk (Function.update f p b) (f p)) = bk f (f p) := by
      ext x
      rw [Finset.mem_insert]
      constructor
      · rintro (k | k)
        · rw [k]
          exact (bm hp).2 rfl
        · obtain ⟨i, hi, u, rfl⟩ := pa_mem.1 k
          refine (bm hi).2 ?_
          by_cases w : i = p
          · rw [w]
          · rw [Function.update_of_ne w] at u
            exact u
      · intro k
        obtain ⟨i, hi, u, rfl⟩ := pa_mem.1 k
        by_cases w : i = p
        · exact Or.inl (by rw [w])
        · exact Or.inr ((bm hi).2 (by rw [Function.update_of_ne w]; exact u))
    rw [r, ← Finset.image_insert, ← Finset.image_insert, Finset.insert_erase
      (Finset.mem_erase.2 ⟨e, Finset.mem_range.2 hb⟩), Finset.insert_erase
      (Finset.mem_range.2 (l p))]
    rfl
  · have r : insert (y p) (bk f b) = bk (Function.update f p b) b := by
      ext x
      rw [Finset.mem_insert]
      constructor
      · rintro (k | k)
        · rw [k]
          exact (bm hp).2 (Function.update_self _ _ _)
        · obtain ⟨i, hi, u, rfl⟩ := pa_mem.1 k
          refine (bm hi).2 ?_
          by_cases w : i = p
          · rw [w, Function.update_self]
          · rw [Function.update_of_ne w]
            exact u
      · intro k
        obtain ⟨i, hi, u, rfl⟩ := pa_mem.1 k
        by_cases w : i = p
        · exact Or.inl (by rw [w])
        · exact Or.inr ((bm hi).2 (by rw [Function.update_of_ne w] at u; exact u))
    have r' : (((Finset.range 6).erase (f p)).erase b).image (bk f) =
        (((Finset.range 6).erase (f p)).erase b).image (bk (Function.update f p b)) := by
      refine Finset.image_congr fun a ha => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 ha)
      have a3 := (Finset.mem_erase.1 a2).1
      ext x
      constructor
      · intro k
        obtain ⟨i, hi, u, rfl⟩ := pa_mem.1 k
        have w : i ≠ p := fun w => a3 (by rw [← u, w])
        exact (bm hi).2 (by rw [Function.update_of_ne w]; exact u)
      · intro k
        obtain ⟨i, hi, u, rfl⟩ := pa_mem.1 k
        have w : i ≠ p := fun w => a1 (by rw [← u, w, Function.update_self])
        exact (bm hi).2 (by rw [Function.update_of_ne w] at u; exact u)
    rw [r, r', ← Finset.image_insert, ← Finset.image_insert, Finset.insert_erase
      (Finset.mem_erase.2 ⟨e, Finset.mem_range.2 hb⟩), Finset.insert_erase
      (Finset.mem_range.2 (l p))]
    rfl


theorem backward (l : ∀ p, f p < 6) (c : Cf S 6 (Pf f)) {Q : Finset (Finset (E 3))}
    (cQ : Cf S 6 Q) (m : Mv (Pf f) Q) :
    ∃ i b, i < 13 ∧ b < 6 ∧ f i ≠ b ∧ Pf (Function.update f i b) = Q := by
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
  exact ⟨i,b,hi,hb,nb.symm,PQ⟩
end
end PG.Sv
