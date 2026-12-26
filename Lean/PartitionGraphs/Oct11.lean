import PartitionGraphs.Oct10
import PartitionGraphs.Ni4

namespace PG.Oct

noncomputable section

def Pf (f : ℕ → ℕ) : Finset (Finset (E 3)) := (Finset.range 4).image (bk f)

variable {f h : ℕ → ℕ}

theorem Pm {X : Finset (E 3)} : X ∈ Pf f ↔ ∃ a, a < 4 ∧ bk f a = X := by
  unfold Pf
  rw [Finset.mem_image]
  exact exists_congr fun a => and_congr_left' Finset.mem_range

theorem bm {i a : ℕ} (hi : i < 8) : y i ∈ bk f a ↔ f i = a := by
  constructor
  · intro k
    obtain ⟨j, hj, e, r⟩ := pa_mem.1 k
    rw [← yi hj hi r]
    exact e
  · intro e
    exact pa_mem.2 ⟨i, hi, e, rfl⟩

theorem bj (s : Su f) {a b : ℕ} (ha : a < 4) (e : bk f a = bk f b) : a = b := by
  obtain ⟨i, hi, r⟩ := s a ha
  have k := (bm hi).2 r
  rw [e] at k
  exact r.symm.trans ((bm hi).1 k)

theorem Pc (s : Su f) : (Pf f).card = 4 := by
  unfold Pf
  rw [Finset.card_image_of_injOn fun a ha b _ e =>
    bj s (Finset.mem_range.1 (Finset.mem_coe.1 ha)) e, Finset.card_range]

theorem Pl : (Pf f).card ≤ 4 := Finset.card_image_le.trans (Finset.card_range 4).le

theorem cf_f (l : ∀ p, f p < 4) (s : Su f) (n : ¬Bd f) : Cf S 4 (Pf f) := by
  refine ⟨fun A hA => ?_, fun A hA B hB k => ?_, ?_, Pc s⟩
  · obtain ⟨a, ha, rfl⟩ := Pm.1 hA
    obtain ⟨i, hi, r⟩ := s a ha
    exact ⟨y i, (bm hi).2 r⟩
  · obtain ⟨a, _, rfl⟩ := Pm.1 hA
    obtain ⟨b, _, rfl⟩ := Pm.1 hB
    by_contra z
    exact n (id' (fun e => k (by rw [e])) z)
  · ext x
    rw [Finset.mem_biUnion, S_m]
    constructor
    · rintro ⟨X, hX, hx⟩
      obtain ⟨a, _, rfl⟩ := Pm.1 hX
      obtain ⟨i, hi, _, r⟩ := pa_mem.1 hx
      exact ⟨i, hi, r⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨bk f (f i), Pm.2 ⟨_, l i, rfl⟩, (bm hi).2 rfl⟩

theorem cf_u (c : Cf S 4 (Pf f)) : Su f := by
  intro b hb
  obtain ⟨x, hx⟩ := c.a _ (Pm.2 ⟨b, hb, rfl⟩)
  obtain ⟨i, hi, e, _⟩ := pa_mem.1 hx
  exact ⟨i, hi, e⟩

theorem cf_b (l : ∀ p, f p < 4) (c : Cf S 4 (Pf f)) : ¬Bd f := by
  rintro ⟨e, he, v⟩
  refine ia he v (c.b _ (Pm.2 ⟨_, l _, rfl⟩) _ (Pm.2 ⟨_, l _, rfl⟩) fun k => ?_)
  exact v.2.2.2 (bj (cf_u c) (l _) k).symm

theorem ke (l' : ∀ p, h p < 4) (s : Su f)
    (k : ∀ i, i < 8 → ∀ j, j < 8 → (f i = f j ↔ h i = h j)) : Pf f = Pf h := by
  apply Finset.eq_of_subset_of_card_le
  · intro X hX
    obtain ⟨a, ha, rfl⟩ := Pm.1 hX
    obtain ⟨i, hi, r⟩ := s a ha
    refine Pm.2 ⟨h i, l' i, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, e, rfl⟩ := pa_mem.1 hx
      exact (bm hj).2 (((k j hj i hi).2 e).trans r)
    · intro hx
      obtain ⟨j, hj, e, rfl⟩ := pa_mem.1 hx
      exact (bm hj).2 ((k j hj i hi).1 (e.trans r.symm))
  · rw [Pc s]
    exact Pl

theorem kf (l : ∀ p, f p < 4) (e : Pf f = Pf h) {i j : ℕ} (hi : i < 8) (hj : j < 8)
    (r : f i = f j) : h i = h j := by
  have a : bk f (f i) ∈ Pf h := by
    rw [← e]
    exact Pm.2 ⟨_, l i, rfl⟩
  obtain ⟨c, _, u⟩ := Pm.1 a
  have k1 : y i ∈ bk f (f i) := (bm hi).2 rfl
  have k2 : y j ∈ bk f (f i) := (bm hj).2 r.symm
  rw [← u] at k1 k2
  exact ((bm hi).1 k1).trans ((bm hj).1 k2).symm

theorem dc {n : ℕ} (c : Cn f n) : ∀ k p b, p < n → f p = b + k → ∃ q, q ≤ p ∧ f q = b := by
  intro k
  induction k with
  | zero =>
    intro p b _ e
    exact ⟨p, le_rfl, e⟩
  | succ k ih =>
    intro p b hp e
    obtain ⟨r, r1, r2⟩ := c p hp (b + k) (by omega)
    obtain ⟨q, q1, q2⟩ := ih r b (by omega) r2
    exact ⟨q, by omega, q2⟩

theorem uq (l : ∀ p, f p < 4) (l' : ∀ p, h p < 4) (c : Cn f 8) (c' : Cn h 8)
    (e : Pf f = Pf h) : ∀ p, p < 8 → f p = h p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rcases lt_trichotomy (f p) (h p) with g | g | g
    · obtain ⟨q, q1, q2⟩ := dc c' (h p - f p) p (f p) hp (by omega)
      rcases Nat.lt_or_eq_of_le q1 with r | r
      · have := kf l e (by omega) hp ((ih q r (by omega)).trans q2)
        omega
      · rw [r] at q2
        omega
    · exact g
    · obtain ⟨q, q1, q2⟩ := dc c (f p - h p) p (h p) hp (by omega)
      rcases Nat.lt_or_eq_of_le q1 with r | r
      · have := kf l' e.symm (by omega) hp ((ih q r (by omega)).symm.trans q2)
        omega
      · rw [r] at q2
        omega

variable {p b : ℕ}
theorem forward (hp : p < 8) (hb : b < 4) (l : ∀ p, f p < 4) (_c : Cf S 4 (Pf f))
    (n : f p ≠ b) : Mv (Pf f) (Pf (Function.update f p b)) := by
  have e := Ne.symm n
  refine ⟨(((Finset.range 4).erase (f p)).erase b).image (bk f),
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
    have r' : (((Finset.range 4).erase (f p)).erase b).image (bk f) =
        (((Finset.range 4).erase (f p)).erase b).image (bk (Function.update f p b)) := by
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


theorem backward (l : ∀ p, f p < 4) (c : Cf S 4 (Pf f)) {Q : Finset (Finset (E 3))}
    (cQ : Cf S 4 Q) (m : Mv (Pf f) Q) :
    ∃ i b, i < 8 ∧ b < 4 ∧ f i ≠ b ∧ Pf (Function.update f i b) = Q := by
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
  have hl : ∀ p, h p < 4 := by
    intro j
    show Function.update f i b j < 4
    by_cases n : j = i
    · rw [n, Function.update_self]
      exact hb
    · rw [Function.update_of_ne n]
      exact l j
  have h1 : ∀ d j, j < 8 → (y j ∈ bk h d ↔ if j = i then b = d else y j ∈ bk f d) := by
    intro d j hj
    rw [bm hj, bm hj]
    show Function.update f i b j = d ↔ _
    by_cases n : j = i
    · rw [ite_eq_left n, n, Function.update_self]
    · rw [ite_eq_right n, Function.update_of_ne n]
  have ex : ∀ X Y : Finset (E 3), X ⊆ S → Y ⊆ S → (∀ j, j < 8 → (y j ∈ X ↔ y j ∈ Y)) → X = Y := by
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
  have sub : ∀ d, d < 4 → bk h d ∈ Q := by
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
end PG.Oct
