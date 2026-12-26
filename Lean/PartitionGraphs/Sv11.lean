import PartitionGraphs.Sv10
import PartitionGraphs.Ni4

namespace PG.Sv

noncomputable section

def Pf (f : ℕ → ℕ) : Finset (Finset (E 3)) := (Finset.range 6).image (bk f)

variable {f h : ℕ → ℕ}

theorem Pm {X : Finset (E 3)} : X ∈ Pf f ↔ ∃ a, a < 6 ∧ bk f a = X := by
  unfold Pf
  rw [Finset.mem_image]
  exact exists_congr fun a => and_congr_left' Finset.mem_range

theorem bm {i a : ℕ} (hi : i < 13) : y i ∈ bk f a ↔ f i = a := by
  constructor
  · intro k
    obtain ⟨j, hj, e, r⟩ := pa_mem.1 k
    rw [← yi hj hi r]
    exact e
  · intro e
    exact pa_mem.2 ⟨i, hi, e, rfl⟩

theorem bj (s : Su f) {a b : ℕ} (ha : a < 6) (e : bk f a = bk f b) : a = b := by
  obtain ⟨i, hi, r⟩ := s a ha
  have k := (bm hi).2 r
  rw [e] at k
  exact r.symm.trans ((bm hi).1 k)

theorem Pc (s : Su f) : (Pf f).card = 6 := by
  unfold Pf
  rw [Finset.card_image_of_injOn fun a ha b _ e =>
    bj s (Finset.mem_range.1 (Finset.mem_coe.1 ha)) e, Finset.card_range]

theorem Pl : (Pf f).card ≤ 6 := Finset.card_image_le.trans (Finset.card_range 6).le

theorem cf_f (l : ∀ p, f p < 6) (s : Su f) (n : ¬Bd f) : Cf S 6 (Pf f) := by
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

theorem cf_u (c : Cf S 6 (Pf f)) : Su f := by
  intro b hb
  obtain ⟨x, hx⟩ := c.a _ (Pm.2 ⟨b, hb, rfl⟩)
  obtain ⟨i, hi, e, _⟩ := pa_mem.1 hx
  exact ⟨i, hi, e⟩

theorem cf_b (l : ∀ p, f p < 6) (c : Cf S 6 (Pf f)) : ¬Bd f := by
  rintro ⟨e, he, v⟩
  refine ia he v (c.b _ (Pm.2 ⟨_, l _, rfl⟩) _ (Pm.2 ⟨_, l _, rfl⟩) fun k => ?_)
  exact v.2.2.2 (bj (cf_u c) (l _) k).symm

theorem ke (l' : ∀ p, h p < 6) (s : Su f)
    (k : ∀ i, i < 13 → ∀ j, j < 13 → (f i = f j ↔ h i = h j)) : Pf f = Pf h := by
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

theorem kf (l : ∀ p, f p < 6) (e : Pf f = Pf h) {i j : ℕ} (hi : i < 13) (hj : j < 13)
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

theorem uq (l : ∀ p, f p < 6) (l' : ∀ p, h p < 6) (c : Cn f 13) (c' : Cn h 13)
    (e : Pf f = Pf h) : ∀ p, p < 13 → f p = h p := by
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

theorem mv {p b : ℕ} (hp : p < 13) (hb : b < 6) (l : ∀ p, f p < 6) (c : Cf S 6 (Pf f))
    (c' : Cf S 6 (Pf (Function.update f p b))) :
    Rb S 6 (Pf f) (Pf (Function.update f p b)) := by
  by_cases e : b = f p
  · have : Function.update f p b = f := by rw [e, Function.update_eq_self]
    rw [this]
    exact rb_r c
  refine rb_m c c' ⟨(((Finset.range 6).erase (f p)).erase b).image (bk f),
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

theorem ab : ∀ i j k : Fin 6, i < j → j < k → ∃ a b c : Fin 6, ∀ l : Fin 6,
    l = i ∨ l = j ∨ l = k ∨ l = a ∨ l = b ∨ l = c := by
  decide +kernel

theorem on {a : ℕ} (o : On f a) : ¬1 < (bk f a).card := by
  rw [not_lt, Finset.card_le_one]
  intro u hu v hv
  obtain ⟨i, hi, e, rfl⟩ := pa_mem.1 hu
  obtain ⟨j, hj, e', rfl⟩ := pa_mem.1 hv
  rcases lt_trichotomy i j with g | g | g
  · exact absurd (o i j g hj e e') id
  · rw [g]
  · exact absurd (o j i g hi e' e) id

theorem tn (t : Tr f) : Ni.Nt (Pf f) := by
  obtain ⟨i, j, k, ij, jk, k6, o1, o2, o3⟩ := t
  obtain ⟨a, b, c, r⟩ := ab ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, k6⟩ ij jk
  refine ⟨bk f a.1, bk f b.1, bk f c.1, fun X hX z => ?_⟩
  obtain ⟨m, hm, rfl⟩ := Pm.1 hX
  rcases r ⟨m, hm⟩ with e | e | e | e | e | e <;> have e := congrArg Fin.val e <;>
    simp only at e
  · exact absurd (by rw [← e]; exact z) (on o1)
  · exact absurd (by rw [← e]; exact z) (on o2)
  · exact absurd (by rw [← e]; exact z) (on o3)
  · exact Or.inl (by rw [e])
  · exact Or.inr (Or.inl (by rw [e]))
  · exact Or.inr (Or.inr (by rw [e]))

end

end PG.Sv
