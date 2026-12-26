import PartitionGraphs.Sv11

namespace PG.Sv

noncomputable section

def mi (B : Finset (E 3)) : ℕ := sInf {i | i < 13 ∧ y i ∈ B}

theorem ef {P : Finset (Finset (E 3))} (c : Cf S 6 P) :
    ∃ f : ℕ → ℕ, (∀ p, f p < 6) ∧ Cn f 13 ∧ Pf f = P := by
  have m1 : ∀ B ∈ P, mi B < 13 ∧ y (mi B) ∈ B := by
    intro B hB
    obtain ⟨x, hx⟩ := c.a B hB
    obtain ⟨i, hi, rfl⟩ := S_m.1 (cf_s c hB hx)
    exact Nat.sInf_mem (s := {i | i < 13 ∧ y i ∈ B}) ⟨i, hi, hx⟩
  have m2 : ∀ B i, i < 13 → y i ∈ B → mi B ≤ i := fun B i hi hx =>
    Nat.sInf_le (s := {i | i < 13 ∧ y i ∈ B}) ⟨hi, hx⟩
  have m3 : ∀ B ∈ P, ∀ B' ∈ P, mi B = mi B' → B = B' := by
    intro B hB B' hB' e
    refine cf_q c hB hB' (m1 B hB).2 ?_
    rw [e]
    exact (m1 B' hB').2
  have hM : (P.image mi).card = 6 := by
    rw [Finset.card_image_of_injOn fun B hB B' hB' e =>
      m3 B (Finset.mem_coe.1 hB) B' (Finset.mem_coe.1 hB') e, c.d]
  have e1 : ∀ k : Fin 6, ∃ B ∈ P, mi B = (P.image mi).orderEmbOfFin hM k := fun k =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hM k)
  have e2 : ∀ B ∈ P, ∃ k : Fin 6, (P.image mi).orderEmbOfFin hM k = mi B := by
    intro B hB
    have : mi B ∈ Finset.univ.map ((P.image mi).orderEmbOfFin hM).toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
      exact Finset.mem_image_of_mem _ hB
    obtain ⟨k, _, r⟩ := Finset.mem_map.1 this
    exact ⟨k, r⟩
  generalize (P.image mi).orderEmbOfFin hM = e at *
  have fx : ∀ i, ∃ n, n < 6 ∧ (i < 13 → ∃ B ∈ P, ∃ k : Fin 6, y i ∈ B ∧ e k = mi B ∧ n = k.1) := by
    intro i
    by_cases hi : i < 13
    · obtain ⟨B, hB, r⟩ := cf_x c (S_m.2 ⟨i, hi, rfl⟩)
      obtain ⟨k, hk⟩ := e2 B hB
      exact ⟨k.1, k.2, fun _ => ⟨B, hB, k, r, hk, rfl⟩⟩
    · exact ⟨0, by omega, fun h => absurd h hi⟩
  choose f f1 f2 using fx
  have f3 : ∀ i, i < 13 → ∀ B ∈ P, y i ∈ B → ∀ k : Fin 6, e k = mi B → f i = k.1 := by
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
      obtain ⟨B, hB, r⟩ := e1 ⟨a, ha⟩
      have : bk f a = B := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi, u, rfl⟩ := pa_mem.1 hx
          obtain ⟨B', hB', k, r', hk, o⟩ := f2 i hi
          have w : k = ⟨a, ha⟩ := Fin.ext (o.symm.trans u)
          rw [w, ← r] at hk
          rw [m3 B hB B' hB' hk]
          exact r'
        · intro hx
          obtain ⟨i, hi, rfl⟩ := S_m.1 (cf_s c hB hx)
          exact (bm hi).2 (f3 i hi B hB hx ⟨a, ha⟩ r.symm)
      rw [this]
      exact hB
    · rw [Pc su, c.d]

end

end PG.Sv
