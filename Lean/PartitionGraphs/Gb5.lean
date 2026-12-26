import PartitionGraphs.Gb4

namespace PG.Gb

noncomputable section

theorem fin {ι : Type} [Fintype ι] {d k N : ℕ} {p : ι → E d} {c o w : ι → Fin k}
    {f : Fin k → Fin k → E d →ₗ[ℝ] ℝ} {g : Fin k → Fin k → ℝ} {a : ι → ℝ}
    (h : Ct p c o w f g a) (hk : 2 ≤ k) (hN : Fintype.card ι = N) :
    ∃ (x : Fin N → E d) (c' : Fin N → Fin k), Ws d N k x c' ∧ ∀ i j, i ≠ j →
      (∀ t, c' t = i → f j i (x t) < -g j i) ∧ ∀ t, c' t = j → -g j i < f j i (x t) := by
  obtain ⟨x, h1, h2⟩ := ws h
  let q : Fin N ≃ ι := (Fintype.equivFinOfCardEq hN).symm
  have h3 : ∀ i j, i ≠ j → (∀ t, c (q t) = i → f j i (x (q t)) < -g j i) ∧
      ∀ t, c (q t) = j → -g j i < f j i (x (q t)) := fun i j r =>
    ⟨fun t => (h1 i j r).1 (q t), fun t => (h1 i j r).2 (q t)⟩
  refine ⟨x ∘ q, c ∘ q, ⟨?_, ?_, ?_⟩, h3⟩
  · intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin k, i ≠ j := by
      by_cases l : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun e => by
          have := congrArg Fin.val e
          simp only at this
          omega⟩
      · exact ⟨⟨0, by omega⟩, fun e => l (congrArg Fin.val e)⟩
    have n : (T c o i j).Nonempty := by
      by_contra n
      rw [Finset.not_nonempty_iff_eq_empty] at n
      have := h.a1 i j hj
      rw [n, Finset.sum_empty] at this
      exact zero_ne_one this
    obtain ⟨t, ht⟩ := n
    exact ⟨q.symm t, by simpa using (mT.1 ht).1⟩
  · intro i j r
    exact ⟨f j i, -g j i, h3 i j r⟩
  · intro t j r _
    obtain ⟨b, u, v, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2 (q t) j r
    refine ⟨b, u ∘ q, v ∘ q, b1, fun s => b2 _, fun s => b3 _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases b4 (q s) hs with e | e
      · exact Or.inl (q.injective e)
      · exact Or.inr e
    · intro s hs
      exact ⟨fun e => (b5 (q s) hs).1 (congrArg q e), (b5 (q s) hs).2⟩
    · rw [← b6]
      exact Equiv.sum_comp q u
    · rw [← b7]
      exact Equiv.sum_comp q v
    · have e1 := Equiv.sum_comp q fun s => u s • x s
      have e2 := Equiv.sum_comp q fun s => v s • x s
      show ∑ s, u (q s) • x (q s) = ∑ s, v (q s) • x (q s)
      rw [e1, e2, b8]
    · rw [← b9]
      congr 1
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨q s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨q.symm s, ?_, ?_⟩
        · show u (q (q.symm s)) ≠ 0 ∨ v (q (q.symm s)) ≠ 0
          rw [Equiv.apply_symm_apply]
          exact hs
        · show x (q (q.symm s)) = x s
          rw [Equiv.apply_symm_apply]

theorem Cd.w {d k N : ℕ} (h : Cd d k N) (hk : 2 ≤ k) :
    ∃ (x : Fin N → E d) (c : Fin N → Fin k), Ws d N k x c := by
  obtain ⟨ι, i, p, c, o, w, f, g, a, n, q⟩ := h
  obtain ⟨x, c', r, _⟩ := fin q hk n
  exact ⟨x, c', r⟩

theorem Ce.w {d k N : ℕ} (h : Ce d k N) (hk : 2 ≤ k) :
    ∃ (x : Fin N → E d) (c : Fin N → Fin k), Ws d N k x c ∧ Lz d N k x c := by
  obtain ⟨ι, i, p, c, o, w, f, g, a, n, q, e, e0, e1⟩ := h
  obtain ⟨x, c', r, s⟩ := fin q hk n
  exact ⟨x, c', r, e, e0, fun i j l => ⟨f j i, -g j i, e1 j i, s i j l⟩⟩

theorem mor {m k N : ℕ} (h : Cd m k N) : ∀ r, Ce (m + r + 1) k (N + (r + 1) * Fintype.card (Z k))
  | 0 => by
    have := up h
    rwa [zero_add, one_mul]
  | r + 1 => by
    have := up (mor h r).d
    have a : N + (r + 1 + 1) * Fintype.card (Z k) =
        N + (r + 1) * Fintype.card (Z k) + Fintype.card (Z k) := by ring
    rw [a]
    exact this

end

end PG.Gb
