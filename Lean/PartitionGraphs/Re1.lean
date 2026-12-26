import PartitionGraphs.Whole

namespace PG.Re

theorem e5 (k k' : ℕ) (h : 6 ≤ k) (h' : k < k') :
    ∃ S : Finset (Fin (k.choose 2) → ℝ), k' < S.card ∧ Gq S ∧
      (∃ P, (Gr S k').IsIsolated P) ∧
      ∃ p, Gn S p ∧ ∃ P, (Gp S k' p).IsIsolated P := by
  have a : 15 ≤ k.choose 2 := (by decide : 15 ≤ Nat.choose 6 2).trans (Nat.choose_le_choose 2 h)
  obtain ⟨S, p, s, g, n, ⟨i, _⟩, j, _⟩ := w810 (k.choose 2) k' (by omega)
  exact ⟨S, s, g, j, p, n, i⟩

theorem e6 (d j k : ℕ) (hd : 2 ≤ d) (hj : 2 ≤ j) (h : j ≤ k) :
    (Uf d k → Uf d j) ∧ (Ur d k → Ur d j) ∧ (Un d k → Un d j) := by
  rw [h1 d k hd (hj.trans h), h1 d j hd hj, h2 d k hd (hj.trans h), h2 d j hd hj,
    h3 d k hd (hj.trans h), h3 d j hd hj]
  omega

end PG.Re
