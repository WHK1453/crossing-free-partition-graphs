import PartitionGraphs.Re1
import PartitionGraphs.Re3
import PartitionGraphs.Re4
import PartitionGraphs.Re5
import PartitionGraphs.Re6
import PartitionGraphs.Re8

namespace PG.Re

noncomputable def D4 (n : ℕ) : ℕ :=
  sSup {m | ∃ S : Finset (Fin 3 → ℝ), S.card = n ∧ ∃ P Q, (G S 4).dist P Q = m}

theorem e1' (n : ℕ) (h : 4 ≤ n) : 3 * (n - 4) ≤ D4 n ∧ D4 n ≤ 13 * (n - 4) := by
  have b : ∀ m ∈ {m | ∃ S : Finset (Fin 3 → ℝ), S.card = n ∧ ∃ P Q, (G S 4).dist P Q = m},
      m ≤ 13 * (n - 4) := by
    rintro m ⟨S, rfl, P, Q, rfl⟩
    exact (w12 S h).2.1 P Q
  obtain ⟨S, s, _, _, _, P, Q, e⟩ := e1 n h
  have i : 3 * (n - 4) ∈
      {m | ∃ S : Finset (Fin 3 → ℝ), S.card = n ∧ ∃ P Q, (G S 4).dist P Q = m} :=
    ⟨S, s, P, Q, e⟩
  exact ⟨le_csSup ⟨_, b⟩ i, csSup_le ⟨_, i⟩ b⟩

end PG.Re
