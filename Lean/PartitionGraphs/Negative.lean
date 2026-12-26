import PartitionGraphs.Data

namespace PG

set_option maxRecDepth 100000

theorem a4 : ck 4 26 4 (tb 4 T4) (gc C4) W4 N4 = true := by decide +kernel

theorem a5 : ck 3 40 5 (tb 3 T5) (gc C5) W5 N5 = true := by decide +kernel

theorem a6 : ck 3 18 6 (tb 3 T6) (gc C6) W6 N6 = true := by decide +kernel

theorem e6 : ce 3 18 6 (tb 3 T6) (gc C6) Z6 M6 = true := by decide +kernel

theorem x4 : tw 4 26 (tb 4 T4) (gc C4) 0 0 1 = true := by decide +kernel

theorem y4 : tw 4 26 (tb 4 T4) (gc C4) 1 2 3 = true := by decide +kernel

theorem x5 : tw 3 40 (tb 3 T5) (gc C5) 0 0 1 = true := by decide +kernel

theorem y5 : tw 3 40 (tb 3 T5) (gc C5) 1 8 9 = true := by decide +kernel

theorem x6 : tw 3 18 (tb 3 T6) (gc C6) 0 0 1 = true := by decide +kernel

theorem y6 : tw 3 18 (tb 3 T6) (gc C6) 1 3 4 = true := by decide +kernel

theorem b4 (d : ℕ) (h : 4 ≤ d) : Bad d 4 4 :=
  tab h (by norm_num) (tb0 4 T4) a4 x4 y4

theorem b5 (d : ℕ) (h : 3 ≤ d) : Bad d 3 5 :=
  tab h (by norm_num) (tb0 3 T5) a5 x5 y5

theorem b6 (d k : ℕ) (h : 3 ≤ d) (g : 6 ≤ k) : Bad d 3 k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le g
  exact fam h (by norm_num) (by norm_num) (tb0 3 T6) a6 e6 x6 y6 r

theorem b7 (d k : ℕ) (h : 3 ≤ d) (g : 5 ≤ k) : Bad d 3 k := by
  rcases Nat.eq_or_lt_of_le g with e | e
  · rw [← e]
    exact b5 d h
  · exact b6 d k h e

theorem n1 (d k : ℕ) (h : (3 ≤ d ∧ 5 ≤ k) ∨ (4 ≤ d ∧ k = 4)) :
    ∃ S : Finset (Fin d → ℝ), k < S.card ∧ (∃ P, (G S k).IsIsolated P) ∧
      ¬(G S k).Connected := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact u1 (b7 d k a b)
  · rw [b]
    exact u1 (b4 d a)

theorem n2 (d k : ℕ) (h : (4 ≤ d ∧ 5 ≤ k) ∨ (5 ≤ d ∧ k = 4)) :
    ∃ (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ), k < S.card ∧ Gn S p ∧
      ((∃ P, (Gp S k p).IsIsolated P) ∧ ¬(Gp S k p).Connected) ∧
      (∃ P, (Gr S k).IsIsolated P) ∧ ¬(Gr S k).Connected := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact u2 (m := 3) (by omega) (b7 d k (by omega) b)
  · rw [b]
    exact u2 (m := 4) (by omega) (b4 d (by omega))

end PG
