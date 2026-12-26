import PartitionGraphs.Fin
import PartitionGraphs.Fa9
import PartitionGraphs.Fb5
import PartitionGraphs.Vi10
import PartitionGraphs.Pl8
import PartitionGraphs.Ra6
import PartitionGraphs.Rc3
import PartitionGraphs.Ga6
import PartitionGraphs.Gb9
import PartitionGraphs.Gc8
import PartitionGraphs.Ni8
import PartitionGraphs.Hy3
import PartitionGraphs.Hy5

namespace PG

theorem w12 : P12 := p12 p33q

theorem w13 : P13 := q13 pg1 pc4 pc5 pc6

theorem w26' : P26 := q26 pg1 pc4

theorem w72 : P72 := q72 pg1 pc7

theorem w83 : P83 := p83 p81

theorem w84 : P84 := p84

theorem w85 : P85 := p85 p82 p84 p81

theorem w88 : P88 := p88 w85 p86 p84

theorem w89 : P89 := p89 p84 w85 w88

theorem w810 : P810 := q810 (pg2 psc) pc4 pc5 pc6

theorem w811 : P811 := q811 (pg2 psc) pc4 pc5 pc6 p811a w88 w89

theorem w94 : P94 := p94 p33

theorem w41 : P41 := p41

theorem h1 (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) : Un d k ↔ d = 2 ∨ k ≤ 3 ∨ (d = 3 ∧ k = 4) :=
  m1 w83 p23 w12 d k hd hk

theorem h2 (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Uf d k ↔ d = 2 ∨ d = 3 ∨ k ≤ 3 ∨ (d = 4 ∧ k = 4) :=
  m2 w84 w85 w88 d k hd hk

theorem h3 (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Ur d k ↔ d = 2 ∨ d = 3 ∨ k ≤ 3 ∨ (d = 4 ∧ k = 4) :=
  m3 w89 d k hd hk

theorem h4 (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) (h : ¬Un d k) :
    ∃ S : Finset (Fin d → ℝ), Gq S ∧ Iz S ∧ Nb S k := by
  have h' : ¬(d = 2 ∨ k ≤ 3 ∨ (d = 3 ∧ k = 4)) := fun t => h ((h1 d k hd hk).2 t)
  have t : ∃ n, (k = 4 ∧ 4 ≤ d ∧ 6 * (d + 1) ≤ n) ∨ (k = 5 ∧ 3 ≤ d ∧ 10 * (d + 1) ≤ n) ∨
      (6 ≤ k ∧ 3 ≤ d ∧ 2 * k + (d - 3) / 2 + (k - 1) * ((d - 2) / 2) ≤ n) := by
    rcases (by omega : (k = 4 ∧ 4 ≤ d) ∨ (k = 5 ∧ 3 ≤ d) ∨ (6 ≤ k ∧ 3 ≤ d)) with t | t | t
    · exact ⟨_, Or.inl ⟨t.1, t.2, le_rfl⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨t.1, t.2, le_rfl⟩)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨t.1, t.2, le_rfl⟩)⟩
  obtain ⟨n, t⟩ := t
  obtain ⟨S, _, r⟩ := w13 d k n t
  exact ⟨S, r⟩

theorem h5 (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) (h : ¬Uf d k ∨ ¬Ur d k) :
    ∃ (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ), k < S.card ∧ Gq S ∧ Gn S p ∧
      ((∃ P, (Gp S k p).IsIsolated P) ∧ ¬(Gp S k p).Connected) ∧
      (∃ P, (Gr S k).IsIsolated P) ∧ ¬(Gr S k).Connected := by
  have h' : ¬(d = 2 ∨ d = 3 ∨ k ≤ 3 ∨ (d = 4 ∧ k = 4)) := by
    intro t
    rcases h with h | h
    · exact h ((h2 d k hd hk).2 t)
    · exact h ((h3 d k hd hk).2 t)
  exact w810 d k (by omega)

end PG
