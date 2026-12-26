import PartitionGraphs.Main
import PartitionGraphs.Lift
import PartitionGraphs.Scores

namespace PG

def P33 : Prop :=
  ∀ (S : Finset (E 3)) (P : Finset (Finset (E 3))), Cf S 4 P → ∃ Q, Rb S 4 P Q ∧ Ed Q

def P81 : Prop :=
  ∀ (k : ℕ) (S : Finset (E 2)) (P : Finset (Finset (E 2))), 4 ≤ k → Cf S k P →
    ∃ Q p, Rb S k P Q ∧ Ep S p ∧ {p} ∈ Q

theorem p23 : P23 := by
  intro d k _ a b
  have h : k = 2 ∨ k = 3 := by omega
  rcases h with h | h
  · rw [h]
    exact cn_u (by norm_num) cn2
  · rw [h]
    exact cn_u (by norm_num) cn3

theorem p71' : P71 := by
  intro d k S q P a b c e f
  exact p71 k S q P a b c e f

theorem p83 (h : P81) : P83 := by
  intro k a
  exact cn_u (by omega) (cnk h k (by omega))

theorem p34 (h : P33) : Un 3 4 := cn_u (by norm_num) (cn4 h)

theorem m5 (a : P81) (b : P33) (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Un d k ↔ d = 2 ∨ k ≤ 3 ∨ (d = 3 ∧ k = 4) := by
  constructor
  · intro h
    by_contra n
    obtain ⟨S, s, _, r⟩ := n1 d k (by omega)
    exact r (h S s)
  · intro h
    rcases Nat.eq_or_lt_of_le hd with e | e
    · rw [← e]
      exact p83 a k hk
    · rcases h with h | h | ⟨h, g⟩
      · omega
      · exact p23 d k e hk h
      · rw [h, g]
        exact p34 b

theorem m6 (d k : ℕ) (hd : 4 ≤ d) (hk : 2 ≤ k) : Un d k ↔ k ≤ 3 := by
  constructor
  · intro h
    by_contra n
    obtain ⟨S, s, _, r⟩ := n1 d k (by omega)
    exact r (h S s)
  · intro h
    exact p23 d k (by omega) hk h

end PG
