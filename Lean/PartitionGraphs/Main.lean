import PartitionGraphs.Negative
import PartitionGraphs.Algebra

namespace PG

def Un (d k : ℕ) : Prop :=
  ∀ S : Finset (Fin d → ℝ), k < S.card → (G S k).Connected

def Uf (d k : ℕ) : Prop :=
  ∀ (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ), k < S.card → Gn S p → (Gp S k p).Connected

def Ur (d k : ℕ) : Prop :=
  ∀ S : Finset (Fin d → ℝ), k < S.card → (Gr S k).Connected

def Gq {d : ℕ} (S : Finset (Fin d → ℝ)) : Prop :=
  ∀ T : Finset (Fin d → ℝ), T ⊆ S → T.card ≤ d + 1 →
    AffineIndependent ℝ (fun x : T => (x : Fin d → ℝ))

def Iz {d : ℕ} (S : Finset (Fin d → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ t : Fin d, ∃ z : ℤ, x t = (z : ℝ)

def Nb {d : ℕ} (S : Finset (Fin d → ℝ)) (k : ℕ) : Prop :=
  k < S.card ∧ (∃ P, (G S k).IsIsolated P) ∧ ¬(G S k).Connected

def P83 : Prop := ∀ k, 2 ≤ k → Un 2 k

def P23 : Prop := ∀ d k, 3 ≤ d → 2 ≤ k → k ≤ 3 → Un d k

def P12 : Prop :=
  ∀ S : Finset (Fin 3 → ℝ), 4 ≤ S.card → (G S 4).Connected ∧
    (∀ P Q, (G S 4).dist P Q ≤ 13 * (S.card - 4)) ∧
    ∃ P Q, S.card - 3 - (S.card + 3) / 4 ≤ (G S 4).dist P Q

def P13 : Prop :=
  ∀ d k n : ℕ,
    ((k = 4 ∧ 4 ≤ d ∧ 6 * (d + 1) ≤ n) ∨ (k = 5 ∧ 3 ≤ d ∧ 10 * (d + 1) ≤ n) ∨
      (6 ≤ k ∧ 3 ≤ d ∧ 2 * k + (d - 3) / 2 + (k - 1) * ((d - 2) / 2) ≤ n)) →
    ∃ S : Finset (Fin d → ℝ), S.card = n ∧ Gq S ∧ Iz S ∧ Nb S k

def P26 : Prop :=
  ∀ n : ℕ, 26 ≤ n → ∃ S : Finset (Fin 4 → ℝ), S.card = n ∧ Gq S ∧ Iz S ∧ Nb S 4

def P71 : Prop :=
  ∀ (d k : ℕ) (S : Finset (Fin d → ℝ)) (q : Fin d → ℝ) (P : Vx S k), 2 ≤ k → k < S.card →
    (G S k).IsIsolated P → (∀ A ∈ P.1, 2 ≤ A.card) →
    q ∉ affineSpan ℝ (S : Set (Fin d → ℝ)) →
    ¬(G (insert q S) k).Connected ∧ ∀ Q, ¬(G (insert q S) k).IsIsolated Q

def P72 : Prop :=
  ∀ d k n : ℕ, 3 ≤ d → 7 ≤ k → k + 6 * (d - 1) ≤ n →
    ∃ S : Finset (Fin d → ℝ), S.card = n ∧ Gq S ∧ Iz S ∧ ¬(G S k).Connected ∧
      ∃ P, (G S k).IsIsolated P ∧ (P.1.filter fun A => A.card = 1).card = k - 6

def P73 : Prop :=
  ∃ S : Finset (Fin 3 → ℝ), S.card = 13 ∧ Gq S ∧
    ∃ a b : (G S 6).ConnectedComponent, a ≠ b ∧ (∀ c, c = a ∨ c = b) ∧
      Nat.card a.supp = 3 ∧ Nat.card b.supp = 3217256

def P84 : Prop := ∀ k, 2 ≤ k → Uf 2 k

def P85 : Prop := ∀ k, 2 ≤ k → Uf 3 k

def P88 : Prop := (∀ d k, 3 ≤ d → 2 ≤ k → k ≤ 3 → Uf d k) ∧ Uf 4 4

def P89 : Prop :=
  ∀ d k, 2 ≤ d → 2 ≤ k → (d = 2 ∨ d = 3 ∨ k ≤ 3 ∨ (d = 4 ∧ k = 4)) → Ur d k

def P810 : Prop :=
  ∀ d k, ((4 ≤ d ∧ 5 ≤ k) ∨ (5 ≤ d ∧ k = 4)) →
    ∃ (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ), k < S.card ∧ Gq S ∧ Gn S p ∧
      ((∃ P, (Gp S k p).IsIsolated P) ∧ ¬(Gp S k p).Connected) ∧
      (∃ P, (Gr S k).IsIsolated P) ∧ ¬(Gr S k).Connected

def P811 : Prop :=
  (∀ (d : ℕ) (S : Finset (Fin d → ℝ)), 2 ≤ d → 3 ≤ S.card →
    (∀ p, Gn S p → (Gp S (S.card - 1) p).Connected) ∧ (Gr S (S.card - 1)).Connected) ∧
  ∀ d, 4 ≤ d → ∃ (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ), Gq S ∧ Gn S p ∧
    (Gp S 2 p).Connected ∧ (Gr S 2).Connected ∧
    ¬(Gp S (if d = 4 then 5 else 4) p).Connected ∧
    ¬(Gr S (if d = 4 then 5 else 4)).Connected ∧
    (if d = 4 then 5 else 4) < S.card - 1 ∧
    (Gp S (S.card - 1) p).Connected ∧ (Gr S (S.card - 1)).Connected

def P94 : Prop :=
  ∀ (d k : ℕ) (S : Finset (Fin d → ℝ)), 2 ≤ k → k < S.card →
    (S.card ≤ k + 4 → (G S k).Connected) ∧ (Gq S → S.card + 1 ≤ k + d → (G S k).Connected)

theorem c12 (h : P12) : Un 3 4 := fun S s => (h S (by omega)).1

theorem c13 (d k : ℕ) (h : (3 ≤ d ∧ 5 ≤ k) ∨ (4 ≤ d ∧ k = 4)) :
    ∃ S : Finset (Fin d → ℝ), Nb S k := n1 d k h

theorem v1 : ¬Un 3 5 := by
  intro h
  obtain ⟨S, s, _, n⟩ := n1 3 5 (by omega)
  exact n (h S s)

theorem v2 : ¬Un 4 4 := by
  intro h
  obtain ⟨S, s, _, n⟩ := n1 4 4 (by omega)
  exact n (h S s)

theorem m1 (a : P83) (b : P23) (c : P12) (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Un d k ↔ d = 2 ∨ k ≤ 3 ∨ (d = 3 ∧ k = 4) := by
  constructor
  · intro h
    by_contra n
    obtain ⟨S, s, _, r⟩ := n1 d k (by omega)
    exact r (h S s)
  · intro h
    rcases Nat.eq_or_lt_of_le hd with e | e
    · rw [← e]
      exact a k hk
    · rcases h with h | h | ⟨h, g⟩
      · omega
      · exact b d k e hk h
      · rw [h, g]
        exact c12 c

theorem m2 (a : P84) (b : P85) (c : P88) (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Uf d k ↔ d = 2 ∨ d = 3 ∨ k ≤ 3 ∨ (d = 4 ∧ k = 4) := by
  constructor
  · intro h
    by_contra n
    obtain ⟨S, p, s, g, ⟨_, r⟩, _⟩ := n2 d k (by omega)
    exact r (h S p s g)
  · intro h
    rcases Nat.eq_or_lt_of_le hd with e | e
    · rw [← e]
      exact a k hk
    · rcases h with h | h | h | ⟨h, g⟩
      · omega
      · rw [h]
        exact b k hk
      · exact c.1 d k e hk h
      · rw [h, g]
        exact c.2

theorem m3 (a : P89) (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Ur d k ↔ d = 2 ∨ d = 3 ∨ k ≤ 3 ∨ (d = 4 ∧ k = 4) := by
  constructor
  · intro h
    by_contra n
    obtain ⟨S, p, s, _, _, _, r⟩ := n2 d k (by omega)
    exact r (h S s)
  · exact a d k hd hk

end PG
