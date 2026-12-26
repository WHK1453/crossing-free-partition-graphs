import PartitionGraphs.Normalized
namespace PG.Lines

def ratio (m : ℕ × ℕ) (b i : ℕ) : ℚ :=
  (coeff m b i : ℚ) / (den m.1 (2*m.2) (2*m.2+1) (2*b) (2*b+1) : ℚ)
def least {K : Type} [LinearOrder K] [Neg K] (u : ℕ → K) : K :=
  min (min (u 0) (u 1)) (min (u 2) (min (-u 3) (-u 4)))
def verify := moves.all fun m => (others m).all fun b =>
  let v := least (ratio m b)
  if b ∈ hits m then decide (0 < v ∧ weight m b = v) else decide (v ≤ 0)
set_option maxHeartbeats 0 in
theorem verified : verify = true := by decide +kernel

theorem exactWeights (m : ℕ × ℕ) (hm : m ∈ moves) (b : ℕ) (hb : b ∈ others m)
    (u : ℕ → ℝ) (h : solves m.1 (2*m.2) (2*m.2+1) (2*b) (2*b+1) u) :
    (b ∈ hits m ↔ 0 < least u) ∧
      (b ∈ hits m → (weight m b : ℝ) = least u) := by
  have k := List.all_eq_true.1 (List.all_eq_true.1 verified m hm) b hb
  have r : ∀ i < 5, u i = (ratio m b i : ℝ) := by
    intro i hi
    rw [(transverse m hm b hb).2 u h i hi]
    simp [normRow,ratio,coeff]
  have q : least u = ((least (ratio m b) : ℚ) : ℝ) := by
    unfold least
    rw [r 0 (by decide),r 1 (by decide),r 2 (by decide),r 3 (by decide),r 4 (by decide)]
    push_cast
    rfl
  rw [q]
  by_cases z : b ∈ hits m
  · simp only [z,ite_true,decide_eq_true_eq] at k
    exact ⟨iff_of_true z (by exact_mod_cast k.1),fun _ => by exact_mod_cast k.2⟩
  · simp only [z,ite_false,decide_eq_true_eq] at k
    exact ⟨iff_of_false z (not_lt_of_ge (by exact_mod_cast k)),fun v => (z v).elim⟩
end PG.Lines
