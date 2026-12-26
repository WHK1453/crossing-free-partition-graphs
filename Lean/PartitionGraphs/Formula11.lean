import PartitionGraphs.Barrier
import PartitionGraphs.Proposition101
namespace PG.Arith
noncomputable section
open MvPolynomial Finset
variable {n : ℕ}
def weight (d : ℕ) (r : Pattern n) : ℚ :=
  realizations (fun i : Empty => Empty.elim i) (fun _ : Unit => (patCode d r).pol)

theorem weight_nonneg (d : ℕ) (r : Pattern n) : 0 ≤ weight d r := by
  obtain ⟨t,e⟩ := realizations_nat (fun i : Empty => Empty.elim i) (fun _ : Unit => (patCode d r).pol)
  unfold weight
  rw [e]
  exact Nat.cast_nonneg _

theorem weight_test (d : ℕ) (r : Pattern n) :
    0 < weight d r ↔ (patCode d r).test = true := by
  rw [weight,realizations_iff,Code.test_iff]
  simp only [IsEmpty.forall_iff,true_and,Code.Sat]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z ∘ Sum.inl,z ∘ Sum.inr,?_⟩
    rw [show Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z by ext a; cases a <;> rfl]
    exact h ()
  · rintro ⟨x,y,h⟩
    exact ⟨Sum.elim x y,fun _ => h⟩

theorem weight_iff (d : ℕ) (r : Pattern n) :
    0 < weight d r ↔ ∃ x : Fin n → E d, represents r x :=
  (weight_test d r).trans (realizable d r)

def bad (n k : ℕ) : Finset (Pattern n) :=
  univ.filter fun r => finiteCheck (indexGraph r k) = false
def mass (d n k : ℕ) : ℚ := ∑ r ∈ bad n k, weight d r
def rhoCount (n k : ℕ) : WithTop ℕ :=
  ((ranks n k).filter fun r => 0 < mass r n k).inf fun r => (r : WithTop ℕ)

theorem mass_iff (d n k : ℕ) : 0 < mass d n k ↔ universal d n k = false := by
  rw [mass,sum_pos_iff_of_nonneg (fun i _ => weight_nonneg d i)]
  simp only [bad,mem_filter,mem_univ,true_and,weight_test,universal,decide_eq_false_iff_not]
  push Not
  simp [and_comm]

theorem sameThreshold (n k : ℕ) : rhoCount n k = rho n k := by
  unfold rhoCount rho failures
  congr 1
  ext r
  simp only [mem_filter,mass_iff]

theorem fixedSize (d n k : ℕ) (a : 2 ≤ k) (b : k < n) :
    (∀ S : Finset (Fin d → ℝ), S.card = n → (G S k).Connected) ↔
       (d : WithTop ℕ) < rhoCount n k := by
  rw [sameThreshold]
  exact threshold_expanded _ _ _ a b

theorem sizeInterval (d k : ℕ) (a : 2 ≤ k) :
    (∀ n, k < n → n < 3 * 2^(d-2) - 1 →
      ∀ S : Finset (Fin d → ℝ), S.card = n → (G S k).Connected) ↔
      (d : WithTop ℕ) < (band d k).inf (fun n => rhoCount n k) := by
  simp only [sameThreshold]
  exact proposition101_band _ _ a
end
end PG.Arith
