import PartitionGraphs.GraphDecision
namespace PG.Arith
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
def lazyA := (1 : Matrix V V ℕ) + Matrix.of (fun x y => if H.Adj x y then 1 else 0)

omit [Fintype V] in
theorem stepA (x y : V) : lazyA H x y ≠ 0 ↔ x = y ∨ H.Adj x y := by
  by_cases e : x = y <;> by_cases a : H.Adj x y <;> simp [lazyA,Matrix.of_apply,e,a]

theorem powerA (n : ℕ) (x y : V) :
    (lazyA H ^ n) x y ≠ 0 ↔ ∃ p : H.Walk x y, p.length ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    constructor
    · intro h
      by_cases e : x = y
      · subst y;exact ⟨.nil,by simp⟩
      simp [e] at h
    · rintro ⟨p,h⟩
      cases p <;> simp_all
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    have u : (∑ i, lazyA H x i * (lazyA H ^ n) i y) ≠ 0 ↔
        ∃ i, (x = i ∨ H.Adj x i) ∧ ∃ p : H.Walk i y, p.length ≤ n := by
      simp only [ne_eq,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _),
        mem_univ,forall_const,not_forall,mul_eq_zero,not_or]
      simp only [← ih,← stepA,ne_eq]
    rw [u]
    constructor
    · rintro ⟨i,rfl|a,p,h⟩
      · exact ⟨p,by omega⟩
      · exact ⟨p.cons a,by simp [h]⟩
    · rintro ⟨p,h⟩
      cases p with
      | nil => exact ⟨_,Or.inl rfl,.nil,by simp⟩
      | cons a p => exact ⟨_,Or.inr a,p,by simpa using h⟩

def matrixFail : Prop :=
  2 ≤ Fintype.card V ∧ ∃ x y, (lazyA H ^ (Fintype.card V - 1)) x y = 0

theorem matrixFail_iff (v : Nonempty V) : matrixFail H ↔ ¬H.Connected := by
  constructor
  · rintro ⟨_,x,y,h⟩ c
    obtain ⟨p,g⟩ := c.exists_isPath x y
    have l := g.length_lt_natCard
    rw [Nat.card_eq_fintype_card] at l
    exact (powerA H _ x y).mpr ⟨p,by omega⟩ h
  · intro h
    have u : ¬ H.Preconnected := fun a => h (by rw [connected_iff];exact ⟨a,v⟩)
    unfold Preconnected at u
    push Not at u
    obtain ⟨x,y,e⟩ := u
    have ne : x ≠ y := by rintro rfl;exact e (Reachable.refl _)
    refine ⟨Fintype.one_lt_card_iff.mpr ⟨x,y,ne⟩,x,y,?_⟩
    by_contra g
    obtain ⟨p,_⟩ := (powerA H _ x y).mp g
    exact e ⟨p⟩
end PG.Arith
