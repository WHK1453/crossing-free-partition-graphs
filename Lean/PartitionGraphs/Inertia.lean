import PartitionGraphs.ArithImports

namespace PG.Arith
noncomputable section
open QuadraticForm QuadraticMap
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def signature (Q : QuadraticForm ℝ V) : ℤ := (sigPos Q : ℤ) - sigNeg Q
def sgn (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem diagSig {ι : Type} [Fintype ι] {Q : QuadraticForm ℝ V} {w : ι → ℝ}
    (h : Equivalent Q (weightedSumSquares ℝ w)) : signature Q = ∑ i, sgn (w i) := by
  classical
  rw [signature, sigPos_of_equiv_weightedSumSquares h, sigNeg_of_equiv_weightedSumSquares h]
  have e (p : ι → Prop) [DecidablePred p] :
      ({i | p i} : Set ι).ncard = (Finset.univ.filter p).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext; simp
  rw [e, e, ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold sgn
  split_ifs <;> first | omega | linarith

theorem splitSig {ι : Type} [Fintype ι] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ V) (R : QuadraticForm ℝ W) (w : ι → ℝ)
    (e : ((ι → ℝ) × W) ≃ₗ[ℝ] V)
    (h : ∀ a b, Q (e (a,b)) = (∑ i, w i * (a i * a i)) + R b) :
    signature Q = (∑ i, sgn (w i)) + signature R := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨u, ⟨b⟩⟩ := R.equivalent_weightedSumSquares
  let J := Fin (Module.finrank ℝ W)
  let c := LinearEquiv.sumArrowLequivProdArrow ι J ℝ ℝ
  let l := c.trans ((LinearEquiv.refl ℝ (ι → ℝ)).prodCongr b.toLinearEquiv.symm) |>.trans e
  have z : Equivalent Q (weightedSumSquares ℝ (Sum.elim w u)) := by
    refine ⟨⟨l.symm, fun x => ?_⟩⟩
    change weightedSumSquares ℝ _ (l.symm x) = Q x
    obtain ⟨y, rfl⟩ := l.surjective x
    rw [l.symm_apply_apply, weightedSumSquares_apply, Fintype.sum_sum_type]
    change _ = Q (e ((c y).1, b.toLinearEquiv.symm (c y).2))
    rw [h]
    have q := b.map_app (b.toLinearEquiv.symm (c y).2)
    change weightedSumSquares ℝ u (b.toLinearEquiv _) = _ at q
    rw [b.toLinearEquiv.apply_symm_apply, weightedSumSquares_apply] at q
    rw [← q]
    rfl
  rw [diagSig z, Fintype.sum_sum_type, diagSig (show Equivalent R _ from ⟨b⟩)]
  rfl

theorem zeroSig [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (f : V →ₗ[ℝ] V)
    (i : Function.Injective f) (h : ∀ x, Q (f x) = -Q x) : signature Q = 0 := by
  have t : Equivalent (-Q) Q := ⟨⟨LinearEquiv.ofInjectiveEndo f i, h⟩⟩
  exact sub_eq_zero.mpr (congrArg (Nat.cast : ℕ → ℤ) t.sigPos_eq.symm)
end
end PG.Arith
