import PartitionGraphs.RealTest
import PartitionGraphs.Limits
namespace PG.Arith.Rule
open MvPolynomial Filter
noncomputable section
variable {m N : ℕ} {K : Type} [CommRing K] (R : Rule m N K)
    (T : Rule m N ℝ) (φ : K →+* ℝ)

theorem mapScalar (a : K) (p : Poly m K) :
    MvPolynomial.map φ (a • p) = φ a • MvPolynomial.map φ p := by
  rw [← C_mul', map_mul, map_C, C_mul']

theorem nfMap (h : ∀ i, MvPolynomial.map φ (R.r i) = T.r i) (p : Poly m K) :
    MvPolynomial.map φ (R.nf p) = T.nf (MvPolynomial.map φ p) := by
  have l (d : Exp m) : MvPolynomial.map φ (R.nf (mon d)) = T.nf (mon d) := by
    induction d using (measure (Finsupp.degree (σ := Fin m) (R := ℕ))).wf.induction with
    | h d ih =>
      by_cases a : ∃ i, N ≤ d i
      · rw [R.step d a, T.step d a]
        have eq : T.cut d (first a) = MvPolynomial.map φ (R.cut d (first a)) := by
          simp [cut, h, mon]
        rw [eq, monoExpand (R.cut d (first a)), map_sum, map_sum, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro e u
        rw [map_smul, mapScalar, mapScalar, map_smul,
          ih _ ((degSupp u).trans_lt (R.smaller d _ (first_ok a)))]
        simp [mon]
      · have b : ∀ i, d i < N := by simpa using a
        rw [R.done d b, T.done d b]
        simp [mon]
  rw [monoExpand p, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_smul, mapScalar, mapScalar, map_smul, l]
  simp [mon]

variable [Fintype (box m N)]
def tr (p : Poly m K) : K :=
  ∑ i : box m N, (R.nf (p * mon i.val)).coeff i.val

def table (p : Poly m K) : Tab (box m N) K := fun i j =>
  R.tr (p * mon i.val * mon j.val)

theorem traceReal (p : Poly m ℝ) :
    Algebra.trace ℝ T.Alg (T.proj p) = T.tr p := by
  classical
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℝ T.basis, Matrix.trace, tr]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← T.coords, map_mul]
  have a : T.basis i = T.proj (mon i.val) := Module.Basis.mk_apply _ _ _
  rw [a]; rfl

theorem trMap (h : ∀ i, MvPolynomial.map φ (R.r i) = T.r i) (p : Poly m K) :
    φ (R.tr p) = T.tr (MvPolynomial.map φ p) := by
  unfold tr
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← coeff_map, R.nfMap T φ h]
  simp [mon]

variable [DecidableEq (box m N)]
theorem traceSound (U : Rule m N Bi) (p : Poly m Bi) (order : List (box m N × box m N))
    (comp : ∀ a, a ∈ order) :
    ∀ᶠ ψ in asymp, ∀ S : Rule m N ℝ, (∀ i, MvPolynomial.map ψ (U.r i) = S.r i) →
      signature (hermite (S.proj (MvPolynomial.map ψ p))) = computeSig order lexSign (U.table p) := by
  filter_upwards [pivotSound order lexSign asymp comp lexCorrect
    (Fintype.card (box m N)) Finset.univ (by simp) (U.table p)] with ψ h
  intro S eq
  let f := S.proj (MvPolynomial.map ψ p)
  let B := (Algebra.traceForm ℝ S.Alg).comp (LinearMap.mul ℝ S.Alg f) LinearMap.id
  apply h S.Alg B _ S.basis
  · refine ⟨?_, by simp⟩
    intro i j
    change Algebra.trace ℝ S.Alg (f * S.basis i * S.basis j) = ψ (U.tr _)
    have a (k) : S.basis k = S.proj (mon k.val) := Module.Basis.mk_apply _ _ _
    rw [a, a, U.trMap S ψ eq]
    unfold f
    rw [← map_mul, ← map_mul, S.traceReal]
    simp [mon]
  · intro x y
    change Algebra.trace ℝ _ (f*x*y) = Algebra.trace ℝ _ (f*y*x)
    rw [mul_right_comm]
end
end PG.Arith.Rule
