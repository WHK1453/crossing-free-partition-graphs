import PartitionGraphs.ArithImports
import PartitionGraphs.Critical
import PartitionGraphs.BoxBasis
namespace PG.Arith
open MvPolynomial
noncomputable section
variable {m L : ℕ}
def val (p : Poly m ℝ) (x : Space m) : ℝ := aeval x p

theorem gradient (p : Poly m ℝ) (x : Space m) :
    ∃ f : Space m →L[ℝ] ℝ, HasFDerivAt (val p) f x ∧
      ∀ i, f (Pi.single i 1) = val (pderiv i p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, by simp [val]⟩
    rw [show val (C a : Poly m ℝ) = fun _ => a by ext; simp [val]]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    obtain ⟨f,hf,ef⟩ := hp
    obtain ⟨g,hg,eg⟩ := hq
    refine ⟨f+g, ?_, ?_⟩
    · rw [show val (p+q) = val p + val q by ext; simp [val]]
      exact hf.add hg
    · intro i
      change f _ + g _ = _
      rw [ef, eg]
      simp [val]
  | mul_X p j h =>
    obtain ⟨f,hf,ef⟩ := h
    have v := hf.mul (hasFDerivAt_apply j x)
    rw [show val (p * X j) = val p * (fun x => x j) by ext; simp [val]]
    refine ⟨_, v, ?_⟩
    intro i
    change val p x * (Pi.single i 1 : Space m) j + x j * f _ = _
    rw [ef]
    by_cases h : j = i <;> simp [val, pderiv_X, h]


theorem val_cont (p : Poly m ℝ) : Continuous (val p) :=
  continuous_iff_continuousAt.mpr fun x => (gradient p x).choose_spec.1.continuousAt

theorem stationary (p : Poly m ℝ) (x : Space m) :
    fderiv ℝ (val p) x = 0 ↔ ∀ i, val (pderiv i p) x = 0 := by
  obtain ⟨f,h,e⟩ := gradient p x
  rw [h.fderiv]
  constructor
  · intro q i
    rw [← e, q]; rfl
  · intro q
    ext y
    have a : y = ∑ i, y i • (Pi.single i 1 : Space m) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv => lhs; rw [a, map_sum]
    simp [map_smul, e, q]

def polynomial (p : Poly m ℝ) (L : ℕ) (t : ℝ) : Poly m ℝ :=
  C t⁻¹ * p + ∑ i, X i ^ L

theorem poly_val (p : Poly m ℝ) (L : ℕ) (t : ℝ) :
    val (polynomial p L t) = deform (val p) L t := by
  ext x
  simp [val, polynomial, deform, energy, div_eq_mul_inv, mul_comm]

theorem deriv_degree {K : Type} [Field K] (p : Poly m K) (i : Fin m)
    (h : p.totalDegree < L) (hL : 1 < L) : (pderiv i p).totalDegree < L - 1 := by
  let q := pderiv i p
  have b : q.totalDegree ≤ L-2 := by
    conv => lhs; rw [q.as_sum]
    apply totalDegree_finsetSum_le
    intro d hd
    have n := mem_support_iff.mp hd
    unfold q at n
    rw [coeff_pderiv] at n
    have k := degSupp (mem_support_iff.mpr (left_ne_zero_of_mul n))
    rw [map_add, Finsupp.degree_single] at k
    apply (show _ ≤ Finsupp.degree d from totalDegree_monomial_le d _).trans
    omega
  change q.totalDegree < _
  omega

def systemOf {K : Type} [Field K] (p : Poly m K) (h : p.totalDegree < L) (hL : 1 < L)
    (u : K) : Rule m (L-1) K where
  r i := C (-u / L) * pderiv i p
  lt i := (totalDegree_mul _ _).trans_lt (by rw [totalDegree_C, zero_add]; exact deriv_degree p i h hL)

theorem system_zero (p : Poly m ℝ) (h : p.totalDegree < L) (hL : 1 < L)
    (t : ℝ) (x : Space m) :
    fderiv ℝ (deform (val p) L t) x = 0 ↔
    ∀ i, val ((systemOf p h hL t⁻¹).rel i) x = 0 := by
  rw [← poly_val, stationary]
  apply forall_congr'
  intro i
  have a : (∑ j : Fin m, pderiv i ((X j : Poly m ℝ) ^ L)) =
      (L : Poly m ℝ) * X i ^ (L - 1) := by
    rw [Finset.sum_eq_single i]
    · rw [pderiv_pow, pderiv_X_self, mul_one]
    · intro j _ ne; rw [pderiv_pow, pderiv_X_of_ne ne, mul_zero]
    · simp
  have z : (L : ℝ) ≠ 0 := by positivity
  unfold polynomial val
  rw [map_add, map_sum, a, pderiv_C_mul, Rule.rel, mon, unitExp, ← X_pow_eq_monomial]
  simp only [systemOf, map_add, map_mul, map_sub, map_pow, map_natCast, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff z]
  constructor <;> intro u <;> linarith
end
end PG.Arith
