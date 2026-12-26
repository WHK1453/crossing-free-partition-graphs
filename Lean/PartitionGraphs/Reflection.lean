import PartitionGraphs.CriticalCard
import PartitionGraphs.PaperThreshold
namespace PG.Arith
noncomputable section
open MvPolynomial Filter Topology Finset
open scoped Classical
set_option maxHeartbeats 2400000
variable {r q : ℕ}
theorem count_eq (w : SmallWord r (r+1+q)) : formula10 w = testValue w := by
  let σ := Fin q × Fin r
  let m := Fintype.card (Option σ)
  let a := idx σ none
  let s (i : Active w) : ℝ := if direction w i then 1 else -1
  let η := ∏ i, s i
  have η2 : η * η = 1 := by
    unfold η
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => by unfold s;split <;> norm_num
  let k (j : Fin m) : ℝ := if j = a then η else 1
  let J : Space m →L[ℝ] Space m := LinearMap.toContinuousLinearMap
    (LinearMap.pi fun j : Fin m => k j • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j))
  have evJ (x : Space m) (j : Fin m) : J x j = k j * x j := rfl
  have inv : Function.Involutive J := by
    intro x
    funext j
    rw [evJ,evJ,← mul_assoc]
    unfold k
    split <;> simp [η2]
  have same (p : Expr σ) (x : Space m) :
      val (toReal (widen p)) (J x) = val (toReal (widen p)) x := by
    simp only [evalReal,widen,aeval_rename]
    have z : (J x) ∘ (idx σ ∘ some) = x ∘ (idx σ ∘ some) := by
      funext i
      simp [Function.comp_apply,evJ,k,a]
    rw [z]
  have reflP (x : Space m) :
      val (toReal (penalty w)) x = val (toReal (paperP w)) (J x) := by
    have e (i : Active w) : val (toReal (widen (signPoly w i))) x =
        s i * val (toReal (widen (delta w i))) x := by
      cases h : direction w i <;> simp [s,signPoly,oriented,delta,h,evalReal,widen]
    unfold penalty paperP
    rw [barrierVal,barrierVal]
    simp only [same,e,prod_mul_distrib,inactiveDelta]
    have j : J x (idx σ none) = η * x (idx σ none) := by rw [evJ];simp [k,a]
    rw [j]
    unfold η
    ring
  let L := exponent r q
  have l : 1 < L := by unfold L exponent;omega
  have even : Even L := ⟨r*(r+1+q).choose (r+1)+2,by unfold L exponent;ring⟩
  have de (t : ℝ) : deform (val (toReal (penalty w))) L t =
      deform (val (toReal (paperP w))) L t ∘ J := by
    funext x
    simp only [Function.comp_apply,deform,reflP,energy]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [evJ,mul_pow]
    obtain ⟨n,e⟩ := even
    have z : k i * k i = 1 := by unfold k; split <;> simp [η2]
    rw [e,pow_add (k i),← mul_pow,z,one_pow,one_mul]
  let B := max (bound (penalty w) (testDegree w) l : ℝ) (bound (paperP w) (paperDegree w) l : ℝ)
  let D := fun i => widen (signPoly w i)
  have b := barrierSetup (signPoly w) (inactiveDelta w) even l
  obtain ⟨t,u,v⟩ := ((fixedCard _ D (testDegree w) l b B (le_max_left _ _)).and
    (fixedCard _ D (paperDegree w) l (paperSetup w) B (le_max_right _ _))).exists
  rw [formula10_eq,testValue,u,v]
  have d : Differentiable ℝ (deform (val (toReal (paperP w))) L t) := by
    rw [← poly_val]
    intro x
    obtain ⟨_,g,_⟩ := gradient (polynomial (toReal (paperP w)) L t) x
    exact g.differentiableAt
  exact congrArg (Nat.cast : ℕ → ℚ)
    (cardChange _ _ (fun i => val (toReal (D i))) B J inv (de t) d (fun i => same _)).symm

def oldB (r q k : ℕ) := (univ : Finset (SmallWord r (r+1+q))).filter fun w =>
  screen (expandWord w) ∧ supportFilter (expandWord w) ∧
    matrixFail (indexGraph (matroidPattern (expandWord w)) k)

theorem sum_eq (r q k : ℕ) : rankSum r q k = ∑ w ∈ oldB r q k, testValue w := by
  let U := (univ : Finset (SmallWord r (r+1+q)))
  change (∑ w ∈ U.filter _, formula10 w) = ∑ w ∈ U.filter _, testValue w
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro w _
  rw [← count_eq]
  by_cases p : 0 < formula10 w
  · have h := accepted_iff k w
    simp only [paperB,mem_filter,mem_univ,true_and,goodWord,← count_positive_iff,p,and_true] at h
    simp only [h]
  obtain ⟨n,e⟩ := formula10_nat w
  have z : formula10 w = 0 := le_antisymm (not_lt.mp p) (by rw [e]; positivity)
  simp [z]
end
end PG.Arith
