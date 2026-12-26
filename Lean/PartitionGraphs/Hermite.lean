import PartitionGraphs.Residues
namespace PG.Arith
noncomputable section
open LinearMap
variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

def hermite (f : A) : QuadraticForm ℝ A :=
  ((Algebra.traceForm ℝ A).comp (mul ℝ A f) LinearMap.id).toQuadraticMap

omit [FiniteDimensional ℝ A] in
theorem hermite_apply (f x : A) : hermite f x = Algebra.trace ℝ A (f*x*x) := rfl

def evals (A : Type) [CommRing A] [Algebra ℝ A] : A →ₗ[ℝ] (Pt A → ℝ) :=
  LinearMap.pi fun p => (ev p).toLinearMap

theorem restSig (f : A) : signature ((hermite f).restrict (ker (evals A))) = 0 := by
  obtain ⟨j, hj, h⟩ := rotate (A := A)
  let l : ker (evals A) →ₗ[ℝ] ker (evals A) :=
    (mul ℝ A j).restrict (by
      intro x hx
      rw [mem_ker] at hx ⊢
      ext i
      change ev i (j*x) = 0
      rw [map_mul, show ev i x = 0 from congrFun hx i, mul_zero])
  apply zeroSig _ l
  · exact fun x y t => Subtype.ext (hj.mul_left_cancel (congrArg Subtype.val t))
  · intro x
    change Algebra.trace ℝ A (f*(j*x.val)*(j*x.val)) = -Algebra.trace ℝ A (f*x.val*x.val)
    rw [← map_neg, show f*(j*x.val)*(j*x.val) = (j*j)*(f*x.val*x.val) by ring]
    apply traceEq
    apply h
    intro i
    rw [map_mul, show ev i x.val = 0 from congrFun (mem_ker.mp x.property) i, mul_zero]

theorem splitEquiv {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (p : V →ₗ[ℝ] W) (s : W →ₗ[ℝ] V) (h : ∀ x, p (s x) = x) :
    ∃ e : (W × ker p) ≃ₗ[ℝ] V, ∀ x y, e (x,y) = s x + y.val := by
  refine ⟨LinearEquiv.ofBijective (s.coprod (ker p).subtype) ⟨?_,?_⟩, fun x y => rfl⟩
  · rintro ⟨x,u⟩ ⟨y,v⟩ q
    change s x + u.val = s y + v.val at q
    have t := congrArg p q
    rw [map_add, map_add, h, h, mem_ker.mp u.property, mem_ker.mp v.property, add_zero, add_zero] at t
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel q))
  · intro x
    refine ⟨(p x, ⟨x - s (p x), by rw [mem_ker, map_sub, h, sub_self]⟩), ?_⟩
    exact add_sub_cancel _ _

theorem hermiteSignature (f : A) [Fintype (Pt A)] :
    signature (hermite f) = ∑ i : Pt A, sgn (ev i f) := by
  classical
  choose e idem one off using (liftPoint (A := A))
  let s : (Pt A → ℝ) →ₗ[ℝ] A := ∑ i : Pt A, (LinearMap.proj i).smulRight (e i)
  have ss (x : Pt A → ℝ) : s x = ∑ i, x i • e i := by simp [s]
  have atp (x : Pt A → ℝ) (i : Pt A) : red i.val (s x) = x i • (1 : Res A i.val) := by
    rw [ss, map_sum, Finset.sum_eq_single i, map_smul, one]
    · intro j _ hj
      rw [map_smul, off j i.val (fun g => hj (Subtype.ext g.symm)), smul_zero]
    · simp
  have se (x : Pt A → ℝ) : evals A (s x) = x := by
    ext i
    change i.2.some (red i.val (s x)) = x i
    rw [atp, map_smul, map_one, smul_eq_mul, mul_one]
  obtain ⟨b, hb⟩ := splitEquiv (evals A) s se
  let w (i : Pt A) := ev i f * Algebra.trace ℝ A (e i)
  have h (x : Pt A → ℝ) (y : ker (evals A)) :
      hermite f (b (x,y)) = (∑ i, w i * (x i * x i)) + (hermite f).restrict (ker (evals A)) y := by
    rw [hb, hermite_apply]
    have u : Algebra.trace ℝ A (f*(s x+y.val)*(s x+y.val)) =
        Algebra.trace ℝ A (s (fun i => ev i f * (x i*x i)) + f*y.val*y.val) := by
      apply traceEq
      intro p
      by_cases c : Nonempty (Res A p ≃ₐ[ℝ] ℝ)
      · let i : Pt A := ⟨p,c⟩
        apply i.2.some.injective
        change ev i _ = ev i _
        have a (z : Pt A → ℝ) : ev i (s z) = z i := congrFun (se z) i
        have d : ev i y.val = 0 := congrFun (mem_ker.mp y.property) i
        simp only [map_mul, map_add, a, d]
        ring
      · have r (z : Pt A → ℝ) : red p (s z) = 0 := by
          rw [ss, map_sum]
          exact Finset.sum_eq_zero fun i _ => by
            rw [map_smul, off i p (fun h => c (h.symm ▸ i.2)), smul_zero]
        simp only [map_mul, map_add, r, zero_add]
    rw [u, map_add, ss, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
    unfold w
    ring
  rw [splitSig _ _ _ b h, restSig, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  have t := trace_pos (idem i) (fun q => by simpa [q] using one i)
  unfold w sgn
  simp only [mul_pos_iff_of_pos_right t, show ev i f * Algebra.trace ℝ A (e i) < 0 ↔ ev i f < 0 by constructor <;> intro l <;> nlinarith]
end
end PG.Arith
