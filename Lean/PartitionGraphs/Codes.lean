import PartitionGraphs.Arithmetic
namespace PG.Arith
open MvPolynomial
noncomputable section
abbrev Expr (σ : Type) := MvPolynomial σ ℚ
variable {σ τ : Type}
def zeroTest (p : Expr (Fin m)) : Bool :=
  let q := p ^ 2
  let L := 2 * (q.totalDegree + 1)
  decide (0 < tally q (L := L) (by unfold L; omega) (by unfold L; omega))

theorem zeroTest_iff (p : Expr (Fin m)) :
    zeroTest p = true ↔ ∃ x : Fin m → ℝ, aeval x p = 0 := by
  let q := p ^ 2
  let L := 2 * (q.totalDegree + 1)
  have f (x : Space m) : val (toReal q) x = (aeval x p)^2 := by
    unfold val toReal q
    rw [aeval_eq_eval, eval_map, eval₂_pow]
    rfl
  unfold zeroTest
  rw [decide_eq_true_eq, ← feasible q (L := L) (by unfold L; omega) (by unfold L; omega)
    (even_two_mul _) (fun x => by rw [f]; exact sq_nonneg _)]
  simp only [f, sq_eq_zero_iff]

structure Code (σ : Type) where
  aux : Type
  fin : Fintype aux
  pol : Expr (σ ⊕ aux)

attribute [instance] Code.fin

namespace Code
def Sat (a : Code σ) (x : σ → ℝ) : Prop :=
  ∃ y : a.aux → ℝ, aeval (Sum.elim x y) a.pol = 0

def test [Fintype σ] (a : Code σ) :=
  zeroTest (rename (Fintype.equivFin (σ ⊕ a.aux)) a.pol)

theorem test_iff [Fintype σ] (a : Code σ) :
    a.test = true ↔ ∃ x, a.Sat x := by
  let e := Fintype.equivFin (σ ⊕ a.aux)
  rw [test, zeroTest_iff]
  simp only [aeval_rename]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_, _, (show aeval (Sum.elim ((x ∘ e) ∘ Sum.inl) ((x ∘ e) ∘ Sum.inr)) a.pol = 0 by
      rw [show Sum.elim ((x ∘ e) ∘ Sum.inl) ((x ∘ e) ∘ Sum.inr) = x ∘ e by ext i; cases i <;> rfl]
      exact h)⟩
  · rintro ⟨x,y,h⟩
    refine ⟨Sum.elim x y ∘ e.symm, ?_⟩
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact h

abbrev atom (p : Expr σ) : Code σ := ⟨Empty, inferInstance, rename Sum.inl p⟩
abbrev pos (p : Expr σ) : Code σ :=
  ⟨Unit, inferInstance, rename Sum.inl p * X (Sum.inr ()) ^ 2 - 1⟩
abbrev nn (p : Expr σ) : Code σ :=
  ⟨Unit, inferInstance, rename Sum.inl p - X (Sum.inr ()) ^ 2⟩
abbrev ne (p : Expr σ) : Code σ :=
  ⟨Unit, inferInstance, rename Sum.inl p * X (Sum.inr ()) - 1⟩

@[simp] theorem satAtom (p : Expr σ) (x : σ → ℝ) : (atom p).Sat x ↔ aeval x p = 0 := by
  simp [Sat,atom,aeval_rename,Function.comp_def]

@[simp] theorem satPos (p : Expr σ) (x : σ → ℝ) : (pos p).Sat x ↔ 0 < aeval x p := by
  simp only [Sat,pos,map_sub,map_one,map_mul,map_pow,aeval_rename,aeval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  constructor
  · rintro ⟨y,h⟩
    by_contra! t
    linarith [mul_nonpos_of_nonpos_of_nonneg t (sq_nonneg (y ()))]
  · intro h
    exact ⟨fun _ => Real.sqrt (aeval x p)⁻¹, by rw [Real.sq_sqrt (by positivity), mul_inv_cancel₀ h.ne']⟩

@[simp] theorem satNn (p : Expr σ) (x : σ → ℝ) : (nn p).Sat x ↔ 0 ≤ aeval x p := by
  simp only [Sat,nn,map_sub,map_pow,aeval_rename,aeval_X,Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, sub_eq_zero]
  exact ⟨fun ⟨y,e⟩ => e.symm ▸ sq_nonneg (y ()), fun h => ⟨fun _ => Real.sqrt (aeval x p),
    (Real.sq_sqrt h).symm⟩⟩

@[simp] theorem satNe (p : Expr σ) (x : σ → ℝ) : (ne p).Sat x ↔ aeval x p ≠ 0 := by
  simp only [Sat,ne,map_sub,map_mul,map_one,aeval_rename,aeval_X,Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, sub_eq_zero]
  exact ⟨fun ⟨y,e⟩ h => by rw [h,zero_mul] at e; exact zero_ne_one e,
    fun h => ⟨fun _ => (aeval x p)⁻¹,mul_inv_cancel₀ h⟩⟩

abbrev bind [Fintype τ] (a : Code (σ ⊕ τ)) : Code σ :=
  ⟨τ × Unit ⊕ a.aux, inferInstance, rename
    (Sum.elim (Sum.elim Sum.inl (fun t => Sum.inr (Sum.inl (t,())))) (fun z => Sum.inr (Sum.inr z))) a.pol⟩

@[simp] theorem satBind [Fintype τ] (a : Code (σ ⊕ τ)) (x : σ → ℝ) :
    (bind a).Sat x ↔ ∃ y, a.Sat (Sum.elim x y) := by
  simp only [Sat,bind,aeval_rename]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨fun t => z (.inl (t,())),fun u => z (.inr u),?_⟩
    convert h using 2
    ext i; rcases i with (i|i)|i <;> simp [Function.comp_def]
  · rintro ⟨y,z,h⟩
    refine ⟨Sum.elim (fun t => y t.1) z,?_⟩
    convert h using 2
    ext i; rcases i with (i|i)|i <;> simp [Function.comp_def]

abbrev both (a b : Code σ) : Code σ :=
  ⟨a.aux ⊕ b.aux, inferInstance, (rename (Sum.map id Sum.inl) a.pol)^2 +
    (rename (Sum.map id Sum.inr) b.pol)^2⟩

@[simp] theorem satBoth (a b : Code σ) (x : σ → ℝ) : (both a b).Sat x ↔ a.Sat x ∧ b.Sat x := by
  have sq_add_sq_eq_zero_iff (r s : ℝ) : r^2+s^2 = 0 ↔ r=0 ∧ s=0 := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
  simp only [Sat,both,map_add,map_pow,aeval_rename,sq_add_sq_eq_zero_iff]
  constructor
  · rintro ⟨z,h,e⟩
    refine ⟨⟨z ∘ Sum.inl,?_⟩,⟨z ∘ Sum.inr,?_⟩⟩
    · convert h using 2; ext i; cases i <;> simp [Function.comp_def]
    · convert e using 2; ext i; cases i <;> simp [Function.comp_def]
  · rintro ⟨⟨y,h⟩,⟨z,g⟩⟩
    refine ⟨Sum.elim y z,?_,?_⟩
    · convert h using 2; ext i; cases i <;> simp [Function.comp_def]
    · convert g using 2; ext i; cases i <;> simp [Function.comp_def]
abbrev all [Fintype τ] (a : τ → Code σ) : Code σ :=
  ⟨Σ i, (a i).aux, inferInstance, ∑ i, (rename (Sum.map id (Sigma.mk i)) (a i).pol)^2⟩

@[simp] theorem satAll [Fintype τ] (a : τ → Code σ) (x : σ → ℝ) :
    (all a).Sat x ↔ ∀ i, (a i).Sat x := by
  simp only [Sat,all,map_sum,map_pow,aeval_rename]
  constructor
  · rintro ⟨z,h⟩ i
    have t := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
    refine ⟨fun u => z ⟨i,u⟩,?_⟩
    convert sq_eq_zero_iff.mp t using 2
    ext j; cases j <;> simp [Function.comp_def]
  · intro h
    choose y hy using h
    refine ⟨fun z => y z.1 z.2,Finset.sum_eq_zero fun i _ => sq_eq_zero_iff.mpr ?_⟩
    convert hy i using 2
    ext j; cases j <;> simp [Function.comp_def]

abbrev trivialCode (σ : Type) : Code σ := atom 0
@[simp] theorem satTriv (x : σ → ℝ) : (trivialCode σ).Sat x := by simp [trivialCode]
end Code
end
end PG.Arith
