import PartitionGraphs.CramerWords
namespace PG.Arith
open Finset Te
noncomputable section
variable {r n : ℕ}
def marked (w : Word r n) (T : Block n) :=
  ∃ I : Row r n, w I ≠ none ∧ ∀ x ∈ T, ∃ j, I j = x
def minimalSupport (w : Word r n) (T : Block n) :=
  ¬marked w T ∧ ∀ a ∈ T, marked w (T.erase a)
def supportFilter (w : Word r n) :=
  ∀ T, minimalSupport w T → ∀ a ∈ T,
    ∃ I : Row r n, w I ≠ none ∧ (∀ j, I j ≠ a) ∧ (∀ x ∈ T.erase a, ∃ j, I j = x) ∧
    (∀ j, w (Function.update I j a) ≠ none ↔ I j ∈ T) ∧
    ∃ i, w (Function.update I i a) = w I

theorem filterSound (x : Fin n → E r) : supportFilter (signs x) := by
  intro T t a h
  obtain ⟨I,b,e⟩ := t.2 a h
  have d : (Hm x I).det ≠ 0 := (active _).mp b
  have u (i) : I i ≠ a := by
    intro g
    apply t.1
    refine ⟨I,b,fun y hy => ?_⟩
    by_cases p : y = a
    · exact ⟨i,g.trans p.symm⟩
    exact e _ (mem_erase.mpr ⟨p,hy⟩)
  obtain ⟨i,y⟩ := exchangeSign x I a d
  refine ⟨I,b,u,e,?_,i,(sameDir d).mpr y⟩
  intro j
  constructor
  · intro g
    by_contra no
    apply t.1
    refine ⟨_,g,fun v hv => ?_⟩
    by_cases p : v = a
    · exact ⟨j,by rw [Function.update_self,p]⟩
    obtain ⟨k,f⟩ := e v (mem_erase.mpr ⟨p,hv⟩)
    exact ⟨k,by rw [Function.update_of_ne (show k ≠ j from fun eq => no (by rw [← eq,f];exact hv)),f]⟩
  · intro g
    obtain ⟨K,c,m⟩ := t.2 (I j) g
    have nz : (Hm x K).det ≠ 0 := (active _).mp c
    have li := (Te.dl (I := K) (X := hm x)).mp nz
    have inj : Function.Injective I := fun a b w =>
      ((Te.dl (I := I) (X := hm x)).mp d).injective (by rw [w])
    have bad (k) (n : I k ∉ T) : (Hm x (Function.update I k a)).det = 0 := by
      by_contra v
      apply t.1
      refine ⟨_,(active _).mpr v,fun b hb => ?_⟩
      by_cases p : b = a
      · exact ⟨k,by rw [Function.update_self,p]⟩
      obtain ⟨l,f⟩ := e b (mem_erase.mpr ⟨p,hb⟩)
      exact ⟨l,by rw [Function.update_of_ne (show l ≠ k from fun eq => n (by rw [← eq,f];exact hb)),f]⟩
    let B := Module.Basis.mk li (li.span_eq_top_of_card_eq_finrank (by simp)).ge
    obtain ⟨k,rk⟩ := m a (mem_erase.mpr ⟨(u j).symm,h⟩)
    let F : E (r+1) →ₗ[ℝ] ℝ := B.constr ℝ (fun t => if t = k then 1 else 0)
    have ev (l) : F (hm x (K l)) = if l = k then 1 else 0 := by
      have z : B l = hm x (K l) := Module.Basis.mk_apply _ _ _
      rw [← z];exact B.constr_basis _ _ _
    have one : F (hm x a) = 1 := by rw [← rk,ev,ite_eq_left rfl]
    intro z
    have v : (Hm x (Function.update I j a)).det = 0 := of_not_not fun q => (active _).mpr q z
    have r := congrArg F (cr (hm x) I a)
    rw [map_smul,one,smul_eq_mul,mul_one,map_sum] at r
    apply d
    refine r.trans (sum_eq_zero fun l _ => ?_)
    rw [map_smul,smul_eq_mul]
    change (Hm x (Function.update I l a)).det * _ = _
    by_cases q : l = j
    · rw [q,v,zero_mul]
    by_cases o : I l ∈ T
    · obtain ⟨t,p⟩ := m _ (mem_erase.mpr ⟨fun r => q (inj r),o⟩)
      have ne : t ≠ k := fun w => u l (p.symm.trans (w ▸ rk))
      rw [← p,ev,ite_eq_right ne,mul_zero]
    rw [bad l o,zero_mul]
end
end PG.Arith
