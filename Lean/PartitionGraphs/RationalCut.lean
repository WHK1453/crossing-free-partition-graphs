import PartitionGraphs.MinorWords
import Mathlib.Analysis.Polynomial.CauchyBound
namespace PG.Arith
noncomputable section
open Polynomial Filter Topology

def cap (p : ℚ[X]) : ℚ :=
  2 + (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) / |p.leadingCoeff|

theorem cap_gt (p : ℚ[X]) :
    ((p.map (Rat.castHom ℝ)).cauchyBound : ℝ) < (cap p : ℝ) := by
  rw [cauchyBound, natDegree_map, leadingCoeff_map, NNReal.coe_add, NNReal.coe_div,
    NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs]
  unfold cap
  push_cast
  have a : ((Finset.range p.natDegree).sup
      (fun i => ‖(p.map (Rat.castHom ℝ)).coeff i‖₊) : NNReal) ≤
      ∑ i ∈ Finset.range p.natDegree, ‖(p.map (Rat.castHom ℝ)).coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun j => ‖(p.map (Rat.castHom ℝ)).coeff j‖₊) (fun _ _ => bot_le) hi
  have e := NNReal.coe_le_coe.mpr a
  simp only [NNReal.coe_sum,coe_nnNorm,Real.norm_eq_abs, coeff_map] at e
  simp only [coeff_map]
  rw [add_comm (2:ℝ)]
  exact add_lt_add_of_le_of_lt (div_le_div_of_nonneg_right e (abs_nonneg (p.leadingCoeff : ℝ))) one_lt_two

def subV (v : ℝ) := eval₂RingHom (Rat.castHom ℝ) v

theorem outside (p : ℚ[X]) (h : p ≠ 0) (v : ℝ) (hv : (cap p : ℝ) ≤ v) :
    subV v p ≠ 0 := by
  intro z
  have r : (p.map (Rat.castHom ℝ)).IsRoot v := by
    rw [IsRoot,eval_map]; exact z
  have a := r.norm_lt_cauchyBound (by simpa using h)
  have u := NNReal.coe_lt_coe.mpr a
  rw [coe_nnNorm, Real.norm_eq_abs] at u
  exact (u.trans (cap_gt p)).not_ge (hv.trans (le_abs_self v))

theorem away (p : Bi) (h : p ≠ 0) (B : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v : ℝ, (cap p.leadingCoeff : ℝ) ≤ v →
      v ≤ B → specialize v t p ≠ 0 := by
  let f (x : ℝ × ℝ) := eval₂ (subV x.2) x.1 p.reverse
  have c : Continuous f := by
    simp only [f,eval₂_eq_sum,Polynomial.sum,subV,coe_eval₂RingHom]
    fun_prop
  obtain ⟨u,w,o,_,a,b,g⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (isCompact_Icc (a := (cap p.leadingCoeff : ℝ)) (b := B)) (isOpen_ne_fun c continuous_const)
    (by
      rintro ⟨t,v⟩ ⟨ht,hv⟩
      change t = 0 at ht
      subst t
      change eval₂ (subV v) 0 p.reverse ≠ 0
      rw [eval₂_at_zero,coeff_zero_reverse]
      exact outside _ (leadingCoeff_ne_zero.mpr h) _ hv.1)
  filter_upwards [mem_of_superset (mem_nhdsWithin_of_mem_nhds
    (o.mem_nhds (a (Set.mem_singleton _)))) (Set.Subset.refl u),self_mem_nhdsWithin] with t ht pt
  intro v hv vb eq
  have nz : t ≠ 0 := ne_of_gt pt
  let _ := invertibleOfNonzero (inv_ne_zero nz)
  have r := (eval₂_reverse_eq_zero_iff (subV v) t⁻¹ p).mpr eq
  rw [invOf_eq_inv,inv_inv] at r
  exact g (show (t,v) ∈ u ×ˢ w from ⟨ht,b ⟨hv,vb⟩⟩) r
end
end PG.Arith
