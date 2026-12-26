import PartitionGraphs.ArithImports
import PartitionGraphs.Diagonal
namespace PG.Arith
noncomputable section
open Polynomial Filter Topology
abbrev Bi := Polynomial (Polynomial ℚ)
def specialize (c t : ℝ) : Bi →+* ℝ :=
  eval₂RingHom (eval₂RingHom (Rat.castHom ℝ) c) t⁻¹
def lexSign (p : Bi) : ℤ :=
  let a := p.leadingCoeff.leadingCoeff
  if 0 < a then 1 else if a < 0 then -1 else 0

theorem eventuallyPos (p : Polynomial ℝ) (h : 0 < p.leadingCoeff) :
    ∀ᶠ x in atTop, 0 < p.eval x := by
  rcases le_or_gt p.degree 0 with d|d
  · rw [degree_le_zero_iff.mp d] at h ⊢
    exact Eventually.of_forall fun x => by simpa using h
  · exact (p.tendsto_atTop_of_leadingCoeff_nonneg d h.le).eventually (eventually_gt_atTop 0)

theorem eventuallySign (p : Polynomial ℝ) :
    ∀ᶠ x in atTop, sgn (p.eval x) = sgn p.leadingCoeff := by
  rcases lt_trichotomy p.leadingCoeff 0 with h|h|h
  · filter_upwards [eventuallyPos (-p) (by simpa)] with x hx
    have u : p.eval x < 0 := by simpa using hx
    simp [sgn, u, h, not_lt_of_ge h.le, not_lt_of_ge u.le]
  · simp [leadingCoeff_eq_zero.mp h]
  · filter_upwards [eventuallyPos p h] with x hx
    simp [sgn, h, hx]

def asymp := Filter.map (fun z : ℝ × ℝ => specialize z.1 z.2)
  (atTop.curry (𝓝[>] (0:ℝ)))

theorem lexCorrect (p : Bi) : ∀ᶠ φ in asymp, sgn (φ p) = lexSign p := by
  rw [asymp, eventually_map, eventually_curry_iff]
  by_cases z : p = 0
  · simp [z, lexSign, sgn]
  let q := p.leadingCoeff
  have e : ∀ᶠ c in atTop, sgn (eval₂RingHom (Rat.castHom ℝ) c q) = lexSign p := by
    filter_upwards [eventuallySign (q.map (Rat.castHom ℝ))] with c hc
    rw [eval_map, leadingCoeff_map] at hc
    refine hc.trans ?_
    simp [q, sgn, lexSign]
  have n : lexSign p ≠ 0 := by
    have u : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr z)
    unfold q at u
    unfold lexSign
    dsimp
    split_ifs <;> first | norm_num; done | grind
  filter_upwards [e] with c hc
  let f := eval₂RingHom (Rat.castHom ℝ) c
  have w : f p.leadingCoeff ≠ 0 := fun b => n (hc.symm.trans ((sgzero _).mpr b))
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventuallySign (p.map f))] with t ht
  change sgn ((p.map f).eval t⁻¹) = _ at ht
  rw [eval_map, leadingCoeff_map_of_leadingCoeff_ne_zero f w] at ht
  exact ht.trans hc
end
end PG.Arith
