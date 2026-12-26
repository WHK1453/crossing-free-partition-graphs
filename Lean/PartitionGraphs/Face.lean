import PartitionGraphs.Vi6
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Join
namespace PG.Visible
open Set
open scoped Pointwise Classical
noncomputable section
set_option maxHeartbeats 1400000
abbrev V := E 2
abbrev Form := V →ₗ[ℝ] ℝ
def Pointed (D : Set V) := ∀ x ∈ D, ∀ v : V, v ≠ 0 → ∃ t : ℝ, x + t • v ∉ D

theorem coords {f : Form} {v w : V} (a : f v ≠ 0) (b : f w = 0) (h : w ≠ 0) (y : V) :
    ∃ s t : ℝ, y = s • v + t • w := by
  have l : LinearIndependent ℝ ![v,w] := by
    rw [Fintype.linearIndependent_iff]
    intro t e
    rw [Fin.sum_univ_two] at e
    change t 0 • v + t 1 • w = 0 at e
    have m := congrArg f e
    simp only [map_add,map_smul,smul_eq_mul,b,mul_zero,add_zero,map_zero] at m
    have z := (mul_eq_zero.mp m).resolve_right a
    rw [z,zero_smul,zero_add] at e
    intro i
    fin_cases i
    · exact z
    · exact (smul_eq_zero.mp e).resolve_right h
  have s := l.span_eq_top_of_card_eq_finrank (by simp)
  have m : y ∈ Submodule.span ℝ (Set.range ![v,w]) := by rw [s]; trivial
  obtain ⟨t,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp m
  refine ⟨t 0,t 1,?_⟩
  rw [← e,Fin.sum_univ_two]; rfl

variable {C D : Set V} {u c : V} {f : Form}

theorem face_eq {x y : V} (h : ∀ z ∈ D, f u ≤ f z) (hx : x ∈ D) (hy : y ∈ D)
    {w : V} (e : f w = f u) (z : w ∈ openSegment ℝ x y) : f x = f u ∧ f y = f u := by
  obtain ⟨a,b,ha,hb,k,rfl⟩ := z
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  have q := congrArg (· * f u) k
  simp only [add_mul,one_mul] at q
  constructor
  · by_contra n
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne (h x hx) (Ne.symm n)) ha,
      mul_le_mul_of_nonneg_left (h y hy) hb.le]
  · by_contra n
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne (h y hy) (Ne.symm n)) hb,
      mul_le_mul_of_nonneg_left (h x hx) ha.le]

theorem endpoint (d : IsClosed D) (v : Convex ℝ D) (p : Pointed D) (du : u ∈ D)
    (h : ∀ z ∈ D, f u ≤ f z) (b : f c < f u) :
    ∃ e ∈ D.extremePoints ℝ, f e = f u := by
  by_cases ext : u ∈ D.extremePoints ℝ
  · exact ⟨u,ext,rfl⟩
  rw [mem_extremePoints_iff_left] at ext
  obtain ⟨x,hx,y,hy,o,n⟩ := by
    have t := mt (And.intro du) ext
    push Not at t
    exact t
  have k := (face_eq h hx hy rfl o).1
  obtain ⟨τ,nt⟩ := p u du (x-u) (sub_ne_zero.mpr n)
  let w := τ • (x-u)
  have nw : w ≠ 0 := fun e => nt (by change u + w ∈ D; rw [e,add_zero];exact du)
  have fw : f w = 0 := by simp [w,k]
  have s := (isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right
    (d.preimage (show Continuous fun t : ℝ => u + t • w by fun_prop))
  obtain ⟨r,⟨⟨r0,r1⟩,dr⟩,mr⟩ := s.exists_isGreatest ⟨0,⟨le_rfl,zero_le_one⟩,by simpa using du⟩
  change u + r • w ∈ D at dr
  have fr : f (u + r • w) = f u := by simp [fw]
  have lt : r < 1 := r1.lt_of_ne fun e => nt (by rw [e,one_smul] at dr;exact dr)
  have bound {z} (dz : z ∈ D) (fz : f z = f u) : ∃ t : ℝ, t ≤ r ∧ z = u + t • w := by
    obtain ⟨a,t,e⟩ := coords (f := f) (v := c-u) (by rw [map_sub]; exact sub_ne_zero.mpr b.ne) fw nw (z-u)
    have l := congrArg f e
    simp only [map_sub,map_add,map_smul,smul_eq_mul,fz,sub_self,fw,mul_zero,add_zero] at l
    have a0 := (mul_eq_zero.mp l.symm).resolve_right (sub_ne_zero.mpr b.ne)
    rw [a0,zero_smul,zero_add] at e
    have ez : z = u + t • w := by rw [← e];abel
    refine ⟨t,?_,ez⟩
    by_contra! m
    obtain ⟨a,ha,ha',o',_⟩ := Vi.sm (r-t) 0 (sub_pos.mpr lt) one_pos one_pos
    have eq : (1-a) • (u+r • w) + a • z = u + (r+a*(t-r)) • w := by rw [ez]; module
    have g := v dr dz (sub_nonneg.mpr ha') ha.le (by ring)
    rw [eq] at g
    have pos := mul_pos ha (sub_pos.mpr m)
    exact (not_le.mpr (by linarith : r < r+a*(t-r))) (mr ⟨⟨by linarith,by linarith⟩,g⟩)
  refine ⟨_,mem_extremePoints_iff_left.mpr ⟨dr,?_⟩,fr⟩
  intro X X' Y Y' o'
  obtain ⟨i,j⟩ := face_eq h X' Y' fr o'
  obtain ⟨a,aa,rfl⟩ := bound X' i
  obtain ⟨b,bb,rfl⟩ := bound Y' j
  obtain ⟨l,m,hl,hm,eq,t⟩ := o'
  have q : (l*a + m*b-r) • w = 0 := by
    linear_combination (norm := module) t - eq • u
  have z := (smul_eq_zero.mp q).resolve_right nw
  have ar : a = r := by
    by_contra n'
    nlinarith [mul_pos hl (sub_pos.mpr (aa.lt_of_ne n')),mul_nonneg hm.le (sub_nonneg.mpr bb)]
  rw [ar]
end
end PG.Visible
