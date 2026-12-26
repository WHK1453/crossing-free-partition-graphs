import PartitionGraphs.Face
namespace PG.Visible
open Set
open scoped Pointwise Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {C D N : Set V} {u w x : V} {f : Form}
def R (C : Set V) (x : V) := convexHull ℝ (insert x C)
def line (x y : V) (t : ℝ) := (1-t) • x + t • y
theorem line0 (x y) : line x y 0 = x := by simp [line]
theorem line1 (x y) : line x y 1 = y := by simp [line]
theorem memR (n : C.Nonempty) (v : Convex ℝ C) :
    x ∈ R C w ↔ ∃ c ∈ C, ∃ t ∈ Icc (0:ℝ) 1, line c w t = x := by
  rw [R,convexHull_insert n,v.convexHull_eq,mem_convexJoin]
  constructor
  · rintro ⟨_,rfl : _ = _,c,h,a,b,ha,hb,e,rfl⟩
    refine ⟨c,h,a,⟨ha,by linarith⟩,?_⟩
    rw [line,show 1-a = b by linarith,add_comm]
  · rintro ⟨c,h,t,⟨a,b⟩,rfl⟩
    exact ⟨w,rfl,c,h,t,1-t,a,by linarith,by ring,add_comm _ _⟩

theorem lineMem (hc : x ∈ C) (t : ℝ) (a : 0 ≤ t) (b : t ≤ 1) :
    line x w t ∈ R C w :=
  convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_insert_of_mem _ hc))
    (subset_convexHull ℝ _ (mem_insert _ _)) (sub_nonneg.mpr b) a (by ring)

theorem closer (c : IsCompact C) (n : C.Nonempty) (v : Convex ℝ C)
    (h : x ∈ R C w) (o : w ∉ C) (ne : x ≠ w) :
    Metric.infDist x C < Metric.infDist w C := by
  obtain ⟨a,ha,t,⟨t0,t1⟩,rfl⟩ := (memR n v).mp h
  obtain ⟨b,hb,e⟩ := c.isClosed.exists_infDist_eq_dist n w
  have l := t1.lt_of_ne fun z => ne (by rw [z,line1])
  have j : 0 < dist w b := dist_pos.mpr fun z => o (z ▸ hb)
  rw [e]
  refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (v ha hb (sub_nonneg.mpr t1) t0 (by ring))) ?_
  rw [line,dist_add_left,dist_smul₀,Real.norm_of_nonneg t0]
  nlinarith

theorem onlyFace (n : C.Nonempty) (v : Convex ℝ C) (h : ∀ z ∈ D, f w ≤ f z)
    (b : ∀ z ∈ C, f z < f w) (d : x ∈ D) (r : x ∈ R C w) : x = w := by
  obtain ⟨a,ha,t,⟨t0,t1⟩,rfl⟩ := (memR n v).mp r
  rcases t1.eq_or_lt with e|l
  · rw [e,line1]
  have i := h _ d
  rw [line,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at i
  nlinarith [mul_pos (sub_pos.mpr l) (sub_pos.mpr (b a ha))]

theorem start (cC : IsCompact C) (nc : C.Nonempty) (vC : Convex ℝ C)
    (cN : IsClosed N) (nn : N.Nonempty) (dn : Disjoint C N) :
    ∃ u ∈ N, (∀ q ∈ N, q ∈ R C u → q = u) ∧
    ∀ D ⊆ N, u ∈ D → Convex ℝ D → ∃ f : Form, (∀ z ∈ D, f u ≤ f z) ∧ ∀ z ∈ C, f z < f u := by
  obtain ⟨c,hc,mc⟩ := cC.exists_isMinOn nc (Metric.continuous_infDist_pt (s := N)).continuousOn
  obtain ⟨u,hu,eu⟩ := cN.exists_infDist_eq_dist nn c
  have mn : ∀ c' ∈ C, ∀ q ∈ N, dist c u ≤ dist c' q := fun c' h1 q h2 => by
    rw [← eu];exact (mc h1).trans (Metric.infDist_le_dist_of_mem h2)
  have o : u ∉ C := fun h => Set.disjoint_left.mp dn h hu
  have δ : 0 < dist c u := dist_pos.mpr fun e => o (e ▸ hc)
  refine ⟨u,hu,?_,?_⟩
  · intro q qn qr
    by_contra ne
    have b := closer cC nc vC qr o ne
    obtain ⟨y,hy,e⟩ := cC.isClosed.exists_infDist_eq_dist nc q
    rw [e,dist_comm] at b
    exact (mn y hy q qn).not_gt (b.trans_le (by rw [dist_comm c];exact Metric.infDist_le_dist_of_mem hc))
  intro D h du v
  have dj : Disjoint (C + Metric.ball (0:V) (dist c u)) D := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨c', h1, z, h2, rfl⟩ h3
    have t := mn c' h1 (c' + z) (h h3)
    rw [dist_eq_norm c'] at t
    have h2' : ‖z‖ < dist c u := by simpa using h2
    simp at t
    linarith
  obtain ⟨φ,r,p1,p2⟩ := geometric_hahn_banach_open (vC.add (convex_ball _ _))
    (Metric.isOpen_ball.add_left) v dj
  have ur : φ u = r := by
    refine le_antisymm ?_ (p2 u du)
    by_contra n
    obtain ⟨t,t0,t1,k,_⟩ := Vi.sm (φ c - φ u) 0 (sub_pos.2 (not_le.1 n)) one_pos one_pos
    have := p1 (c + (1 - t) • (u - c)) ⟨c,hc,(1-t) • (u-c),by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (by linarith),← dist_eq_norm,dist_comm u c]
      nlinarith,rfl⟩
    simp only [map_add,map_smul,map_sub,smul_eq_mul] at this
    linarith
  exact ⟨φ.toLinearMap,fun z hz => ur.trans_le (p2 z hz),
    fun z hz => (p1 z ⟨z,hz,0,Metric.mem_ball_self δ,add_zero z⟩).trans_eq ur.symm⟩

theorem compactTimes (c : IsCompact C) (n : C.Nonempty) (v : Convex ℝ C)
    (d : IsClosed N) (u e : V) :
    IsCompact {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ ∃ q ∈ N, q ∈ R C (line u e t)} := by
  let I := Icc (0:ℝ) 1
  let F (z : ℝ × V × ℝ) := line z.2.1 (line u e z.1) z.2.2
  have a : Continuous F := by unfold F line;fun_prop
  have i : IsCompact I := isCompact_Icc
  have b := ((i.prod (c.prod i)).inter_right (d.preimage a)).image continuous_fst
  convert b using 1
  ext t
  constructor
  · rintro ⟨ht,q,dq,hq⟩
    obtain ⟨x,hx,s,hs,rfl⟩ := (memR n v).mp hq
    exact ⟨(t,x,s),⟨⟨ht,hx,hs⟩,dq⟩,rfl⟩
  · rintro ⟨⟨t,x,s⟩,⟨⟨ht,hx,hs⟩,dq⟩,rfl⟩
    exact ⟨ht,_,dq,(memR n v).mpr ⟨x,hx,s,hs,rfl⟩⟩

theorem compactR (c : IsCompact C) (n : C.Nonempty) (v : Convex ℝ C) (w : V) :
    IsCompact (R C w) := by
  have a : Continuous (fun z : V × ℝ => line z.1 w z.2) := by unfold line;fun_prop
  convert (c.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).image a using 1
  ext x
  rw [memR n v]
  exact ⟨fun ⟨a,b,t,h,e⟩ => ⟨(a,t),⟨b,h⟩,e⟩,fun ⟨⟨a,t⟩,⟨b,h⟩,e⟩ => ⟨a,b,t,h,e⟩⟩
end
end PG.Visible
