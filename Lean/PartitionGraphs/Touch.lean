import PartitionGraphs.Sight
namespace PG.Visible
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {C D : Set V} {u w c x e : V} {f : Form}

theorem along {s α β : ℝ} (hc : c ∈ C) (h : 0 < s) (l : s < 1)
    (ex : x = line c w s) (dx : x ∈ D) (v : Convex ℝ D)
    (early : ∀ t ∈ Ico (0:ℝ) 1, ∀ y ∈ D, y ∉ R C (line u w t))
    (clear : ∀ y ∈ D, y ∈ R C x → y = x)
    (ne : w ≠ c) {y : V} (dy : y ∈ D)
    (ey : y-x = α • (w-c) + β • (u-w)) :
    β ≤ 0 ∧ (β = 0 → 0 ≤ α) := by
  obtain ⟨t,ht,tt,a,b⟩ := Vi.sm (-α) (α-β) (sub_pos.mpr l) h one_pos
  have r := v dx dy (sub_nonneg.mpr tt) ht.le (by ring)
  have eq : (1-t) • x + t • y =
      (1-(s+t*α)) • c + (t*β) • u + (s+t*(α-β)) • w := by
    rw [show y = x + (α • (w-c) + β • (u-w)) by rw [← ey];abel,ex,line]
    module
  rw [eq] at r
  have a1 : s+t*α < 1 := by linarith
  constructor
  · by_contra! p
    have j := mul_pos ht p
    have g : 0 < s+t*α := by linarith
    let m := (s+t*(α-β))/(s+t*α)
    have m0 : 0 ≤ m := (div_pos b g).le
    have m1 : m < 1 := (div_lt_one g).mpr (by linarith)
    apply early m ⟨m0,m1⟩ _ r
    have k : (s+t*α)*m = s+t*(α-β) := mul_div_cancel₀ _ g.ne'
    have y' := lineMem (w := line u w m) hc _ g.le a1.le
    unfold line at y'
    rw [smul_add,smul_smul,smul_smul,k,show (s+t*α)*(1-m) = t*β by linarith] at y'
    rwa [add_assoc]
  · rintro rfl
    by_contra! p
    have g : 0 < s+t*α := by linarith
    have j := mul_neg_of_pos_of_neg ht p
    have y' := lineMem (w := x) hc _ (div_pos g h).le ((div_le_one h).mpr (by linarith))
    have k : ((s+t*α)/s)*s = s+t*α := div_mul_cancel₀ _ h.ne'
    have f' : line c x ((s+t*α)/s) = line c w (s+t*α) := by
      rw [ex,line,line,line,smul_add,smul_smul,smul_smul,k,← add_assoc,← add_smul]
      congr 2
      linarith
    rw [f'] at y'
    simp only [mul_zero,zero_smul,add_zero,sub_zero] at r
    have q := clear _ r y'
    rw [ex,line] at q
    have z : (t*α) • (w-c) = 0 := by rw [← sub_eq_zero.mpr q]; module
    exact ne (sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left j.ne))

theorem firstExtreme (hc : c ∈ C) (h : f c < f w) (k : f u = f w) (n : u ≠ w)
    {s : ℝ} (hs : 0 < s) (l : s < 1) (ex : x = line c w s)
    (dx : x ∈ D) (v : Convex ℝ D)
    (early : ∀ t ∈ Ico (0:ℝ) 1, ∀ y ∈ D, y ∉ R C (line u w t))
    (clear : ∀ y ∈ D, y ∈ R C x → y = x) :
    x ∈ D.extremePoints ℝ := by
  have p : f (w-c) ≠ 0 := by rw [map_sub]; exact (sub_pos.mpr h).ne'
  have q : f (u-w) = 0 := by rw [map_sub,k,sub_self]
  have nw := sub_ne_zero.mpr n
  have ne : w ≠ c := fun e => h.ne (congrArg f e.symm)
  refine mem_extremePoints_iff_left.mpr ⟨dx,?_⟩
  rintro y dy z dz ⟨a,b,ha,hb,ab,m⟩
  obtain ⟨i,j,r⟩ := coords p q nw (y-x)
  obtain ⟨i',j',r'⟩ := coords p q nw (z-x)
  obtain ⟨u1,u2⟩ := along hc hs l ex dx v early clear ne dy r
  obtain ⟨v1,v2⟩ := along hc hs l ex dx v early clear ne dz r'
  have e : (a*i+b*i') • (w-c) + (a*j+b*j') • (u-w) = 0 := by
    calc
      _ = a • (y-x) + b • (z-x) := by rw [r,r'];module
      _ = 0 := by rw [smul_sub,smul_sub,sub_add_sub_comm,m,← add_smul,ab,one_smul,sub_self]
  have fe := congrArg f e
  simp only [map_add,map_smul,q,map_zero,smul_eq_mul,mul_zero,add_zero] at fe
  have g := (mul_eq_zero.mp fe).resolve_right p
  rw [g,zero_smul,zero_add] at e
  have t := (smul_eq_zero.mp e).resolve_right nw
  have j0 : j = 0 := by
    by_contra h'
    linarith [mul_neg_of_pos_of_neg ha (u1.lt_of_ne h'),mul_nonpos_of_nonneg_of_nonpos hb.le v1]
  have j1 : j' = 0 := by rw [j0,mul_zero,zero_add] at t;exact (mul_eq_zero.mp t).resolve_left hb.ne'
  have i0 : i = 0 := by
    by_contra h'
    linarith [mul_pos ha ((u2 j0).lt_of_ne (Ne.symm h')),mul_nonneg hb.le (v2 j1)]
  exact sub_eq_zero.mp (by simpa [i0,j0] using r)
end
end PG.Visible
