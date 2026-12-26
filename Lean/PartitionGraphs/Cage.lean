import PartitionGraphs.CageData
namespace PG.Cage
noncomputable section
set_option maxHeartbeats 1500000
def y := pt 3 q

theorem yi {i j : ℕ} (hi : i < 25) (hj : j < 25) (e : y i = y j) : i = j :=
  Ap.ij_s inj (Finset.Subset.refl _) i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) e

theorem bound {a b c d : ℕ} (h : a < 25) (h1 : b < a) (h2 : c < b) (h3 : d < c) :
    24033 ≤ (dd a b c d).natAbs := by
  have r := lows a h
  simp only [low,List.all_eq_true,List.mem_range,decide_eq_true_eq] at r
  exact r b h1 c h2 d h3

theorem z4s {a b c d : ℕ} (h : a < 25) (h1 : b < a) (h2 : c < b) (h3 : d < c) :
    dd a b c d ≠ 0 := by
  have r := bound h h1 h2 h3
  omega
theorem ex_s {n : ℕ} {U : Finset ℕ} (h : U ⊆ Finset.range 25) (c : U.card = n) (g : ℕ → ℝ)
    (z : ∀ i, i ∉ U → g i = 0) :
    ∑ i ∈ Finset.range 25, g i = ∑ k : Fin n, g (U.orderEmbOfFin c k) := by
  rw [← Finset.sum_subset h fun i _ b => z i b]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ U c, Finset.sum_map]
  rfl

def Dp (w : ℕ → ℝ) : Prop := ∑ i ∈ Finset.range 25, w i = 0 ∧
  ∀ t, t < 3 → ∑ i ∈ Finset.range 25, w i * (q i t : ℝ) = 0

def sp (w : ℕ → ℝ) : Finset ℕ := by classical exact (Finset.range 25).filter fun i => w i ≠ 0

theorem sp_m {w : ℕ → ℝ} {i : ℕ} : i ∈ sp w ↔ i < 25 ∧ w i ≠ 0 := by
  unfold sp
  rw [Finset.mem_filter, Finset.mem_range]

theorem c4 {w : ℕ → ℝ} (d : Dp w) (h : (sp w).card ≤ 4) : ∀ i, i < 25 → w i = 0 := by
  obtain ⟨U, u1, u2, u3⟩ := Finset.exists_subsuperset_card_eq (n := 4)
    (show sp w ⊆ Finset.range 25 from fun i hi => Finset.mem_range.2 (sp_m.1 hi).1) h (by simp)
  have z : ∀ i, i ∈ Finset.range 25 → i ∉ U → w i = 0 := fun i hi n => by
    by_contra k
    exact n (u1 (sp_m.2 ⟨Finset.mem_range.1 hi, k⟩))
  have ez : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range 25, w i * g i =
      ∑ k : Fin 4, w (U.orderEmbOfFin u3 k) * g (U.orderEmbOfFin u3 k) := by
    intro g
    have := ex_s u2 u3 (fun i => if i ∈ U then w i * g i else 0) fun i hi => ite_eq_right hi
    rw [← Finset.sum_congr rfl fun i hi => ?_, this]
    · exact Finset.sum_congr rfl fun k _ => ite_eq_left (Finset.orderEmbOfFin_mem U u3 k)
    · show (if i ∈ U then w i * g i else 0) = w i * g i
      split
      · rfl
      · rename_i n
        rw [z i hi n, zero_mul]
  have mo : ∀ i j : Fin 4, i < j → U.orderEmbOfFin u3 i < U.orderEmbOfFin u3 j :=
    fun i j l => (U.orderEmbOfFin u3).strictMono l
  have lt := Finset.mem_range.1 (u2 (Finset.orderEmbOfFin_mem U u3 3))
  have nz := z4s lt (mo 2 3 (by decide)) (mo 1 2 (by decide)) (mo 0 1 (by decide))
  have s0 := d.1
  have s1 := d.2 0 (by omega)
  have s2 := d.2 1 (by omega)
  have s3 := d.2 2 (by omega)
  have s0' : ∑ i ∈ Finset.range 25, w i * 1 = 0 := by simpa using s0
  rw [ez, Fin.sum_univ_four] at s0' s1 s2 s3
  have al : ∀ i, i ∈ U → ∃ k, U.orderEmbOfFin u3 k = i := by
    intro i hi
    have : i ∈ Finset.univ.map (U.orderEmbOfFin u3).toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
      exact hi
    obtain ⟨k, _, e⟩ := Finset.mem_map.1 this
    exact ⟨k, e⟩
  generalize U.orderEmbOfFin u3 = e at *
  have nz' : ((dd (e 3) (e 2) (e 1) (e 0) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 nz
  unfold dd at nz'
  push_cast at nz'
  have k3 : w (e 3) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left nz'
    linear_combination
      (s1 - (q (e 0) 0 : ℝ) * s0') * (((q (e 2) 1 : ℝ) - q (e 0) 1) * ((q (e 1) 2 : ℝ) - q (e 0) 2)
        - ((q (e 2) 2 : ℝ) - q (e 0) 2) * ((q (e 1) 1 : ℝ) - q (e 0) 1)) +
      (s2 - (q (e 0) 1 : ℝ) * s0') * (((q (e 2) 2 : ℝ) - q (e 0) 2) * ((q (e 1) 0 : ℝ) - q (e 0) 0)
        - ((q (e 2) 0 : ℝ) - q (e 0) 0) * ((q (e 1) 2 : ℝ) - q (e 0) 2)) +
      (s3 - (q (e 0) 2 : ℝ) * s0') * (((q (e 2) 0 : ℝ) - q (e 0) 0) * ((q (e 1) 1 : ℝ) - q (e 0) 1)
        - ((q (e 2) 1 : ℝ) - q (e 0) 1) * ((q (e 1) 0 : ℝ) - q (e 0) 0))
  have k2 : w (e 2) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left nz'
    linear_combination
      (s1 - (q (e 0) 0 : ℝ) * s0') * (((q (e 1) 1 : ℝ) - q (e 0) 1) * ((q (e 3) 2 : ℝ) - q (e 0) 2)
        - ((q (e 1) 2 : ℝ) - q (e 0) 2) * ((q (e 3) 1 : ℝ) - q (e 0) 1)) +
      (s2 - (q (e 0) 1 : ℝ) * s0') * (((q (e 1) 2 : ℝ) - q (e 0) 2) * ((q (e 3) 0 : ℝ) - q (e 0) 0)
        - ((q (e 1) 0 : ℝ) - q (e 0) 0) * ((q (e 3) 2 : ℝ) - q (e 0) 2)) +
      (s3 - (q (e 0) 2 : ℝ) * s0') * (((q (e 1) 0 : ℝ) - q (e 0) 0) * ((q (e 3) 1 : ℝ) - q (e 0) 1)
        - ((q (e 1) 1 : ℝ) - q (e 0) 1) * ((q (e 3) 0 : ℝ) - q (e 0) 0))
  have k1 : w (e 1) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left nz'
    linear_combination
      (s1 - (q (e 0) 0 : ℝ) * s0') * (((q (e 3) 1 : ℝ) - q (e 0) 1) * ((q (e 2) 2 : ℝ) - q (e 0) 2)
        - ((q (e 3) 2 : ℝ) - q (e 0) 2) * ((q (e 2) 1 : ℝ) - q (e 0) 1)) +
      (s2 - (q (e 0) 1 : ℝ) * s0') * (((q (e 3) 2 : ℝ) - q (e 0) 2) * ((q (e 2) 0 : ℝ) - q (e 0) 0)
        - ((q (e 3) 0 : ℝ) - q (e 0) 0) * ((q (e 2) 2 : ℝ) - q (e 0) 2)) +
      (s3 - (q (e 0) 2 : ℝ) * s0') * (((q (e 3) 0 : ℝ) - q (e 0) 0) * ((q (e 2) 1 : ℝ) - q (e 0) 1)
        - ((q (e 3) 1 : ℝ) - q (e 0) 1) * ((q (e 2) 0 : ℝ) - q (e 0) 0))
  have k0 : w (e 0) = 0 := by linarith
  intro i hi
  by_cases g : i ∈ U
  · obtain ⟨k, rfl⟩ := al i g
    fin_cases k
    · exact k0
    · exact k1
    · exact k2
    · exact k3
  · exact z i (Finset.mem_range.2 hi) g

def S : Finset (E 3) := (Finset.range 25).image y

theorem S_m {x : E 3} : x ∈ S ↔ ∃ i, i < 25 ∧ y i = x := by
  unfold S
  rw [Finset.mem_image]
  exact exists_congr fun i => and_congr_left' Finset.mem_range

theorem S_j : Set.InjOn y (Finset.range 25 : Finset ℕ) := fun _ hi _ hj e =>
  yi (Finset.mem_range.1 (Finset.mem_coe.1 hi)) (Finset.mem_range.1 (Finset.mem_coe.1 hj)) e

theorem S_c : S.card = 25 := by
  unfold S
  rw [Finset.card_image_of_injOn S_j, Finset.card_range]

theorem gq : Gq S := by
  classical
  intro T hT cT
  rw [affineIndependent_iff]
  intro s w h0 h1 e he
  let W : E 3 → ℝ := fun p => if h : p ∈ T then if (⟨p, h⟩ : T) ∈ s then w ⟨p, h⟩ else 0 else 0
  have W1 : ∀ p, p ∉ T → W p = 0 := fun p hp => dite_eq_right hp
  have W2 : ∀ p : T, W p = if p ∈ s then w p else 0 := fun p => dite_eq_left p.2
  have k : ∀ g : E 3 → ℝ, ∑ i ∈ Finset.range 25, W (y i) * g (y i) = ∑ x ∈ s, w x * g x := by
    intro g
    have a : ∑ i ∈ Finset.range 25, W (y i) * g (y i) = ∑ p ∈ S, W p * g p := by
      unfold S
      rw [Finset.sum_image S_j]
    rw [a, ← Finset.sum_subset hT fun p _ hp => by rw [W1 p hp, zero_mul],
      ← Finset.sum_coe_sort T fun p => W p * g p, ← Finset.sum_subset (Finset.subset_univ s)]
    · exact Finset.sum_congr rfl fun x hx => by rw [W2, ite_eq_left hx]
    · intro x _ hx
      rw [W2, ite_eq_right hx, zero_mul]
  have d : Dp fun i => W (y i) := by
    refine ⟨?_, fun t ht => ?_⟩
    · have := k fun _ => 1
      simp only [mul_one] at this
      rw [this]
      exact h0
    · have a := k fun p => p ⟨t, ht⟩
      have b := congrFun h1 ⟨t, ht⟩
      rw [Finset.sum_apply] at b
      exact a.trans b
  have c : (sp fun i => W (y i)).card ≤ 4 := by
    refine le_trans ?_ cT
    refine Finset.card_le_card_of_injOn y (fun i hi => ?_) fun i hi j hj r => ?_
    · by_contra o
      exact (sp_m.1 (Finset.mem_coe.1 hi)).2 (W1 _ o)
    · exact yi (sp_m.1 (Finset.mem_coe.1 hi)).1 (sp_m.1 (Finset.mem_coe.1 hj)).1 r
  obtain ⟨i, hi, r⟩ := S_m.1 (hT e.2)
  have := c4 d c i hi
  rw [r, W2, ite_eq_left he] at this
  exact this


def A (i : Fin 13) := pa 3 25 q col i.val

theorem colors : (List.range 13).all (fun j => (List.range 25).any (fun i => decide (col i = j))) = true := by
  decide +kernel

theorem singles : (List.range 25).all (fun i => decide (i < 18) ||
    (List.range 25).all fun j => decide (col j ≠ col i) || decide (j = i)) = true := by
  decide +kernel

theorem exactCage : S.card = 25 ∧ Gq S ∧ Iz S ∧ ¬(G S 13).Connected ∧
    ∃ P : Vx S 13, P.val = Finset.univ.image A ∧ (G S 13).IsIsolated P := by
  obtain ⟨v,s⟩ := Ap.sb_s sep
  have u : Finset.univ.biUnion A = S := by
    ext x
    rw [Finset.mem_biUnion,S_m]
    constructor
    · rintro ⟨j,_,h⟩
      obtain ⟨i,l,_,r⟩ := pa_mem.1 h
      exact ⟨i,l,r⟩
    · rintro ⟨i,l,rfl⟩
      exact ⟨⟨col i,v i l⟩,Finset.mem_univ _,pa_mem.2 ⟨i,l,rfl,rfl⟩⟩
  have res := iso' 13 (Fintype.card_fin 13) A (fun j => by
    have r := colors
    simp only [List.all_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq] at r
    obtain ⟨i,l,e⟩ := r j j.isLt
    exact ⟨_,pa_mem.2 ⟨i,l,e,rfl⟩⟩)
    (fun a b n => s a a.isLt b b.isLt (fun e => n (Fin.ext e))) (by
      intro a b n x hx m
      obtain ⟨i,l,e,rfl⟩ := pa_mem.1 hx
      have r : i < 18 := by
        have o := singles
        simp only [List.all_eq_true,Bool.or_eq_true,List.mem_range,decide_eq_true_eq] at o
        rcases o i l with t|t
        · exact t
        obtain ⟨z,hz⟩ := m
        obtain ⟨ne,hz⟩ := Finset.mem_erase.1 hz
        obtain ⟨j,l',f,rfl⟩ := pa_mem.1 hz
        exact (ne (congrArg _ ((t j l').resolve_left (not_not.mpr (f.trans e.symm))))).elim
      have t := blocks
      simp only [cover,List.all_eq_true,List.any_eq_true,List.mem_range,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq] at t
      obtain ⟨w,_,⟨⟨wi,wj⟩,_⟩,h⟩ := (t i r b b.isLt).resolve_left
        (fun f => n (Fin.ext (e.symm.trans f)))
      obtain ⟨d,lw,z⟩ := ok_s le_rfl (tb0 3 T) h
      rw [wi,wj] at z
      exact ⟨⟨w.b,lw⟩,fun eq => d ((congrArg Fin.val eq).trans wj.symm),z⟩)
    ⟨0,1,by decide,tw_s le_rfl (i := 0) (j := 1) (by decide +kernel),
      tw_s le_rfl (i := 3) (j := 4) (by decide +kernel)⟩
  rw [u] at res
  obtain ⟨_,P,Q,e,n,i,_⟩ := res
  refine ⟨S_c,gq,?_,nc i n,P,e,i⟩
  intro x hx t
  obtain ⟨j,_,rfl⟩ := S_m.1 hx
  exact ⟨q j t.val,rfl⟩
end
end PG.Cage
