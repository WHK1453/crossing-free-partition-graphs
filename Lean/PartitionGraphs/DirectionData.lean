import PartitionGraphs.Ap17
namespace PG.Ap.Dir
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def vec (i : ℕ) := (List.range 5).map fun j => (zf i j % 524287).toNat
def data := Ix.map vec
theorem test0 : sj (dd 2) data 0 = true := by decide +kernel
theorem test1 : sj (dd 2) data 1 = true := by decide +kernel
theorem test2 : sj (dd 2) data 2 = true := by decide +kernel
theorem test3 : sj (dd 2) data 3 = true := by decide +kernel
theorem test4 : sj (dd 2) data 4 = true := by decide +kernel
theorem test5 : sj (dd 2) data 5 = true := by decide +kernel
theorem test6 : sj (dd 2) data 6 = true := by decide +kernel
theorem test7 : sj (dd 2) data 7 = true := by decide +kernel
theorem test8 : sj (dd 2) data 8 = true := by decide +kernel
theorem test9 : sj (dd 2) data 9 = true := by decide +kernel
theorem test10 : sj (dd 2) data 10 = true := by decide +kernel
theorem test11 : sj (dd 2) data 11 = true := by decide +kernel
theorem test12 : sj (dd 2) data 12 = true := by decide +kernel
theorem test13 : sj (dd 2) data 13 = true := by decide +kernel
theorem test14 : sj (dd 2) data 14 = true := by decide +kernel
theorem test15 : sj (dd 2) data 15 = true := by decide +kernel
theorem test16 : sj (dd 2) data 16 = true := by decide +kernel
theorem test17 : sj (dd 2) data 17 = true := by decide +kernel
theorem test18 : sj (dd 2) data 18 = true := by decide +kernel
theorem test19 : sj (dd 2) data 19 = true := by decide +kernel
theorem test20 : sj (dd 2) data 20 = true := by decide +kernel
theorem test21 : sj (dd 2) data 21 = true := by decide +kernel
theorem test22 : sj (dd 2) data 22 = true := by decide +kernel
theorem test23 : sj (dd 2) data 23 = true := by decide +kernel
theorem test24 : sj (dd 2) data 24 = true := by decide +kernel
theorem test25 : sj (dd 2) data 25 = true := by decide +kernel
theorem certified : dd 3 data = true := by
  apply sj_s
  intro j hj
  have u : j < 26 := hj
  interval_cases j
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15
  · exact test16
  · exact test17
  · exact test18
  · exact test19
  · exact test20
  · exact test21
  · exact test22
  · exact test23
  · exact test24
  · exact test25
theorem rg (i j : ℕ) : j < 5 → (vec i).getD j 0 = (zf i j % 524287).toNat := by
  intro h
  unfold vec
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem rw_w (i : ℕ) : Wf 5 (vec i) := by
  refine ⟨by simp [vec], fun j => ?_⟩
  by_cases h : j < 5
  · rw [rg i j h]
    have a := Int.emod_lt_of_pos (zf i j) (show (0 : ℤ) < 524287 by norm_num)
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [vec]; omega)]
    norm_num

theorem md {J : List ℕ} (s : J.Sublist Ix) (e : J.length = 5) (c : ℕ → ℤ)
    (h : ∀ j, j < 5 → (J.map fun i => c i * zf i j).sum = 0) : ∀ i ∈ J, (524287 : ℤ) ∣ c i := by
  have t := dd_s 3 (Ix.map vec) certified (fun u hu => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu
    exact rw_w i) (J.map fun i => (c i, vec i)) (by
      rw [List.map_map]
      exact s.map vec) (by rw [List.length_map, e]) (fun j hj => by
      have k : ∀ M : List ℕ, (524287 : ℤ) ∣ (M.map fun i => c i * zf i j).sum -
          co (M.map fun i => (c i, vec i)) j := by
        intro M
        induction M with
        | nil => simp [co]
        | cons i M ih =>
          have a : co ((i :: M).map fun i => (c i, vec i)) j =
              c i * (((vec i).getD j 0 : ℕ) : ℤ) + co (M.map fun i => (c i, vec i)) j := by
            simp [co]
          rw [a, List.map_cons, List.sum_cons, rg i j hj,
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)), Int.emod_def]
          obtain ⟨x, hx⟩ := ih
          refine ⟨x + c i * (zf i j / 524287), ?_⟩
          linear_combination hx
      have := k J
      rw [h j hj, zero_sub, dvd_neg] at this
      exact this)
  intro i hi
  exact t _ (List.mem_map.2 ⟨i, hi, rfl⟩)

theorem n0 {J : Finset ℕ} (s : J ⊆ I6) (e : J.card = 5) : ∀ (N : ℕ) (c : ℕ → ℤ),
    ∑ i ∈ J, (c i).natAbs ≤ N → (∀ j, j < 5 → ∑ i ∈ J, c i * zf i j = 0) → ∀ i ∈ J, c i = 0 := by
  have nd : (Ix.filter fun i => decide (i ∈ J)).Nodup := ix_n.filter _
  have t : (Ix.filter fun i => decide (i ∈ J)).toFinset = J := by
    ext i
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← List.mem_toFinset, ix_m]
    exact s h
  intro N
  induction N with
  | zero =>
    intro c h _ i hi
    have := Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) hi
    have : (c i).natAbs ≤ 0 := this.trans h
    omega
  | succ N ih =>
    intro c h r
    have a := md (J := Ix.filter fun i => decide (i ∈ J)) List.filter_sublist
      (by rw [← List.toFinset_card_of_nodup nd, t, e]) c (fun j hj => by
        rw [← List.sum_toFinset _ nd, t]
        exact r j hj)
    have a' : ∀ i ∈ J, c i = 524287 * (c i / 524287) := by
      intro i hi
      exact (Int.mul_ediv_cancel' (a i (by rw [← List.mem_toFinset, t]; exact hi))).symm
    by_cases z : ∀ i ∈ J, c i = 0
    · exact z
    · push Not at z
      obtain ⟨i0, h0, z0⟩ := z
      have b := ih (fun i => c i / 524287) (by
        have : ∑ i ∈ J, (c i / 524287).natAbs < ∑ i ∈ J, (c i).natAbs := by
          refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i0, h0, ?_⟩
          · have := a' i hi
            omega
          · have := a' i0 h0
            omega
        omega) (fun j hj => by
          have k : (524287 : ℤ) * ∑ i ∈ J, c i / 524287 * zf i j = 0 := by
            rw [← r j hj, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← mul_assoc, ← a' i hi]
          exact (mul_eq_zero.1 k).resolve_left (by norm_num))
      intro i hi
      rw [a' i hi]
      have b' : c i / 524287 = 0 := b i hi
      rw [b', mul_zero]

theorem yr {J : Finset ℕ} (s : J ⊆ I6) (e : J.card = 5) (w : J → ℝ)
    (h : ∀ j, j < 5 → ∑ i, w i * ((zf i.1 j : ℤ) : ℝ) = 0) : w = 0 := by
  have ce : Fintype.card J = Fintype.card (Fin 5) := by
    rw [Fintype.card_coe, e, Fintype.card_fin]
  let f : J ≃ Fin 5 := Fintype.equivOfCardEq ce
  let M : Matrix J J ℤ := fun i j => zf i.1 (f j).1
  have d0 : M.det ≠ 0 := by
    intro d
    obtain ⟨v, v0, v1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
    apply v0
    have t := n0 s e _ (fun i => if h : i ∈ J then v ⟨i, h⟩ else 0) le_rfl (fun j hj => by
      have a := congrFun v1 (f.symm ⟨j, hj⟩)
      rw [← Finset.sum_coe_sort J]
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply] at a
      rw [← a]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dite_eq_left i.2]
      show v i * zf i.1 j = v i * zf i.1 (f (f.symm ⟨j, hj⟩)).1
      rw [Equiv.apply_symm_apply])
    funext i
    have a := t i.1 i.2
    rw [dite_eq_left i.2] at a
    exact a
  have d1 : (M.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have a := (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [RingHom.mapMatrix_apply] at a
    rw [a]
    exact Int.cast_ne_zero.2 d0
  refine Matrix.eq_zero_of_vecMul_eq_zero d1 ?_
  funext j
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
  exact h (f j).1 (f j).2


theorem independent {J : Finset ℕ} (s : J ⊆ I6) (e : J.card = 5) :
    LinearIndependent ℝ (fun i : J => Yp i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro w h i
  have u := yr s e w (by
    intro j hj
    have v := congrFun h (⟨j,hj⟩ : Fin 5)
    simpa only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,yp,Pi.zero_apply] using v)
  rw [u]; rfl
end PG.Ap.Dir
