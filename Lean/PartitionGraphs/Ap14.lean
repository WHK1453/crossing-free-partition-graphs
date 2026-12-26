import PartitionGraphs.Ap13

namespace PG.Ap

def I6 : Finset ℕ := Finset.range 30 \ {12, 17, 22, 27}

theorem ix_n : Ix.Nodup := by decide +kernel

theorem ix_m : Ix.toFinset = I6 := by decide +kernel

theorem n0 {J : Finset ℕ} (s : J ⊆ I6) (e : J.card = 6) : ∀ (N : ℕ) (c : ℕ → ℤ),
    ∑ i ∈ J, (c i).natAbs ≤ N → (∀ j, j < 6 → ∑ i ∈ J, c i * zf i j = 0) → ∀ i ∈ J, c i = 0 := by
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

noncomputable section

def Yp (i : ℕ) : E 5 := fun t =>
  ((i + 1 : ℕ) : ℝ) * if t.1 < 4 then (((T1.getD i []).getD t.1 0 : ℤ) : ℝ) else 1

theorem yp (i : ℕ) (t : Fin 5) : Yp i t = ((zf i t.1 : ℤ) : ℝ) := by
  have h := t.2
  unfold Yp zf zi
  rw [ite_eq_right (by omega : ¬t.1 = 5)]
  by_cases g : t.1 < 4
  · rw [ite_eq_left g, ite_eq_left g]
    push_cast
    rfl
  · rw [ite_eq_right g, ite_eq_right g, ite_eq_left (by omega : t.1 = 4)]
    push_cast
    rfl

theorem yr {J : Finset ℕ} (s : J ⊆ I6) (e : J.card = 6) (w : J → ℝ)
    (h : ∀ j, j < 6 → ∑ i, w i * ((zf i.1 j : ℤ) : ℝ) = 0) : w = 0 := by
  have ce : Fintype.card J = Fintype.card (Fin 6) := by
    rw [Fintype.card_coe, e, Fintype.card_fin]
  let f : J ≃ Fin 6 := Fintype.equivOfCardEq ce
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

theorem ya {J : Finset ℕ} (s : J ⊆ I6) (e : J.card = 6) :
    AffineIndependent ℝ (fun i : J => Yp i.1) := by
  rw [affineIndependent_iff_of_fintype]
  intro w w0 w1 i
  rw [Finset.weightedVSub_eq_linear_combination _ w0] at w1
  refine congrFun (yr s e w fun j hj => ?_) i
  by_cases g : j < 5
  · have a := congrFun w1 ⟨j, g⟩
    rw [Finset.sum_apply, Pi.zero_apply] at a
    rw [← a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, yp]
  · have : j = 5 := by omega
    subst this
    rw [← w0]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [zf]

theorem gq5 : Gq (I6.image Yp) := by
  intro T hT cT
  have ex : ∀ x : T, ∃ i ∈ I6, Yp i = x.1 := fun x => Finset.mem_image.1 (hT x.2)
  choose g g1 g2 using ex
  have gi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    rw [← g2 x, ← g2 y, h]
  have c1 : (Finset.univ.image g).card ≤ 6 := by
    rw [Finset.card_image_of_injective _ gi, Finset.card_univ, Fintype.card_coe]
    exact cT
  obtain ⟨J, j1, j2, j3⟩ := Finset.exists_subsuperset_card_eq (s := Finset.univ.image g) (t := I6)
    (n := 6) (fun i hi => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hi
      exact g1 x) c1 (by decide +kernel)
  have a := (ya j2 j3).comp_embedding
    ⟨fun x : T => (⟨g x, j1 (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩ : J), fun x y h =>
      gi (congrArg Subtype.val h)⟩
  have b : (fun i : J => Yp i.1) ∘ (fun x : T =>
      (⟨g x, j1 (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩ : J)) = fun x : T => x.1 := by
    funext x
    exact g2 x
  rw [← b]
  exact a

end

end PG.Ap
