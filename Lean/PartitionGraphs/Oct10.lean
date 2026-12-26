import PartitionGraphs.Oct9

namespace PG.Oct

noncomputable section

theorem vw {f : ℕ → ℕ} {s : ℕ → ℤ} {w : ℕ → ℝ} {t : ℝ} {a b : ℕ} (n : a ≠ b)
    (h : ∀ i, i < 8 → w i = t * s i) (t0 : t ≠ 0) (h1 : ∀ i, i < 8 → 0 < w i → f i = a)
    (h2 : ∀ i, i < 8 → w i < 0 → f i = b) {o : It} (ho : o ∈ F) (v : vs s o) : vi f o := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bn_s (List.all_eq_true.1 F_b o ho)
  have t2 : 0 < t * t := mul_self_pos.2 t0
  have e : ∀ i j, i < 8 → j < 8 → 0 < s i * s j → f i = f j := by
    intro i j hi hj p
    have p' : (0 : ℝ) < (s i : ℝ) * (s j : ℝ) := by exact_mod_cast p
    have r : 0 < w i * w j := by
      rw [h i hi, h j hj]
      have := mul_pos t2 p'
      nlinarith
    rcases mul_pos_iff.1 r with r | r
    · rw [h1 i hi r.1, h1 j hj r.2]
    · rw [h2 i hi r.1, h2 j hj r.2]
  have e' : ∀ i j, i < 8 → j < 8 → s i * s j < 0 → f i ≠ f j := by
    intro i j hi hj p
    have p' : (s i : ℝ) * (s j : ℝ) < 0 := by exact_mod_cast p
    have r : w i * w j < 0 := by
      rw [h i hi, h j hj]
      have := mul_neg_of_pos_of_neg t2 p'
      nlinarith
    rcases mul_neg_iff.1 r with r | r
    · rw [h1 i hi r.1, h2 j hj r.2]
      exact n
    · rw [h2 i hi r.1, h1 j hj r.2]
      exact n.symm
  exact ⟨e _ _ b1 b2 v.1, e _ _ b1 b3 v.2.1, e _ _ b4 b5 v.2.2.1, e' _ _ b6 b1 v.2.2.2⟩

theorem ib {f : ℕ → ℕ} {a b : ℕ} (n : a ≠ b) : ∀ (m : ℕ) (w : ℕ → ℝ), Dp w → (sp w).card ≤ m →
    (∃ i, i < 8 ∧ w i ≠ 0) → (∀ i, i < 8 → 0 < w i → f i = a) →
    (∀ i, i < 8 → w i < 0 → f i = b) → Bd f := by
  intro m
  induction m with
  | zero =>
    rintro w d c ⟨i, hi, k⟩ _ _
    exact absurd (c4 d (by omega) i hi) k
  | succ m ih =>
    rintro w d c ⟨i, hi, k⟩ h1 h2
    by_cases g : (sp w).card ≤ 4
    · exact absurd (c4 d g i hi) k
    obtain ⟨U, u1, u3⟩ := Finset.exists_subset_card_eq (show 5 ≤ (sp w).card by omega)
    have u2 : U ⊆ Finset.range 8 := fun i hi => Finset.mem_range.2 (sp_m.1 (u1 hi)).1
    obtain ⟨s, s1, s2, s3, o, ho, v⟩ := gz u2 u3
    obtain ⟨j, hj, mj⟩ := Finset.exists_min_image U (fun i => |w i / (s i : ℝ)|)
      (Finset.card_pos.1 (by omega))
    have jw := sp_m.1 (u1 hj)
    have js : (s j : ℝ) ≠ 0 := Int.cast_ne_zero.2 (s1 j hj)
    obtain ⟨t, ht⟩ : ∃ t, t = w j / (s j : ℝ) := ⟨_, rfl⟩
    have t0 : t ≠ 0 := by
      rw [ht]
      exact div_ne_zero jw.2 js
    have ab : ∀ i, i ∈ U → |t * (s i : ℝ)| ≤ |w i| := by
      intro i hi
      have r := mj i hi
      have is : (s i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (s1 i hi)
      rw [← ht, abs_div, le_div_iff₀ (abs_pos.2 is), ← abs_mul] at r
      exact r
    have ou : ∀ i, i ∉ U → t * (s i : ℝ) = 0 := by
      intro i hi
      rw [s2 i hi, Int.cast_zero, mul_zero]
    have ab' : ∀ i, |t * (s i : ℝ)| ≤ |w i| := by
      intro i
      by_cases e : i ∈ U
      · exact ab i e
      · rw [ou i e, abs_zero]
        exact abs_nonneg _
    let w' : ℕ → ℝ := fun i => w i - t * (s i : ℝ)
    have d' : Dp w' := by
      refine ⟨?_, fun x hx => ?_⟩
      · show ∑ i ∈ Finset.range 8, (w i - t * (s i : ℝ)) = 0
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, d.1, s3.1]
        ring
      · have : ∀ i, w' i * (q i x : ℝ) = w i * (q i x : ℝ) - t * ((s i : ℝ) * (q i x : ℝ)) := by
          intro i
          show (w i - t * (s i : ℝ)) * (q i x : ℝ) = _
          ring
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.mul_sum,
          d.2 x hx, s3.2 x hx]
        ring
    by_cases z : ∃ i, i < 8 ∧ w' i ≠ 0
    · refine ih w' d' ?_ z ?_ ?_
      · have : sp w' ⊂ sp w := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨j, u1 hj, fun h => (sp_m.1 h).2 ?_⟩
            show w j - t * (s j : ℝ) = 0
            rw [ht, div_mul_cancel₀ _ js, sub_self]
          · intro i hi
            obtain ⟨p1, p2⟩ := sp_m.1 hi
            refine sp_m.2 ⟨p1, fun p3 => p2 ?_⟩
            have := ab' i
            rw [p3, abs_zero] at this
            show w i - t * (s i : ℝ) = 0
            rw [p3, abs_nonpos_iff.1 this, sub_zero]
        have := Finset.card_lt_card this
        omega
      · intro i hi p
        refine h1 i hi ?_
        by_contra r
        have r1 := ab' i
        rw [abs_of_nonpos (not_lt.1 r)] at r1
        have r2 := neg_abs_le (t * (s i : ℝ))
        have p' : 0 < w i - t * (s i : ℝ) := p
        linarith
      · intro i hi p
        refine h2 i hi ?_
        by_contra r
        have r1 := ab' i
        rw [abs_of_nonneg (not_lt.1 r)] at r1
        have r2 := le_abs_self (t * (s i : ℝ))
        have p' : w i - t * (s i : ℝ) < 0 := p
        linarith
    · refine ⟨o, ho, vw n (t := t) (fun i hi => ?_) t0 h1 h2 ho v⟩
      by_contra p
      exact z ⟨i, hi, sub_ne_zero.2 p⟩

theorem yq : ∀ i, i < 8 → ∀ j, j < 8 → q i 0 = q j 0 → q i 1 = q j 1 → q i 2 = q j 2 → i = j := by decide +kernel

theorem yi {i j : ℕ} (hi : i < 8) (hj : j < 8) (e : y i = y j) : i = j :=
  yq i hi j hj (Int.cast_injective (congrFun e 0 : (q i 0 : ℝ) = (q j 0 : ℝ)))
    (Int.cast_injective (congrFun e 1 : (q i 1 : ℝ) = (q j 1 : ℝ)))
    (Int.cast_injective (congrFun e 2 : (q i 2 : ℝ) = (q j 2 : ℝ)))

theorem sb1 (f : ℕ → ℕ) (a : ℕ) (g : E 3 → ℝ) :
    ∑ p ∈ bk f a, g p = ∑ i ∈ Finset.range 8, if f i = a then g (y i) else 0 := by
  unfold bk pa
  rw [Finset.sum_image, Finset.sum_filter]
  intro i hi j hj e
  exact yi (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1)
    (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1) e

theorem id' {f : ℕ → ℕ} {a b : ℕ} (n : a ≠ b)
    (h : ¬Disjoint (hu (bk f a)) (hu (bk f b))) : Bd f := by
  obtain ⟨x, h1, h2⟩ := Set.not_disjoint_iff.1 h
  obtain ⟨u, u1, u2, u3⟩ := Finset.mem_convexHull'.1 h1
  obtain ⟨v, v1, v2, v3⟩ := Finset.mem_convexHull'.1 h2
  have m : ∀ {i c}, i < 8 → f i = c → y i ∈ bk f c := fun hi e => pa_mem.2 ⟨_, hi, e, rfl⟩
  have co1 : ∀ (r : E 3 → ℝ) (c : ℕ) (t : Fin 3),
      (∑ p ∈ bk f c, r p • p) t = ∑ p ∈ bk f c, r p * p t := by
    intro r c t
    rw [Finset.sum_apply]
    rfl
  refine ib n 8 (fun i => (if f i = a then u (y i) else 0) - if f i = b then v (y i) else 0)
    ⟨?_, fun t ht => ?_⟩ ?_ ?_ ?_ ?_
  · rw [Finset.sum_sub_distrib, ← sb1 f a u, ← sb1 f b v, u2, v2, sub_self]
  · have k : ∀ i, ((if f i = a then u (y i) else 0) - if f i = b then v (y i) else 0) *
        (q i t : ℝ) = (if f i = a then (fun p : E 3 => u p * p ⟨t, ht⟩) (y i) else 0) -
          if f i = b then (fun p : E 3 => v p * p ⟨t, ht⟩) (y i) else 0 := by
      intro i
      rw [sub_mul, ite_mul, ite_mul, zero_mul]
      rfl
    rw [Finset.sum_congr rfl fun i _ => k i, Finset.sum_sub_distrib,
      ← sb1 f a fun p : E 3 => u p * p ⟨t, ht⟩, ← sb1 f b fun p : E 3 => v p * p ⟨t, ht⟩,
      ← co1, ← co1, u3, v3, sub_self]
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · by_contra z
    have : ∑ p ∈ bk f a, u p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨i, hi, e, rfl⟩ := pa_mem.1 hp
      by_contra o
      apply z
      refine ⟨i, hi, ?_⟩
      show (if f i = a then u (y i) else 0) - (if f i = b then v (y i) else 0) ≠ 0
      rw [ite_eq_left e, ite_eq_right (by omega), sub_zero]
      exact o
    rw [u2] at this
    exact one_ne_zero this
  · intro i hi p
    by_contra o
    have p' : 0 < (if f i = a then u (y i) else 0) - (if f i = b then v (y i) else 0) := p
    rw [ite_eq_right o] at p'
    split at p'
    · rename_i r
      have := v1 _ (m hi r)
      linarith
    · simp at p'
  · intro i hi p
    by_contra o
    have p' : (if f i = a then u (y i) else 0) - (if f i = b then v (y i) else 0) < 0 := p
    rw [ite_eq_right o] at p'
    split at p'
    · rename_i r
      have := u1 _ (m hi r)
      linarith
    · simp at p'

def S : Finset (E 3) := (Finset.range 8).image y

theorem S_m {x : E 3} : x ∈ S ↔ ∃ i, i < 8 ∧ y i = x := by
  unfold S
  rw [Finset.mem_image]
  exact exists_congr fun i => and_congr_left' Finset.mem_range

theorem S_j : Set.InjOn y (Finset.range 8 : Finset ℕ) := fun _ hi _ hj e =>
  yi (Finset.mem_range.1 (Finset.mem_coe.1 hi)) (Finset.mem_range.1 (Finset.mem_coe.1 hj)) e

theorem S_c : S.card = 8 := by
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
  have k : ∀ g : E 3 → ℝ, ∑ i ∈ Finset.range 8, W (y i) * g (y i) = ∑ x ∈ s, w x * g x := by
    intro g
    have a : ∑ i ∈ Finset.range 8, W (y i) * g (y i) = ∑ p ∈ S, W p * g p := by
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

end

end PG.Oct
