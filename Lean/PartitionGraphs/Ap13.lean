import PartitionGraphs.Ap9
import PartitionGraphs.Ap10
import PartitionGraphs.Ap11
import PartitionGraphs.Ap12

namespace PG.Ap

def b0 (l : List (List ℕ)) : Bool := l.all fun u => !Nat.beq (hd u) 0

theorem nb {x : ℕ} (h : (!Nat.beq x 0) = true) : x ≠ 0 := by
  intro n
  rw [n] at h
  exact absurd h (by decide)

theorem b0_s : Go b0 1 := by
  intro l h w L s e z x hx
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 e
  rw [List.mem_singleton.1 hx]
  have m : y.2 ∈ l := s.subset (List.mem_map.2 ⟨y, List.mem_singleton_self y, rfl⟩)
  have a := z 0 (by omega)
  have n := nb (List.all_eq_true.1 h _ m)
  simp only [co, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at a
  rcases p5 a with q | q
  · exact q
  · exfalso
    rw [hd_g] at n
    have q' : (524287 : ℕ) ∣ y.2.getD 0 0 := by exact_mod_cast q
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero n) q') (not_le.2 ((w _ m).2 0))

theorem lt_d : ∀ l : List (List ℕ), (∀ u ∈ l, Wf 2 u) → lt l = true → ds b0 l = true := by
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons v l ih =>
    intro w h
    unfold lt at h
    unfold ds
    rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_, ih (fun u hu => w u (List.mem_cons_of_mem _ hu)) h.2.2⟩
    unfold b0
    rw [List.all_map, List.all_eq_true]
    intro u hu
    have t := List.all_eq_true.1 h.2.1 u hu
    have g := (rr_g (w u (List.mem_cons_of_mem _ hu)) (w v List.mem_cons_self)).2 0
    have e : ∀ w : List ℕ, w.tail.getD 0 0 = w.getD (0 + 1) 0 := by
      intro w
      cases w <;> simp
    show (!Nat.beq (hd (rr v u)) 0) = true
    rw [hd_g, g, ← e, ← e, ← hd_g, ← hd_g, ← hd_g, ← hd_g]
    exact t

theorem lt_s : Go lt 2 := fun l h w => ds_s b0_s l (lt_d l w h) w

theorem dd_s : ∀ r, Go (dd r) (r + 2)
  | 0 => lt_s
  | r + 1 => ds_s (dd_s r)

theorem sj_s (f : List (List ℕ) → Bool) : ∀ l : List (List ℕ),
    (∀ j, j < l.length → sj f l j = true) → ds f l = true := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons v l ih =>
    intro h
    have a := h 0 (by simp)
    unfold sj at a
    rw [Bool.and_eq_true] at a
    unfold ds
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨by simpa using a.1, by simpa using a.2, ih fun j hj => ?_⟩
    have b := h (j + 1) (by simpa using hj)
    unfold sj at b ⊢
    simpa using b

theorem kk : ∀ g ∈ K5, zz g = true := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
  have e : K5[i] = K5.getD i [] := by simp [hi]
  rw [e]
  have hi' : i < 26 := hi
  interval_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7
  · exact k8
  · exact k9
  · exact k10
  · exact k11
  · exact k12
  · exact k13
  · exact k14
  · exact k15
  · exact k16
  · exact k17
  · exact k18
  · exact k19
  · exact k20
  · exact k21
  · exact k22
  · exact k23
  · exact k24
  · exact k25

theorem d5 : dd 4 R5 = true := by
  refine sj_s _ _ fun i hi => ?_
  have hi' : i < 26 := hi
  unfold sj
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.1 r6 i (List.mem_range.2 hi'), ?_⟩
  refine sj_s (dd 2) (li i) fun j hj => ?_
  have hj' : j < 25 - i := by
    unfold li at hj
    rw [List.length_map, List.length_drop] at hj
    have : R5.length = 26 := rfl
    omega
  obtain ⟨g, g1, g2⟩ := List.any_eq_true.1
    (List.all_eq_true.1 (List.all_eq_true.1 r7 i (List.mem_range.2 hi')) j (List.mem_range.2 hj'))
  exact List.all_eq_true.1 (kk g g1) _ (of_decide_eq_true g2)

theorem rg (i j : ℕ) : j < 6 → (rw5 i).getD j 0 = (zf i j % 524287).toNat := by
  intro h
  unfold rw5
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem rw_w (i : ℕ) : Wf 6 (rw5 i) := by
  refine ⟨by simp [rw5], fun j => ?_⟩
  by_cases h : j < 6
  · rw [rg i j h]
    have a := Int.emod_lt_of_pos (zf i j) (show (0 : ℤ) < 524287 by norm_num)
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [rw5]; omega)]
    norm_num

theorem md {J : List ℕ} (s : J.Sublist Ix) (e : J.length = 6) (c : ℕ → ℤ)
    (h : ∀ j, j < 6 → (J.map fun i => c i * zf i j).sum = 0) : ∀ i ∈ J, (524287 : ℤ) ∣ c i := by
  have t := dd_s 4 R5 d5 (fun u hu => by
    rw [← r5] at hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu
    exact rw_w i) (J.map fun i => (c i, rw5 i)) (by
      rw [List.map_map, ← r5]
      exact s.map rw5) (by rw [List.length_map, e]) (fun j hj => by
      have k : ∀ M : List ℕ, (524287 : ℤ) ∣ (M.map fun i => c i * zf i j).sum -
          co (M.map fun i => (c i, rw5 i)) j := by
        intro M
        induction M with
        | nil => simp [co]
        | cons i M ih =>
          have a : co ((i :: M).map fun i => (c i, rw5 i)) j =
              c i * (((rw5 i).getD j 0 : ℕ) : ℤ) + co (M.map fun i => (c i, rw5 i)) j := by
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

end PG.Ap
