import PartitionGraphs.Sv4

namespace PG.Sv

theorem s1 (Y : ℕ) : ∀ w, Y % 2 ^ w = ∑ i ∈ Finset.range w, 2 ^ i * (Y.testBit i).toNat := by
  intro w
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [Finset.sum_range_succ, ← ih, Nat.toNat_testBit, Nat.mod_pow_succ]

theorem s2 {Y : ℕ} (h : ∀ i, Y.testBit i = true → 24 ∣ i) (w : ℕ) :
    Y % 2 ^ w ≡ ∑ i ∈ Finset.range w, (Y.testBit i).toNat [MOD 2 ^ 24 - 1] := by
  rw [s1]
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ih.add ?_
    cases e : Y.testBit w with
    | false => rfl
    | true =>
      obtain ⟨q, k⟩ := h w e
      have : 2 ^ 24 ≡ 1 [MOD 2 ^ 24 - 1] := by decide
      have := this.pow q
      rw [one_pow, ← pow_mul, ← k] at this
      simpa using this

def rp : ℕ → ℕ
  | 0 => 0
  | n + 1 => rp n + 2 ^ (24 * n)

theorem rp_l : ∀ n, rp n < 2 ^ (24 * n) := by
  intro n
  induction n with
  | zero => simp [rp]
  | succ n ih =>
    rw [rp, mul_add, pow_add]
    omega

theorem rp_b (n i : ℕ) : (rp n).testBit i = decide (i < 24 * n ∧ 24 ∣ i) := by
  induction n with
  | zero => simp [rp]
  | succ n ih =>
    have a := Nat.two_pow_add_eq_or_of_lt (rp_l n) 1
    rw [mul_one] at a
    rw [rp, add_comm, a, Nat.testBit_or, ih, Nat.testBit_two_pow, ← Bool.decide_or,
      decide_eq_decide]
    omega

theorem rp_e (n : ℕ) : rp n * (2 ^ 24 - 1) = 2 ^ (24 * n) - 1 := by
  induction n with
  | zero => simp [rp]
  | succ n ih =>
    have : 0 < 2 ^ (24 * n) := by positivity
    rw [rp, add_mul, ih, mul_add, pow_add]
    omega

theorem pm_e : pm = rp 69984 := by
  have k : ∀ m n, 6 ^ m = 24 * n → Nat.div (Nat.sub (Nat.pow 2 (Nat.pow 6 m)) 1)
      (Nat.sub (Nat.pow 2 24) 1) = rp n := by
    intro m n q
    show (2 ^ 6 ^ m - 1) / (2 ^ 24 - 1) = rp n
    rw [q, ← rp_e]
    exact Nat.mul_div_cancel _ (by decide)
  have o : (6 : ℕ) ^ 8 = 24 * 69984 := by norm_num
  delta pm fu
  generalize (69984 : ℕ) = n at o ⊢
  generalize (8 : ℕ) = m at o ⊢
  exact k m n o

theorem s3 (φ : ℕ → ℕ) (n : ℕ) : ∑ j ∈ Finset.range 24, ∑ i ∈ Finset.range (24 * n),
    (if 24 ∣ i then φ (j + i) else 0) = ∑ i ∈ Finset.range (24 * n), φ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ← ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_add]
    rw [add_right_inj]
    rw [Finset.sum_eq_single 0]
    · rw [add_zero, if_pos (Nat.dvd_mul_right 24 n), add_comm]
    · intro i a b
      have := Finset.mem_range.1 a
      rw [if_neg (by omega)]
    · intro a
      simp at a

theorem s4 (X n : ℕ) (e : pm = rp n) : ∀ k, p1 X k ≡ ∑ j ∈ Finset.range k,
    ∑ i ∈ Finset.range (24 * n), (if 24 ∣ i then (X.testBit (j + i)).toNat else 0)
      [MOD 2 ^ 24 - 1] := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine ih.add ?_
    have b : ∀ i, (Nat.land (Nat.shiftRight X k) pm).testBit i =
        (X.testBit (k + i) && decide (i < 24 * n ∧ 24 ∣ i)) := by
      intro i
      rw [bl, br, e, rp_b]
    have l : Nat.land (Nat.shiftRight X k) pm < 2 ^ (24 * n) := by
      rw [e]
      exact Nat.and_lt_two_pow _ (rp_l n)
    have t := s2 (Y := Nat.land (Nat.shiftRight X k) pm) (fun i hi => by
      rw [b, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.2.2) (24 * n)
    rw [Nat.mod_eq_of_lt l] at t
    have r : ∑ i ∈ Finset.range (24 * n), ((Nat.land (Nat.shiftRight X k) pm).testBit i).toNat =
        ∑ i ∈ Finset.range (24 * n), (if 24 ∣ i then (X.testBit (k + i)).toNat else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [b]
      by_cases q : 24 ∣ i
      · simp [q, this]
      · simp [q]
    rw [r] at t
    exact t

theorem pc_c (X : ℕ) :
    pc X = ((Finset.range 1679616).filter fun i => X.testBit i = true).card := by
  have a := s4 X 69984 pm_e 24
  rw [s3 (fun i => (X.testBit i).toNat)] at a
  have b : ∑ i ∈ Finset.range (24 * 69984), (X.testBit i).toNat =
      ((Finset.range 1679616).filter fun i => X.testBit i = true).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases X.testBit i <;> rfl
  rw [b] at a
  have c : ((Finset.range 1679616).filter fun i => X.testBit i = true).card ≤ 1679616 :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have d : pc X = p1 X 24 % (2 ^ 24 - 1) := rfl
  rw [d, a, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt c (by norm_num)

end PG.Sv
