import PartitionGraphs.Sv4
import PartitionGraphs.EightDegree
namespace PG.Oct
open Sv (bo bl bs br sb e1 e0)
open Eight
def ct (w X : Nat) := Nat.lor X (Nat.lor (Nat.shiftLeft X w)
  (Nat.lor (Nat.shiftLeft X (Nat.mul 2 w)) (Nat.shiftLeft X (Nat.mul 3 w))))
def U : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, i, a =>
    bif Nat.beq i m then
      Nat.shiftLeft (Nat.sub (Nat.pow 2 (Nat.pow 4 m)) 1) (Nat.mul a (Nat.pow 4 m))
    else ct (Nat.pow 4 m) (U m i a)
def ix (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => ix h m + h m * 4 ^ m

theorem ix_l {h : ℕ → ℕ} (a : ∀ i, h i < 4) : ∀ m, ix h m < 4 ^ m := by
  intro m
  induction m with
  | zero => simp [ix]
  | succ m ih =>
    have := a m
    have b : h m * 4 ^ m ≤ 3 * 4 ^ m := Nat.mul_le_mul_right _ (by omega)
    rw [ix, pow_succ]
    omega

theorem ct_b {X w j a : ℕ} (h : X < 2 ^ w) (l : j < w) (g : a < 4) :
    (ct w X).testBit (j + a * w) = X.testBit j := by
  have z : X.testBit (j + a * w) = (decide (a = 0) && X.testBit j) := by
    have := sb (a := a) (b := 0) h l
    rw [← this]
    show _ = (X <<< (0 * w)).testBit _
    rw [zero_mul, Nat.shiftLeft_zero]
  have o : (Nat.shiftLeft X w).testBit (j + a * w) = (decide (a = 1) && X.testBit j) := by
    rw [← sb (a := a) (b := 1) h l]
    show _ = (X <<< (1 * w)).testBit _
    rw [one_mul]
    rfl
  unfold ct
  rw [bo, bo, bo, z, o, sb h l, sb h l]
  interval_cases a <;> simp

theorem ct_l {X w : ℕ} (h : X < 2 ^ w) : ct w X < 2 ^ (4 * w) := by
  have a : ∀ b, b < 4 → X <<< (b * w) < 2 ^ (4 * w) := by
    intro b hb
    rw [Nat.shiftLeft_eq]
    have : (b + 1) * w ≤ 4 * w := Nat.mul_le_mul_right _ hb
    calc X * 2 ^ (b * w) < 2 ^ w * 2 ^ (b * w) := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = 2 ^ ((b + 1) * w) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right two_pos this
  have z := a 0 (by omega)
  have o := a 1 (by omega)
  rw [zero_mul, Nat.shiftLeft_zero] at z
  rw [one_mul] at o
  exact Nat.or_lt_two_pow z (Nat.or_lt_two_pow o (Nat.or_lt_two_pow (a 2 (by omega))
    (a 3 (by omega))))

theorem U_l : ∀ m i a, a < 4 → U m i a < 2 ^ 4 ^ m := by
  intro m
  induction m with
  | zero =>
    intro i a _
    simp [U]
  | succ m ih =>
    intro i a h
    unfold U
    by_cases e : i = m
    · rw [e1 e]
      show (2 ^ 4 ^ m - 1) <<< (a * 4 ^ m) < 2 ^ 4 ^ (m + 1)
      rw [Nat.shiftLeft_eq]
      have : (a + 1) * 4 ^ m ≤ 4 * 4 ^ m := Nat.mul_le_mul_right _ h
      calc (2 ^ 4 ^ m - 1) * 2 ^ (a * 4 ^ m) < 2 ^ 4 ^ m * 2 ^ (a * 4 ^ m) :=
            Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) one_pos) (by positivity)
        _ = 2 ^ ((a + 1) * 4 ^ m) := by rw [← pow_add]; ring_nf
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    · rw [e0 e]
      show ct (4 ^ m) (U m i a) < _
      rw [pow_succ, mul_comm (4 ^ m) 4]
      exact ct_l (ih i a h)

theorem U_b {h : ℕ → ℕ} (p : ∀ i, h i < 4) : ∀ m i a, a < 4 → i < m →
    (U m i a).testBit (ix h m) = decide (h i = a) := by
  intro m
  induction m with
  | zero =>
    intro i a _ g
    omega
  | succ m ih =>
    intro i a l g
    have q := ix_l p m
    unfold U
    rw [ix]
    by_cases e : i = m
    · rw [e1 e, e]
      show (Nat.shiftLeft (2 ^ 4 ^ m - 1) (Nat.mul a (4 ^ m))).testBit _ = _
      rw [sb (Nat.sub_lt (by positivity) one_pos) q, Nat.testBit_two_pow_sub_one,
        decide_eq_true q, Bool.and_true]
    · rw [e0 e]
      show (ct (4 ^ m) (U m i a)).testBit _ = _
      rw [ct_b (U_l m i a l) q (p m)]
      exact ih i a l (by omega)

theorem ix_e {h h' : ℕ → ℕ} : ∀ m, (∀ i, i < m → h i = h' i) → ix h m = ix h' m := by
  intro m
  induction m with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro a
    rw [ix, ix, a m (by omega), ih fun i hi => a i (by omega)]

theorem ix_u (h : ℕ → ℕ) (i b : ℕ) : ∀ m, i < m →
    ix (Function.update h i b) m + h i * 4 ^ i = ix h m + b * 4 ^ i := by
  intro m
  induction m with
  | zero =>
    intro a
    omega
  | succ m ih =>
    intro a
    rw [ix, ix]
    rcases Nat.lt_succ_iff_lt_or_eq.1 a with e | e
    · have := ih e
      rw [Function.update_of_ne (by omega)]
      omega
    · rw [← e, Function.update_self,
        ix_e i fun j hj => Function.update_of_ne (show j ≠ i by omega) b h]
      omega

theorem ix_d (i : ℕ) : ∀ m, ix (fun j => i / 4 ^ j % 4) m = i % 4 ^ m := by
  intro m
  induction m with
  | zero => simp [ix, Nat.mod_one]
  | succ m ih => rw [ix, ih, Nat.mod_pow_succ, mul_comm]

theorem ix_b (f : ℕ → ℕ) (l : ∀ p, f p < 4) : ∀ m j, j < m →
    ix (fun i => f (i)) m / 4 ^ j % 4 = f (j) := by
  intro m
  induction m with
  | zero =>
    intro j h
    omega
  | succ m ih =>
    intro j h
    have a := ix_l (h := fun i => f (i)) (fun i => l _) m
    rw [ix]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with e | e
    · obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - j - 1, by omega⟩
      rw [show f ((j + 1 + d)) * 4 ^ (j + 1 + d) =
        4 ^ j * (4 * (f ((j + 1 + d)) * 4 ^ d)) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih j e
    · rw [e, mul_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a, zero_add,
        Nat.mod_eq_of_lt (l _)]


end PG.Oct
