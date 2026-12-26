import PartitionGraphs.SevenProof
namespace PG.Sv.Seven
noncomputable section
variable (f : ℕ → ℕ)
def bit (x : ℕ) : ℕ := (x.testBit (ix (fun j => f (6+j)) 7)).toNat
def decode : List ℕ → ℕ
  | [] => 0
  | x :: xs => bit f x + 2 * decode xs
theorem plus (x : ℕ) (xs : List ℕ) :
    decode f (plusBit x xs) = bit f x + decode f xs := by
  induction xs generalizing x with
  | nil => simp [plusBit,decode]
  | cons y ys ih =>
    rw [plusBit]
    split
    · subst x; simp [bit]
    rw [decode,ih,decode]
    have e : bit f (Nat.xor x y) + 2 * bit f (Nat.land x y) = bit f x + bit f y := by
      simp only [bit,bl,show Nat.xor x y = x ^^^ y from rfl,Nat.testBit_xor]
      generalize x.testBit _ = a
      generalize y.testBit _ = b
      cases a <;> cases b <;> rfl
    omega

theorem dec (xs : List ℕ) :
    decode f (countBit xs) = (xs.map (bit f)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [countBit,plus,ih,List.map_cons,List.sum_cons]

theorem one (x : ℕ) : bt f x ↔ bit f x = 1 := by simp [bt,bit]
theorem smallBit (x : ℕ) : bit f x ≤ 1 := by unfold bit; cases Nat.testBit _ _ <;> decide
theorem uni (xs : List ℕ) : bt f (unionBits xs) ↔ 0 < decode f xs := by
  induction xs with
  | nil => simp [decode,unionBits,t_0]
  | cons a l ih =>
    rw [unionBits,t_o,ih,decode,one]
    have := smallBit f a
    omega
theorem step (xs : List ℕ) : decode f xs = bit f (clip xs 0) + 2 * decode f (xs.drop 1) := by
  cases xs <;> simp [clip,decode,bit]
theorem chop (xs : List ℕ) (n : ℕ) :
    decode f xs = decode f (xs.take n) + 2^n * decode f (xs.drop n) := by
  induction n generalizing xs with
  | zero => simp [decode]
  | succ n ih =>
    cases xs with
    | nil => simp [decode]
    | cons a l => simp only [List.take_succ_cons,List.drop_succ_cons,decode,pow_succ];rw [ih l];ring
theorem digit (xs : List ℕ) (n : ℕ) :
    decode f (xs.drop n) = bit f (clip xs n) + 2 * decode f (xs.drop (n+1)) := by
  have z : clip (xs.drop n) 0 = clip xs n := by
    induction n generalizing xs with
    | zero => rfl
    | succ n ih => cases xs <;> simp [clip,ih]
  rw [step f (xs.drop n),z,List.drop_drop]
theorem thresholds (v : List ℕ) :
    (bt f (Nat.lor (Nat.land (clip v 0) (Nat.land (clip v 1) (clip v 2))) (unionBits (v.drop 3)))
      ↔ 7 ≤ decode f v) ∧
    (bt f (Nat.lor (Nat.land (clip v 6) (unionBits (v.take 6))) (unionBits (v.drop 7)))
      ↔ 64 < decode f v) := by
  rw [t_o,t_l,t_l,uni,t_o,t_l,uni,uni]
  simp only [one]
  have b := smallBit f
  have e := digit f v 0
  rw [List.drop_zero] at e
  constructor
  · have := digit f v 1
    have := digit f v 2
    have := b (clip v 0)
    have := b (clip v 1)
    have := b (clip v 2)
    norm_num at *
    omega
  · have x := chop f v 6
    have y := digit f v 6
    have z := b (clip v 6)
    have k : ∀ n (xs : List ℕ), decode f (xs.take n) < 2^n := by
      intro n
      induction n with
      | zero => simp [decode]
      | succ n ih =>
        intro xs
        cases xs with
        | nil => simp [decode]
        | cons a l => rw [List.take_succ_cons,decode,pow_succ]; have := ih l;have := b a;omega
    have := k 6 v
    norm_num at *
    omega
end
end PG.Sv.Seven
