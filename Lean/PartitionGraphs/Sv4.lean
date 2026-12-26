import PartitionGraphs.Com
import PartitionGraphs.Sv1

namespace PG.Sv

def ix (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => ix h m + h m * 6 ^ m

theorem e1 {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact Nat.beq_refl b

theorem e0 {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]
  exact fun t => h (Nat.eq_of_beq_eq_true t)

theorem o1 {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem o0 {a b : ℕ} (h : ¬a ≤ b) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]
  exact fun t => h (Nat.le_of_ble_eq_true t)

theorem ix_l {h : ℕ → ℕ} (a : ∀ i, h i < 6) : ∀ m, ix h m < 6 ^ m := by
  intro m
  induction m with
  | zero => simp [ix]
  | succ m ih =>
    have := a m
    have b : h m * 6 ^ m ≤ 5 * 6 ^ m := Nat.mul_le_mul_right _ (by omega)
    rw [ix, pow_succ]
    omega

theorem bl (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem bo (x y i : ℕ) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem bs (x k i : ℕ) : (Nat.shiftLeft x k).testBit i = (decide (k ≤ i) && x.testBit (i - k)) :=
  Nat.testBit_shiftLeft x

theorem br (x k i : ℕ) : (Nat.shiftRight x k).testBit i = x.testBit (k + i) :=
  Nat.testBit_shiftRight x

theorem sb {X w j a b : ℕ} (h : X < 2 ^ w) (l : j < w) :
    (Nat.shiftLeft X (Nat.mul b w)).testBit (j + a * w) = (decide (a = b) && X.testBit j) := by
  rw [bs]
  show (decide (b * w ≤ j + a * w) && X.testBit (j + a * w - b * w)) = _
  rcases lt_trichotomy a b with g | g | g
  · have : (a + 1) * w ≤ b * w := Nat.mul_le_mul_right _ g
    rw [add_mul, one_mul] at this
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    rfl
  · rw [g]
    simp
  · have : (b + 1) * w ≤ a * w := Nat.mul_le_mul_right _ g
    rw [add_mul, one_mul] at this
    rw [decide_eq_false (show ¬a = b by omega), Bool.false_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right two_pos (by omega))),
      Bool.and_false]

theorem ct_b {X w j a : ℕ} (h : X < 2 ^ w) (l : j < w) (g : a < 6) :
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
  rw [bo, bo, bo, bo, bo, z, o, sb h l, sb h l, sb h l, sb h l]
  interval_cases a <;> simp

theorem ct_l {X w : ℕ} (h : X < 2 ^ w) : ct w X < 2 ^ (6 * w) := by
  have a : ∀ b, b < 6 → X <<< (b * w) < 2 ^ (6 * w) := by
    intro b hb
    rw [Nat.shiftLeft_eq]
    have : (b + 1) * w ≤ 6 * w := Nat.mul_le_mul_right _ hb
    calc X * 2 ^ (b * w) < 2 ^ w * 2 ^ (b * w) := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = 2 ^ ((b + 1) * w) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right two_pos this
  have z := a 0 (by omega)
  have o := a 1 (by omega)
  rw [zero_mul, Nat.shiftLeft_zero] at z
  rw [one_mul] at o
  exact Nat.or_lt_two_pow z (Nat.or_lt_two_pow o (Nat.or_lt_two_pow (a 2 (by omega))
    (Nat.or_lt_two_pow (a 3 (by omega)) (Nat.or_lt_two_pow (a 4 (by omega)) (a 5 (by omega))))))

theorem U_l : ∀ m i a, a < 6 → U m i a < 2 ^ 6 ^ m := by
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
      show (2 ^ 6 ^ m - 1) <<< (a * 6 ^ m) < 2 ^ 6 ^ (m + 1)
      rw [Nat.shiftLeft_eq]
      have : (a + 1) * 6 ^ m ≤ 6 * 6 ^ m := Nat.mul_le_mul_right _ h
      calc (2 ^ 6 ^ m - 1) * 2 ^ (a * 6 ^ m) < 2 ^ 6 ^ m * 2 ^ (a * 6 ^ m) :=
            Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) one_pos) (by positivity)
        _ = 2 ^ ((a + 1) * 6 ^ m) := by rw [← pow_add]; ring_nf
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    · rw [e0 e]
      show ct (6 ^ m) (U m i a) < _
      rw [pow_succ, mul_comm (6 ^ m) 6]
      exact ct_l (ih i a h)

theorem U_b {h : ℕ → ℕ} (p : ∀ i, h i < 6) : ∀ m i a, a < 6 → i < m →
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
      show (Nat.shiftLeft (2 ^ 6 ^ m - 1) (Nat.mul a (6 ^ m))).testBit _ = _
      rw [sb (Nat.sub_lt (by positivity) one_pos) q, Nat.testBit_two_pow_sub_one,
        decide_eq_true q, Bool.and_true]
    · rw [e0 e]
      show (ct (6 ^ m) (U m i a)).testBit _ = _
      rw [ct_b (U_l m i a l) q (p m)]
      exact ih i a l (by omega)

def bt (f : ℕ → ℕ) (N : ℕ) : Prop := N.testBit (ix (fun i => f (5 + i)) 8) = true

structure Hy (l : List ℕ) (f : ℕ → ℕ) : Prop where
  a : ∀ p, f p < 6
  b : ∀ p, p < 5 → f p = g l p

variable {l : List ℕ} {f : ℕ → ℕ}

theorem t_l (x y : ℕ) : bt f (Nat.land x y) ↔ bt f x ∧ bt f y := by
  unfold bt
  rw [bl, Bool.and_eq_true]

theorem t_o (x y : ℕ) : bt f (Nat.lor x y) ↔ bt f x ∨ bt f y := by
  unfold bt
  rw [bo, Bool.or_eq_true]

theorem t_0 : ¬bt f 0 := by simp [bt]

theorem fm (m i : ℕ) : (Nat.sub (Nat.pow 2 (Nat.pow 6 m)) 1).testBit i = decide (i < 6 ^ m) :=
  Nat.testBit_two_pow_sub_one _ _

theorem fb (i : ℕ) : fu.testBit i = decide (i < 6 ^ 8) := by
  have h : ∀ n, n = 8 → (Nat.sub (Nat.pow 2 (Nat.pow 6 n)) 1).testBit i = decide (i < 6 ^ n) :=
    fun n _ => fm n i
  delta fu
  generalize e : 8 = n
  exact h n e.symm

theorem t_f (h : Hy l f) : bt f fu := by
  unfold bt
  rw [fb]
  exact decide_eq_true (ix_l (h := fun i => f (5 + i)) (fun i => h.a _) 8)

theorem t_n (h : Hy l f) (x : ℕ) : bt f (nt x) ↔ ¬bt f x := by
  have a := t_f h
  unfold bt at a ⊢
  unfold nt
  rw [show ∀ i, (Nat.xor fu x).testBit i = _ from Nat.testBit_xor fu x, a]
  simp

theorem t_a (h : Hy l f) {p a : ℕ} (hp : p < 13) (ha : a < 6) : bt f (at' l p a) ↔ f p = a := by
  unfold at'
  by_cases e : 5 ≤ p
  · rw [o1 e]
    show (U 8 (p - 5) a).testBit (ix _ 8) = true ↔ _
    rw [U_b (fun i => h.a _) 8 _ a ha (by omega), show 5 + (p - 5) = p by omega]
    simp
  · rw [o0 e]
    show bt f (bif Nat.beq (g l p) a then fu else 0) ↔ _
    rw [h.b p (by omega)]
    by_cases k : g l p = a
    · rw [e1 k]
      simp [t_f h, k]
    · rw [e0 k]
      simp [t_0, k]

theorem t_e (h : Hy l f) {x y : ℕ} (hx : x < 13) (hy : y < 13) :
    bt f (eq l x y) ↔ f x = f y := by
  unfold eq eb
  simp only [t_o, t_l]
  rw [t_a h hx (by omega), t_a h hy (by omega), t_a h hx (by omega), t_a h hy (by omega),
    t_a h hx (by omega), t_a h hy (by omega), t_a h hx (by omega), t_a h hy (by omega),
    t_a h hx (by omega), t_a h hy (by omega), t_a h hx (by omega), t_a h hy (by omega)]
  have := h.a x
  have := h.a y
  omega

theorem t_d (h : Hy l f) {x y : ℕ} (hx : x < 13) (hy : y < 13) :
    bt f (ne l x y) ↔ f x ≠ f y := by
  unfold ne
  rw [t_n h]
  cases Nat.ble x y
  · show ¬bt f (eq l y x) ↔ _
    rw [t_e h hy hx]
    exact not_congr eq_comm
  · show ¬bt f (eq l x y) ↔ _
    rw [t_e h hx hy]

theorem t_v (h : Hy l f) {a : ℕ} (ha : a < 6) : ∀ p, p ≤ 13 →
    (bt f (ev l p a) ↔ ∃ q, q < p ∧ f q = a) := by
  intro p
  induction p with
  | zero =>
    intro _
    simp [ev, t_0]
  | succ p ih =>
    intro k
    rw [ev, t_o, ih (by omega), t_a h (by omega) ha]
    constructor
    · rintro (⟨q, u, v⟩ | u)
      · exact ⟨q, by omega, v⟩
      · exact ⟨p, by omega, u⟩
    · rintro ⟨q, u, v⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 u with w | w
      · exact Or.inl ⟨q, w, v⟩
      · exact Or.inr (by rw [← w]; exact v)

theorem t_w (h : Hy l f) {a : ℕ} (ha : a < 6) : ∀ p, p ≤ 13 →
    (∃ q r, q < r ∧ r < p ∧ f q = a ∧ f r = a) → bt f (tw l p a) := by
  intro p
  induction p with
  | zero =>
    rintro _ ⟨q, r, _, u, _⟩
    omega
  | succ p ih =>
    rintro k ⟨q, r, u, v, w, z⟩
    rw [tw, t_o, t_l, t_v h ha p (by omega), t_a h (by omega) ha]
    rcases Nat.lt_succ_iff_lt_or_eq.1 v with e | e
    · exact Or.inl (ih (by omega) ⟨q, r, u, e, w, z⟩)
    · exact Or.inr ⟨⟨q, by omega, w⟩, by rw [← e]; exact z⟩

theorem t_s (h : Hy l f) : ∀ a, a ≤ 6 → (bt f (su l a) ↔ ∀ b, b < a → ∃ q, q < 13 ∧ f q = b) := by
  intro a
  induction a with
  | zero =>
    intro _
    simp [su, t_f h]
  | succ a ih =>
    intro k
    rw [su, t_l, ih (by omega), t_v h (by omega) 13 (by omega)]
    constructor
    · rintro ⟨u, v⟩ b hb
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with e | e
      · exact u b e
      · rw [e]
        exact v
    · intro u
      exact ⟨fun b hb => u b (by omega), u a (by omega)⟩

theorem t_1 (h : Hy l f) {p : ℕ} (hp : p < 13) : ∀ a, a ≤ 5 →
    (bt f (n1 l p a) ↔ ∃ b, b < a ∧ f p = b + 1 ∧ ¬∃ q, q < p ∧ f q = b) := by
  intro a
  induction a with
  | zero =>
    intro _
    simp [n1, t_0]
  | succ a ih =>
    intro k
    rw [n1, t_o, t_l, ih (by omega), t_a h hp (by omega), t_n h, t_v h (by omega) p (by omega)]
    constructor
    · rintro (⟨b, u, v⟩ | u)
      · exact ⟨b, by omega, v⟩
      · exact ⟨a, by omega, u⟩
    · rintro ⟨b, u, v⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 u with e | e
      · exact Or.inl ⟨b, e, v⟩
      · exact Or.inr (by rw [← e]; exact v)

def Cn (f : ℕ → ℕ) (n : ℕ) : Prop := ∀ p, p < n → ∀ a, f p = a + 1 → ∃ q, q < p ∧ f q = a

theorem t_2 (h : Hy l f) : ∀ n, n ≤ 13 → (bt f (n2 l n) ↔ ¬Cn f n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [n2, t_0, Cn]
  | succ n ih =>
    intro k
    rw [n2, t_o, ih (by omega), t_1 h (by omega) 5 le_rfl]
    constructor
    · rintro (u | ⟨b, _, u, v⟩) c
      · exact u fun p hp => c p (by omega)
      · exact v (c n (by omega) b u)
    · intro u
      by_contra v
      rw [not_or, not_not] at v
      apply u
      intro p hp a e
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with w | w
      · exact v.1 p w a e
      · by_contra z
        rw [w] at e z
        have := h.a n
        exact v.2 ⟨a, by omega, e, z⟩

end PG.Sv
