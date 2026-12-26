import PartitionGraphs.Sv0
import PartitionGraphs.Sv4

namespace PG.Sv

def vi (f : ℕ → ℕ) (e : It) : Prop :=
  f e.a = f e.b ∧ f e.a = f e.c ∧ f e.x = f e.y ∧ f e.z ≠ f e.a

def Bd (f : ℕ → ℕ) : Prop := ∃ e ∈ F, vi f e

theorem bn_s {e : It} (h : bn e = true) :
    e.a < 13 ∧ e.b < 13 ∧ e.c < 13 ∧ e.x < 13 ∧ e.y < 13 ∧ e.z < 13 := by
  simp only [bn, Bool.and_eq_true, Nat.blt_eq] at h
  exact h

theorem fq_a {a b c : ℕ} : ∀ {q : Q} {e : It}, e ∈ fq a b c q → e.a = a ∧ e.b = b ∧ e.c = c := by
  intro q
  induction q with
  | n =>
    intro e h
    simp [fq] at h
  | c x y z t ih =>
    intro e h
    rcases List.mem_cons.1 h with h | h
    · rw [h]
      exact ⟨rfl, rfl, rfl⟩
    · exact ih h

variable {l : List ℕ} {f : ℕ → ℕ}

theorem t_q (h : Hy l f) {a b c : ℕ} (ha : a < 13) : ∀ q : Q, (∀ e ∈ fq a b c q, bn e = true) →
    (bt f (qe l a q) ↔ ∃ e ∈ fq a b c q, f e.x = f e.y ∧ f e.z ≠ f a) := by
  intro q
  induction q with
  | n =>
    intro _
    simp [qe, fq, t_0]
  | c x y z t ih =>
    intro k
    obtain ⟨_, _, _, u, v, w⟩ := bn_s (k ⟨a, b, c, x, y, z⟩ (by simp [fq]))
    rw [qe, t_o, t_l, t_e h u v, t_d h w ha, ih fun e he => k e (List.mem_cons_of_mem _ he)]
    constructor
    · rintro (r | ⟨e, r, s⟩)
      · exact ⟨⟨a, b, c, x, y, z⟩, by simp [fq], r⟩
      · exact ⟨e, List.mem_cons_of_mem _ r, s⟩
    · rintro ⟨e, r, s⟩
      rcases List.mem_cons.1 r with g | g
      · rw [g] at s
        exact Or.inl s
      · exact Or.inr ⟨e, g, s⟩

theorem t_t (c t : ℕ) (q : Q) : bt f (qt l c q t) ↔ bt f t ∧ bt f (qe l c q) := by
  unfold qt
  by_cases e : t = 0
  · rw [e1 e, e]
    simp [t_0]
  · rw [e0 e]
    exact t_l _ _

theorem t_r (h : Hy l f) : ∀ r : R, (∀ e ∈ fr r, bn e = true) →
    (bt f (re l r) ↔ ∃ e ∈ fr r, vi f e) := by
  intro r
  induction r with
  | n =>
    intro _
    simp [re, fr, t_0]
  | c a b c q t ih =>
    intro k
    rw [re, t_o, t_t, t_l, ih fun e he => k e (List.mem_append_right _ he)]
    have k' : ∀ e ∈ fq a b c q, bn e = true := fun e he => k e (List.mem_append_left _ he)
    constructor
    · rintro (⟨⟨r, s⟩, u⟩ | ⟨e, r, s⟩)
      · cases q with
        | n => exact absurd u t_0
        | c x y z q =>
          obtain ⟨a1, b1, c1, _⟩ := bn_s (k' ⟨a, b, c, x, y, z⟩ (by simp [fq]))
          obtain ⟨e, he, v⟩ := (t_q h a1 _ k').1 u
          obtain ⟨o1, o2, o3⟩ := fq_a he
          refine ⟨e, List.mem_append_left _ he, ?_⟩
          unfold vi
          rw [o1, o2, o3]
          exact ⟨(t_e h a1 b1).1 r, (t_e h a1 c1).1 s, v⟩
      · exact ⟨e, List.mem_append_right _ r, s⟩
    · rintro ⟨e, he, v⟩
      rcases List.mem_append.1 he with g | g
      · obtain ⟨o1, o2, o3⟩ := fq_a g
        obtain ⟨a1, b1, c1, _⟩ := bn_s (k' e g)
        unfold vi at v
        rw [o1] at a1
        rw [o2] at b1
        rw [o3] at c1
        rw [o1, o2, o3] at v
        exact Or.inl ⟨⟨(t_e h a1 b1).2 v.1, (t_e h a1 c1).2 v.2.1⟩,
          (t_q h a1 _ k').2 ⟨e, g, v.2.2⟩⟩
      · exact Or.inr ⟨e, g, v⟩

theorem t_c (h : Hy l f) : ∀ L : List R, (∀ e ∈ L.flatMap fr, bn e = true) →
    (bt f (rs' l L) ↔ ∃ e ∈ L.flatMap fr, vi f e) := by
  intro L
  induction L with
  | nil =>
    intro _
    simp [rs', t_0]
  | cons r L ih =>
    intro k
    rw [List.flatMap_cons] at k ⊢
    rw [rs', t_o, t_r h r fun e he => k e (List.mem_append_left _ he),
      ih fun e he => k e (List.mem_append_right _ he)]
    constructor
    · rintro (⟨e, a, b⟩ | ⟨e, a, b⟩)
      · exact ⟨e, List.mem_append_left _ a, b⟩
      · exact ⟨e, List.mem_append_right _ a, b⟩
    · rintro ⟨e, a, b⟩
      rcases List.mem_append.1 a with a | a
      · exact Or.inl ⟨e, a, b⟩
      · exact Or.inr ⟨e, a, b⟩

theorem t_b (h : Hy l f) : bt f (bd l) ↔ Bd f :=
  t_c h D (List.all_eq_true.1 F_b)

def Su (f : ℕ → ℕ) : Prop := ∀ b, b < 6 → ∃ q, q < 13 ∧ f q = b

theorem v_b (h : Hy l f) : bt f (va l) ↔ Su f ∧ ¬Bd f := by
  rw [va, t_l, t_s h 6 le_rfl, t_n h, t_b h]
  rfl

theorem c_b (h : Hy l f) : bt f (vc l) ↔ (Su f ∧ ¬Bd f) ∧ Cn f 13 := by
  rw [vc, t_l, v_b h, t_n h, t_2 h 13 le_rfl, not_not]

def Pe (f : ℕ → ℕ) : Prop :=
  f 0 = f 5 ∧ f 1 = f 6 ∧ f 7 = f 8 ∧ f 9 = f 10 ∧ f 2 = f 11 ∧ f 3 = f 12 ∧
    (f 0 = f 4 ∨ f 1 = f 4 ∨ f 2 = f 4 ∨ f 3 = f 4 ∨ f 4 = f 7 ∨ f 4 = f 9)

theorem p_b (h : Hy l f) : bt f (pe l) ↔ Pe f := by
  unfold pe Pe
  simp only [t_l, t_o]
  rw [t_e h (by omega) (by omega), t_e h (by omega) (by omega), t_e h (by omega) (by omega),
    t_e h (by omega) (by omega), t_e h (by omega) (by omega), t_e h (by omega) (by omega),
    t_e h (by omega) (by omega), t_e h (by omega) (by omega), t_e h (by omega) (by omega),
    t_e h (by omega) (by omega), t_e h (by omega) (by omega), t_e h (by omega) (by omega)]

def On (f : ℕ → ℕ) (a : ℕ) : Prop := ∀ q r, q < r → r < 13 → f q = a → f r = a → False

def Tr (f : ℕ → ℕ) : Prop := ∃ x y z, x < y ∧ y < z ∧ z < 6 ∧ On f x ∧ On f y ∧ On f z

def tk (e : It) : Bool := Nat.blt e.x e.y && (Nat.blt e.y e.z && Nat.blt e.z 6)

theorem L3b : (fq 0 0 0 L3).all tk = true := by decide +kernel

theorem t_3 (h : Hy l f) : ∀ q : Q, (∀ e ∈ fq 0 0 0 q, tk e = true) → bt f (t3 l q) → Tr f := by
  have o : ∀ a, a < 6 → bt f (nt (tw l 13 a)) → On f a := by
    intro a ha u q r u1 u2 u3 u4
    exact (t_n h _).1 u (t_w h ha 13 le_rfl ⟨q, r, u1, u2, u3, u4⟩)
  intro q
  induction q with
  | n =>
    intro _ u
    exact absurd u t_0
  | c x y z t ih =>
    intro k u
    have k1 := k ⟨0, 0, 0, x, y, z⟩ (by simp [fq])
    simp only [tk, Bool.and_eq_true, Nat.blt_eq] at k1
    rw [t3, t_o, t_l, t_l] at u
    rcases u with u | u
    · exact ⟨x, y, z, k1.1, k1.2.1, k1.2.2, o x (by omega) u.1, o y (by omega) u.2.1,
        o z (by omega) u.2.2⟩
    · exact ih (fun e he => k e (List.mem_cons_of_mem _ he)) u

theorem t_L (h : Hy l f) (u : bt f (t3 l L3)) : Tr f := t_3 h L3 (List.all_eq_true.1 L3b) u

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
    ix (Function.update h i b) m + h i * 6 ^ i = ix h m + b * 6 ^ i := by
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

theorem Hy.u (h : Hy l f) {p b : ℕ} (hp : 5 ≤ p) (hb : b < 6) : Hy l (Function.update f p b) := by
  refine ⟨fun q => ?_, fun q hq => ?_⟩
  · by_cases e : q = p
    · rw [e, Function.update_self]
      exact hb
    · rw [Function.update_of_ne e]
      exact h.a q
  · rw [Function.update_of_ne (by omega)]
    exact h.b q hq

theorem h1_b {w X j : ℕ} (u : (h1 w X).testBit j = true) :
    ∃ b, b < 6 ∧ X.testBit (b * w + j) = true := by
  unfold h1 at u
  rw [bo, bo, bo, bo, bo, br, br, br, br, br] at u
  simp only [Bool.or_eq_true] at u
  rcases u with u | u | u | u | u | u
  · exact ⟨0, by omega, by rw [zero_mul, zero_add]; exact u⟩
  · exact ⟨1, by omega, by rw [one_mul]; exact u⟩
  · exact ⟨2, by omega, u⟩
  · exact ⟨3, by omega, u⟩
  · exact ⟨4, by omega, u⟩
  · exact ⟨5, by omega, u⟩

theorem h2_b {i X k : ℕ} : ∀ n, (h2 i X n).testBit k = true → ∃ a, a < n ∧ a * 6 ^ i ≤ k ∧
    X.testBit (k - a * 6 ^ i) = true ∧ (U 8 i a).testBit k = true := by
  intro n
  induction n with
  | zero =>
    intro u
    simp [h2] at u
  | succ n ih =>
    intro u
    rw [h2, bo, bl, bs, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at u
    rcases u with u | u
    · obtain ⟨a, u1, u2⟩ := ih u
      exact ⟨a, by omega, u2⟩
    · exact ⟨n, by omega, u.1.1, u.1.2, u.2⟩

theorem t_m (h : Hy l f) {V X i : ℕ} (hi : i < 8) (u : bt f (sm V i X)) :
    bt f X ∨ bt f V ∧ ∃ b, b < 6 ∧ bt (Function.update f (5 + i) b) X := by
  rw [sm, t_o, t_l] at u
  refine u.imp_right fun u => ⟨u.1, ?_⟩
  obtain ⟨a, a1, a2, a3, a4⟩ := h2_b 6 u.2
  rw [U_b (fun i => h.a _) 8 i a a1 hi, decide_eq_true_eq] at a4
  obtain ⟨b, b1, b2⟩ := h1_b a3
  refine ⟨b, b1, ?_⟩
  unfold bt
  have e : (fun j => Function.update f (5 + i) b (5 + j)) =
      Function.update (fun j => f (5 + j)) i b := by
    funext j
    by_cases r : j = i
    · rw [r, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne r, Function.update_of_ne (by omega)]
  have k := ix_u (fun j => f (5 + j)) i b 8 hi
  rw [← e, a4] at k
  have k' : Nat.mul b (Nat.pow 6 i) + (ix (fun j => f (5 + j)) 8 - a * 6 ^ i) =
      ix (fun j => Function.update f (5 + i) b (5 + j)) 8 := by
    show b * 6 ^ i + _ = _
    omega
  rw [← k']
  exact b2

theorem t_g {V X : ℕ} (K : (ℕ → ℕ) → Prop) (a : ∀ f, Hy l f → bt f V → bt f X → K f)
    (b : ∀ f p b, Hy l f → p < 13 → b < 6 → bt f V → bt (Function.update f p b) V →
      Hy l (Function.update f p b) → K (Function.update f p b) → K f) :
    ∀ i, i ≤ 8 → ∀ f, Hy l f → bt f (gd V X i) → bt f V ∧ K f := by
  intro i
  induction i with
  | zero =>
    intro _ f h u
    rw [gd, t_l] at u
    exact ⟨u.1, a f h u.1 u.2⟩
  | succ i ih =>
    intro hi f h u
    rcases t_m h (by omega) u with v | ⟨v, c, c1, c2⟩
    · exact ih (by omega) f h v
    · have h' := h.u (p := 5 + i) (by omega) c1
      obtain ⟨r, s⟩ := ih (by omega) _ h' c2
      exact ⟨v, b f (5 + i) c h (by omega) c1 v r h' s⟩

end PG.Sv
