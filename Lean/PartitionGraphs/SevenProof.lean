import PartitionGraphs.Seven
import PartitionGraphs.EdgeSound
namespace PG.Sv.Seven
def bt (f : ℕ → ℕ) (N : ℕ) : Prop := N.testBit (ix (fun i => f (6 + i)) 7) = true

structure Hy (l : List ℕ) (f : ℕ → ℕ) : Prop where
  a : ∀ p, f p < 6
  b : ∀ p, p < 6 → f p = g l p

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

theorem fb (i : ℕ) : fu.testBit i = decide (i < 6 ^ 7) := by
  have h : ∀ n, n = 7 → (Nat.sub (Nat.pow 2 (Nat.pow 6 n)) 1).testBit i = decide (i < 6 ^ n) :=
    fun n _ => fm n i
  delta fu
  generalize e : 7 = n
  exact h n e.symm

theorem t_f (h : Hy l f) : bt f fu := by
  unfold bt
  rw [fb]
  exact decide_eq_true (ix_l (h := fun i => f (6 + i)) (fun i => h.a _) 7)

theorem t_n (h : Hy l f) (x : ℕ) : bt f (nt x) ↔ ¬bt f x := by
  have a := t_f h
  unfold bt at a ⊢
  unfold nt
  rw [show ∀ i, (Nat.xor fu x).testBit i = _ from Nat.testBit_xor fu x, a]
  simp

theorem t_a (h : Hy l f) {p a : ℕ} (hp : p < 13) (ha : a < 6) : bt f (at' l p a) ↔ f p = a := by
  unfold at'
  by_cases e : 6 ≤ p
  · rw [o1 e]
    show (U 7 (p - 6) a).testBit (ix _ 7) = true ↔ _
    rw [U_b (fun i => h.a _) 7 _ a ha (by omega), show 6 + (p - 6) = p by omega]
    simp
  · rw [o0 e]
    show bt f (bif Nat.beq (g l p) a then fu else 0) ↔ _
    rw [h.b p (by omega)]
    by_cases k : g l p = a
    · rw [e1 k]
      simp [t_f h, k]
    · rw [e0 k]
      simp [t_0, k]

theorem t_raw (h : Hy l f) {x y : ℕ} (hx : x < 13) (hy : y < 13) :
    bt f (rawEq l x y) ↔ f x = f y := by
  unfold rawEq eb
  simp only [t_o, t_l]
  rw [t_a h hx (by omega), t_a h hy (by omega), t_a h hx (by omega), t_a h hy (by omega),
    t_a h hx (by omega), t_a h hy (by omega), t_a h hx (by omega), t_a h hy (by omega),
    t_a h hx (by omega), t_a h hy (by omega), t_a h hx (by omega), t_a h hy (by omega)]
  have := h.a x
  have := h.a y
  omega

theorem t_e (h : Hy l f) {x y : ℕ} (hx : x < 13) (hy : y < 13) :
    bt f (eq l x y) ↔ f x = f y := by
  unfold eq
  split
  · rename_i u
    rw [← h.b _ u,t_a h hy (h.a _),eq_comm]
  split
  · rename_i u
    rw [← h.b _ u,t_a h hx (h.a _)]
  rename_i u v
  have r (p : ℕ) (w : ¬p < 6) (b : ℕ) : at' [] p b = at' l p b := by
    simp [at',show Nat.ble 6 p = true from decide_eq_true (show 6 ≤ p by omega)]
  rw [← t_raw h hx hy]
  simp only [rawEq,eb,r x u,r y v]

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
    have ee : re l (.c a b c q t) = Nat.lor (qt l a q (Nat.land (eq l a b) (eq l a c))) (re l t) := by
      rw [re]
      split
      · rename_i e
        simp [e,qt]
      · rfl
    rw [ee, t_o, t_t, t_l, ih fun e he => k e (List.mem_append_right _ he)]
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

theorem v_b (h : Hy l f) : bt f (va l) ↔ Su f ∧ ¬Bd f := by
  rw [va, t_l, t_s h 6 le_rfl, t_n h, t_b h]
  rfl

theorem c_b (h : Hy l f) : bt f (vc l) ↔ (Su f ∧ ¬Bd f) ∧ Cn f 13 := by
  rw [vc, t_l, v_b h, t_n h, t_2 h 13 le_rfl, not_not]

theorem p_b (h : Hy l f) : bt f (pe l) ↔ Pe f := by
  unfold pe Pe
  simp only [t_l, t_o]
  rw [t_e h (by omega) (by omega), t_e h (by omega) (by omega), t_e h (by omega) (by omega),
    t_e h (by omega) (by omega), t_e h (by omega) (by omega), t_e h (by omega) (by omega),
    t_e h (by omega) (by omega), t_e h (by omega) (by omega), t_e h (by omega) (by omega),
    t_e h (by omega) (by omega), t_e h (by omega) (by omega), t_e h (by omega) (by omega)]

theorem Hy.u (h : Hy l f) {p b : ℕ} (hp : 6 ≤ p) (hb : b < 6) : Hy l (Function.update f p b) := by
  refine ⟨fun q => ?_, fun q hq => ?_⟩
  · by_cases e : q = p
    · rw [e, Function.update_self]
      exact hb
    · rw [Function.update_of_ne e]
      exact h.a q
  · rw [Function.update_of_ne (by omega)]
    exact h.b q hq

theorem h2_b {i X k : ℕ} : ∀ n, (h2 i X n).testBit k = true → ∃ a, a < n ∧ a * 6 ^ i ≤ k ∧
    X.testBit (k - a * 6 ^ i) = true ∧ (U 7 i a).testBit k = true := by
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

theorem h2_in {i X k a : ℕ} (v : a*6^i ≤ k)
    (w : X.testBit (k-a*6^i) = true) (z : (U 7 i a).testBit k = true) :
    ∀ n, a < n → (h2 i X n).testBit k = true := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro r
    rw [h2,bo,Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.1 r with e|e
    · exact Or.inl (ih e)
    subst n
    right
    rw [bl,bs,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨v,w⟩,z⟩

theorem shifted (h : Hy l f) {i : ℕ} (hi : i < 7) :
    bt f (shift l i b) ↔ bt (Function.update f (6+i) b) (va l) := by
  unfold bt shift
  have e : (fun j => Function.update f (6 + i) b (6 + j)) =
      Function.update (fun j => f (6 + j)) i b := by
    funext j
    by_cases r : j = i
    · rw [r, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne r, Function.update_of_ne (by omega)]
  have k := ix_u (fun j => f (6 + j)) i b 7 hi
  rw [← e] at k
  have le := ix_u (fun j => f (6+j)) i 0 7 hi
  rw [zero_mul,add_zero] at le
  have t : f (6+i)*6^i ≤ ix (fun j => f (6+j)) 7 := by omega
  have u : b*6^i + (ix (fun j => f (6+j)) 7 - f (6+i)*6^i) =
      ix (fun j => Function.update f (6+i) b (6+j)) 7 := by omega
  constructor
  · intro m
    obtain ⟨a,ha,_,x,y⟩ := h2_b 6 m
    rw [U_b (fun i => h.a _) 7 i a ha hi,decide_eq_true_eq] at y
    rw [br,← y,u] at x
    exact x
  · intro m
    apply h2_in t _ _ 6 (h.a _)
    · rw [br,u]; exact m
    · rw [U_b (fun i => h.a _) 7 i _ (h.a _) hi, decide_eq_true_eq]

theorem sound (hp : p < 13) (hb : b < 6) (h : Hy l f) :
    bt f (arcs p b l) ↔ ((Su f ∧ ¬Bd f) ∧ Cn f 13) ∧ legal p b f := by
  have a : ∀ j, Function.update f p b j < 6 := by
    intro j
    by_cases e : j = p
    · rwa [e,Function.update_self]
    · rw [Function.update_of_ne e]; exact h.a _
  have v : ∀ t, Hy t (Function.update f p b) →
      (bt (Function.update f p b) (va t) ↔ Cf S 6 (Pf (Function.update f p b))) :=
    fun t g => (v_b g).trans ⟨fun z => cf_f a z.1 z.2,fun z => ⟨cf_u z,cf_b a z⟩⟩
  rw [arcs,t_l,t_l,c_b h,t_n h,t_a h hp hb,legal,dest]
  split
  · rename_i r
    have t : Hy (pref l p b) (Function.update f p b) := by
      refine ⟨a,fun j hj => ?_⟩
      have q : Function.update f p b j = Function.update (g l) p b j := by
        by_cases e : j = p
        · rw [e,Function.update_self,Function.update_self]
        · rw [Function.update_of_ne e,Function.update_of_ne e,h.b j hj]
      rw [q]; interval_cases j <;> rfl
    have e : (fun i => f (6+i)) = fun i => Function.update f p b (6+i) := by
      funext i; rw [Function.update_of_ne (by omega)]
    rw [← v _ t]
    unfold bt
    rw [e]
  · rename_i r
    have j : p = 6+(p-6) := by omega
    have t := shifted (b := b) h (i := p-6) (by omega)
    rw [← j] at t
    rw [t,v _ (h.u (by omega) hb)]
end PG.Sv.Seven
