import PartitionGraphs.Cert
import PartitionGraphs.Small

namespace PG

def T8 : List (List ℤ) := [
  [21, 0, 0],
  [20, 1, 0],
  [20, 0, 1],
  [19, -1, -1],
  [1, 10, 0],
  [0, 11, 0],
  [0, 10, 1],
  [-1, 9, -1],
  [1, 20, 0],
  [0, 21, 0],
  [0, 20, 1],
  [-1, 19, -1],
  [1, 0, 10],
  [0, 1, 10],
  [0, 0, 11],
  [-1, -1, 9],
  [1, 0, 20],
  [0, 1, 20],
  [0, 0, 21],
  [-1, -1, 19],
  [-9, -10, -10],
  [-10, -9, -10],
  [-10, -10, -9],
  [-11, -11, -11],
  [-19, -20, -20],
  [-20, -19, -20],
  [-20, -20, -19],
  [-21, -21, -21],
  [11, 0, 0],
  [10, 1, 0],
  [10, 0, 1],
  [9, -1, -1],
  [1, 0, 0],
  [0, 1, 0],
  [0, 0, 1],
  [-1, -1, -1]]

def C8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3]

def N8 : List Sr := [
  ⟨0, 1, [-2, 1, 2], 15⟩,
  ⟨0, 2, [-1, -1, 1], 0⟩,
  ⟨0, 3, [-1, -2, 1], -15⟩,
  ⟨1, 2, [-2, -2, 1], 15⟩,
  ⟨1, 3, [1, -1, -1], 0⟩,
  ⟨2, 3, [2, -1, -2], 15⟩]

def sv (m n k : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (N : List Sr) : Bool :=
  (List.range k).all fun a => (List.range k).all fun b => decide (b ≤ a) ||
    N.any fun s => decide (s.a = a) && (decide (s.b = b) && so m n q c s)

def su (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    decide (c (8 * i + j) = i) && (decide (c (8 * i + 4 + j) = i) &&
    (List.range 3).all fun t =>
      decide (lc q [(8 * i + j, 1)] t = lc q [(32 + i, 20), (32 + j, 1)] t) &&
      decide (lc q [(8 * i + 4 + j, 1)] t = lc q [(32 + (i + 1) % 4, 10), (32 + j, 1)] t))

def sz (q : ℕ → ℕ → ℤ) : Bool :=
  (List.range 3).all fun t => decide (lc q [(32, 1), (33, 1), (34, 1), (35, 1)] t = lc q [] t)

theorem v8 : sv 3 32 4 (tb 3 T8) (gc C8) N8 = true := by decide +kernel

theorem u8 : su (tb 3 T8) (gc C8) = true := by decide +kernel

theorem z8 : sz (tb 3 T8) = true := by decide +kernel

theorem o1 (b : ℕ → ℝ) (e : ℝ) (t : ℕ) (ht : t < 4) (h : b 0 + (b 1 + (b 2 + b 3)) = 0)
    (u : ∀ j, j < 4 → 0 ≤ 20 * b t + b j - e) (v : ∀ j, j < 4 → 10 * b t + b j - e ≤ 0) :
    0 ≤ e ∧ (e = 0 → ∀ j, j < 4 → b j = 0) := by
  have u0 := u 0 (by norm_num)
  have u1 := u 1 (by norm_num)
  have u2 := u 2 (by norm_num)
  have u3 := u 3 (by norm_num)
  have v0 := v 0 (by norm_num)
  have v1 := v 1 (by norm_num)
  have v2 := v 2 (by norm_num)
  have v3 := v 3 (by norm_num)
  constructor
  · linarith
  · intro z
    have w1 : 0 ≤ b t := by linarith
    have w2 : b t ≤ 0 := by linarith
    have w : b t = 0 := le_antisymm w2 w1
    intro j hj
    have x := u j hj
    have y := v j hj
    rw [w, z] at x y
    linarith

noncomputable section

def Q8 (i : Fin 4) : Finset (E 3) := pa 3 32 (tb 3 T8) (gc C8) i.1

theorem q8 (i j : Fin 4) (n : i ≠ j) : Sp (Q8 i) (Q8 j) := by
  have h := v8
  simp only [sv, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  have z : ∀ x y : Fin 4, x.1 < y.1 → Sp (Q8 x) (Q8 y) := by
    intro x y g
    rcases h x.1 x.2 y.1 y.2 with r | ⟨s, _, g1, g2, g3⟩
    · omega
    · have r := so_s (d := 3) le_rfl g3
      rw [g1, g2] at r
      exact r
  have o : i.1 ≠ j.1 := fun e => n (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne o with r | r
  · exact z i j r
  · exact (z j i r).symm

def r8 (j : ℕ) : E 3 := pt 3 (tb 3 T8) (32 + j)

theorem k8 (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    (gc C8 (8 * i + j) = i ∧ gc C8 (8 * i + 4 + j) = i) ∧
    pt 3 (tb 3 T8) (8 * i + j) = (20 : ℝ) • r8 i + r8 j ∧
    pt 3 (tb 3 T8) (8 * i + 4 + j) = (10 : ℝ) • r8 ((i + 1) % 4) + r8 j := by
  have h := u8
  simp only [su, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨a, b, e⟩ := h i hi j hj
  have x := rs_eq (d := 3) (tb0 3 T8) fun t ht => (e t ht).1
  have y := rs_eq (d := 3) (tb0 3 T8) fun t ht => (e t ht).2
  refine ⟨⟨a, b⟩, ?_, ?_⟩
  · simpa [rs, r8] using x
  · simpa [rs, r8] using y

theorem zr : r8 0 + (r8 1 + (r8 2 + r8 3)) = 0 := by
  have h := z8
  simp only [sz, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  have x := rs_eq (d := 3) (tb0 3 T8) h
  simpa [rs, r8] using x

theorem ob (F : Fin 4 → E 3 → ℝ) (hF : ∀ i, Ae (F i))
    (h : ∀ i, ∀ x ∈ Q8 i, ∀ j, F j x ≤ F i x) :
    ∀ l, ∀ x ∈ Q8 l, ∀ i j, F i x = F j x := by
  choose f c hf using hF
  have m1 : ∀ (i : Fin 4) (j : ℕ), j < 4 → (20 : ℝ) • r8 i.1 + r8 j ∈ Q8 i := by
    intro i j hj
    obtain ⟨⟨a, _⟩, b, _⟩ := k8 i.1 j i.2 hj
    rw [← b]
    have hi := i.2
    exact pa_mem.2 ⟨_, by omega, a, rfl⟩
  have m2 : ∀ (i : Fin 4) (j : ℕ), j < 4 → (10 : ℝ) • r8 ((i.1 + 1) % 4) + r8 j ∈ Q8 i := by
    intro i j hj
    obtain ⟨⟨_, a⟩, _, b⟩ := k8 i.1 j i.2 hj
    rw [← b]
    have hi := i.2
    exact pa_mem.2 ⟨_, by omega, a, rfl⟩
  have ev : ∀ (i : Fin 4) (s : ℝ) (a b : ℕ),
      F i (s • r8 a + r8 b) = s * f i (r8 a) + f i (r8 b) - c i := by
    intro i s a b
    rw [hf i, map_add, map_smul, smul_eq_mul]
  have sm : ∀ i, f i (r8 0) + (f i (r8 1) + (f i (r8 2) + f i (r8 3))) = 0 := by
    intro i
    have t := congrArg (f i) zr
    rw [map_add, map_add, map_add, map_zero] at t
    exact t
  have st : ∀ l i : Fin 4, i.1 = (l.1 + 1) % 4 → 0 ≤ c i - c l ∧
      (c i - c l = 0 → ∀ j, j < 4 → f i (r8 j) - f l (r8 j) = 0) := by
    intro l i e
    refine o1 (fun j => f i (r8 j) - f l (r8 j)) (c i - c l) i.1 i.2 ?_ ?_ ?_
    · show f i (r8 0) - f l (r8 0) + (f i (r8 1) - f l (r8 1) +
        (f i (r8 2) - f l (r8 2) + (f i (r8 3) - f l (r8 3)))) = 0
      have a := sm i
      have b := sm l
      linarith
    · intro j hj
      have t := h i _ (m1 i j hj) l
      rw [ev, ev] at t
      show 0 ≤ 20 * (f i (r8 i.1) - f l (r8 i.1)) + (f i (r8 j) - f l (r8 j)) - (c i - c l)
      linarith
    · intro j hj
      have t := h l _ (m2 l j hj) i
      rw [← e, ev, ev] at t
      show 10 * (f i (r8 i.1) - f l (r8 i.1)) + (f i (r8 j) - f l (r8 j)) - (c i - c l) ≤ 0
      linarith
  obtain ⟨a1, b1⟩ := st 0 1 rfl
  obtain ⟨a2, b2⟩ := st 1 2 rfl
  obtain ⟨a3, b3⟩ := st 2 3 rfl
  obtain ⟨a0, _⟩ := st 3 0 rfl
  have e1 : c 1 - c 0 = 0 := by linarith
  have e2 : c 2 - c 1 = 0 := by linarith
  have e3 : c 3 - c 2 = 0 := by linarith
  have q : ∀ (s : ℝ) (a b : ℕ), a < 4 → b < 4 → ∀ i, F i (s • r8 a + r8 b) =
      F 0 (s • r8 a + r8 b) := by
    intro s a b ha hb i
    have w : ∀ x y : Fin 4, c x - c y = 0 → (∀ j, j < 4 → f x (r8 j) - f y (r8 j) = 0) →
        F x (s • r8 a + r8 b) = F y (s • r8 a + r8 b) := by
      intro x y u v
      rw [ev, ev, sub_eq_zero.1 (v a ha), sub_eq_zero.1 (v b hb), sub_eq_zero.1 u]
    have w1 := w 1 0 e1 (b1 e1)
    have w2 := w 2 1 e2 (b2 e2)
    have w3 := w 3 2 e3 (b3 e3)
    match i with
    | 0 => rfl
    | 1 => exact w1
    | 2 => exact w2.trans w1
    | 3 => exact (w3.trans w2).trans w1
  intro l x hx i j
  obtain ⟨n, hn, _, e⟩ := pa_mem.1 hx
  obtain ⟨a, ha, b, hb, g⟩ : ∃ a, a < 4 ∧ ∃ b, b < 4 ∧ (n = 8 * a + b ∨ n = 8 * a + 4 + b) :=
    ⟨n / 8, by omega, n % 4, by omega, by omega⟩
  obtain ⟨_, k1, k2⟩ := k8 a b ha hb
  rw [← e]
  rcases g with g | g
  · rw [g, k1, q _ _ _ ha hb i, q _ _ _ ha hb j]
  · rw [g, k2, q _ _ _ (Nat.mod_lt _ (by norm_num)) hb i,
      q _ _ _ (Nat.mod_lt _ (by norm_num)) hb j]

end

end PG
