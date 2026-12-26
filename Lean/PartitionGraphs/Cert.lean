import PartitionGraphs.Basic

open scoped Pointwise

namespace PG

structure Rw where
  i : ℕ
  j : ℕ
  b : ℕ
  u : List (ℕ × ℕ)
  v : List (ℕ × ℕ)

structure Sr where
  a : ℕ
  b : ℕ
  g : List ℤ
  r : ℤ

structure Zr where
  i : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  w : ℕ
  u : List (ℕ × ℕ)
  v : List (ℕ × ℕ)

def tb (m : ℕ) (T : List (List ℤ)) (i t : ℕ) : ℤ :=
  if t < m then (T.getD i []).getD t 0 else 0

def gc (C : List ℕ) (i : ℕ) : ℕ := C.getD i 0

def gl (g : List ℤ) (t : ℕ) : ℤ := g.getD t 0

def lc (q : ℕ → ℕ → ℤ) : List (ℕ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | e :: l, t => (e.2 : ℤ) * q e.1 t + lc q l t

def dt (g y : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => dt g y t + g t * y t

def nq (m : ℕ) (q : ℕ → ℕ → ℤ) (i j : ℕ) : Bool :=
  (List.range m).any fun t => decide (q i t ≠ q j t)

def ok (m n k : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (w : Rw) : Bool :=
  w.u.all (fun e => decide (e.1 = w.i) || (decide (e.1 < n) && decide (c e.1 = w.j))) &&
  (w.v.all (fun e => decide (e.1 < n) && (decide (c e.1 = w.b) && nq m q e.1 w.i)) &&
  (decide (w.b ≠ w.j) && (decide (w.b < k) &&
  (decide (wt w.u = wt w.v) && (decide (0 < wt w.v) &&
  (List.range m).all fun t => decide (lc q w.u t = lc q w.v t))))))

def so (m n : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (s : Sr) : Bool :=
  (List.range n).all fun i =>
    (!decide (c i = s.a) || decide (dt (gl s.g) (q i) m < s.r)) &&
    (!decide (c i = s.b) || decide (s.r < dt (gl s.g) (q i) m))

def ck (m n k : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (W : List Rw) (N : List Sr) : Bool :=
  ((List.range n).all fun i => (List.range k).all fun j => decide (c i = j) ||
    W.any fun w => decide (w.i = i) && (decide (w.j = j) && ok m n k q c w)) &&
  (((List.range k).all fun a => (List.range k).all fun b => decide (b ≤ a) ||
    N.any fun s => decide (s.a = a) && (decide (s.b = b) && so m n q c s)) &&
  (List.range k).all fun a => (List.range n).any fun i => decide (c i = a))

def tw (m n : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (a i j : ℕ) : Bool :=
  decide (i < n) && (decide (j < n) && (decide (c i = a) && (decide (c j = a) && nq m q i j)))

def zk (m n k : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (w : Zr) : Bool :=
  w.u.all (fun e => decide (e.1 < n) && (decide (c e.1 = w.b) && nq m q e.1 w.i)) &&
  (w.v.all (fun e => decide (e.1 < n) && (decide (c e.1 = w.b) && nq m q e.1 w.i)) &&
  (decide (w.b < k) && (decide (0 < w.x) &&
  (decide (wt w.u = w.x + w.y) && (decide (wt w.v = w.x + w.w) &&
  (List.range m).all fun t =>
    decide ((w.x : ℤ) * q n t + (w.y : ℤ) * q w.i t = lc q w.u t) &&
    decide ((w.x : ℤ) * q (n + 1) t + (w.w : ℤ) * q w.i t = lc q w.v t))))))

def zs (m n : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (s : Sr) : Bool :=
  (List.range n).all (fun i => !decide (c i = s.a) || decide (dt (gl s.g) (q i) m < s.r)) &&
  (decide (s.r < dt (gl s.g) (q n) m) && decide (s.r < dt (gl s.g) (q (n + 1)) m))

def ce (m n k : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (Z : List Zr) (M : List Sr) : Bool :=
  ((List.range n).all fun i => Z.any fun w => decide (w.i = i) && zk m n k q c w) &&
  (((List.range k).all fun a => M.any fun s => decide (s.a = a) && zs m n q c s) &&
  (decide (q n 0 = 0) && decide (q (n + 1) 0 = 1)))

noncomputable section

def pt (d : ℕ) (q : ℕ → ℕ → ℤ) (i : ℕ) : Fin d → ℝ := fun t => ((q i t.1 : ℤ) : ℝ)

def pa (d n : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (a : ℕ) : Finset (Fin d → ℝ) :=
  ((Finset.range n).filter fun i => c i = a).image (pt d q)

def ln (d : ℕ) (g : ℕ → ℤ) : ℕ → ((Fin d → ℝ) →ₗ[ℝ] ℝ)
  | 0 => 0
  | t + 1 => ln d g t + ((g t : ℤ) : ℝ) •
      (if h : t < d then LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (⟨t, h⟩ : Fin d) else 0)

def zp (d : ℕ) (q : ℕ → ℕ → ℤ) (n : ℕ) (s : ℝ) : Fin d → ℝ :=
  (1 - s) • pt d q n + s • pt d q (n + 1)

variable {d m n k : ℕ} {q : ℕ → ℕ → ℤ} {c : ℕ → ℕ}

theorem tb0 (m : ℕ) (T : List (List ℤ)) : ∀ i t, m ≤ t → tb m T i t = 0 := by
  intro i t h
  unfold tb
  rw [if_neg (by omega)]

theorem pa_mem {a : ℕ} {x : Fin d → ℝ} :
    x ∈ pa d n q c a ↔ ∃ i, i < n ∧ c i = a ∧ pt d q i = x := by
  unfold pa
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, h, e⟩
    rw [Finset.mem_filter, Finset.mem_range] at h
    exact ⟨i, h.1, h.2, e⟩
  · rintro ⟨i, h, g, e⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 h, g⟩, e⟩

theorem rs_pt (l : List (ℕ × ℕ)) :
    rs (pt d q) l = fun t : Fin d => ((lc q l t.1 : ℤ) : ℝ) := by
  induction l with
  | nil =>
    funext t
    simp [rs, lc]
  | cons e l ih =>
    funext t
    have a : ((lc q (e :: l) t.1 : ℤ) : ℝ) =
        (e.2 : ℝ) * ((q e.1 t.1 : ℤ) : ℝ) + ((lc q l t.1 : ℤ) : ℝ) := by
      simp [lc]
    have b : rs (pt d q) (e :: l) t = (e.2 : ℝ) * ((q e.1 t.1 : ℤ) : ℝ) + rs (pt d q) l t := rfl
    show rs (pt d q) (e :: l) t = ((lc q (e :: l) t.1 : ℤ) : ℝ)
    rw [a, b, ih]

theorem lc0 (h : ∀ i t, m ≤ t → q i t = 0) (l : List (ℕ × ℕ)) (t : ℕ) (g : m ≤ t) :
    lc q l t = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    show (e.2 : ℤ) * q e.1 t + lc q l t = 0
    rw [h e.1 t g, ih, mul_zero, add_zero]

theorem rs_eq (h : ∀ i t, m ≤ t → q i t = 0) {u v : List (ℕ × ℕ)}
    (a : ∀ t, t < m → lc q u t = lc q v t) : rs (pt d q) u = rs (pt d q) v := by
  rw [rs_pt, rs_pt]
  funext t
  show ((lc q u t.1 : ℤ) : ℝ) = ((lc q v t.1 : ℤ) : ℝ)
  by_cases g : t.1 < m
  · rw [a _ g]
  · have g' : m ≤ t.1 := by omega
    rw [lc0 h u t.1 g', lc0 h v t.1 g']

theorem nq_ne (l : m ≤ d) {i j : ℕ} (h : nq m q i j = true) : pt d q i ≠ pt d q j := by
  unfold nq at h
  obtain ⟨t, a, b⟩ := List.any_eq_true.1 h
  have a' := List.mem_range.1 a
  have b' : q i t ≠ q j t := by simpa using b
  intro g
  have e : ((q i t : ℤ) : ℝ) = ((q j t : ℤ) : ℝ) := congrFun g ⟨t, lt_of_lt_of_le a' l⟩
  exact b' (Int.cast_injective e)

theorem ok_s (l : m ≤ d) (h0 : ∀ i t, m ≤ t → q i t = 0) {w : Rw}
    (h : ok m n k q c w = true) : w.b ≠ w.j ∧ w.b < k ∧
    ¬Disjoint (hu (insert (pt d q w.i) (pa d n q c w.j)))
      (hu ((pa d n q c w.b).erase (pt d q w.i))) := by
  simp only [ok, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨a, b, e, f, g, p, r⟩ := h
  refine ⟨e, f, meet (hu_cv _) (hu_cv _) (pt d q) (u := w.u) (v := w.v) ?_ ?_ (rs_eq h0 r) g p⟩
  · intro x hx
    apply hu_sub
    rcases a x hx with y | ⟨y, z⟩
    · rw [y]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (pa_mem.2 ⟨_, y, z, rfl⟩)
  · intro x hx
    obtain ⟨y, z, s⟩ := b x hx
    exact hu_sub (Finset.mem_erase.2 ⟨nq_ne l s, pa_mem.2 ⟨_, y, z, rfl⟩⟩)

theorem ln_pt (g : ℕ → ℤ) (i : ℕ) :
    ∀ m, m ≤ d → ln d g m (pt d q i) = ((dt g (q i) m : ℤ) : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [ln, dt]
  | succ t ih =>
    intro l
    have h : t < d := by omega
    have a : ((dt g (q i) (t + 1) : ℤ) : ℝ) =
        ((dt g (q i) t : ℤ) : ℝ) + ((g t : ℤ) : ℝ) * ((q i t : ℤ) : ℝ) := by
      simp [dt]
    rw [a, ← ih (by omega)]
    have b : ln d g (t + 1) = ln d g t + ((g t : ℤ) : ℝ) •
        (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (⟨t, h⟩ : Fin d)) := by
      show ln d g t + ((g t : ℤ) : ℝ) •
        (if h : t < d then LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (⟨t, h⟩ : Fin d) else 0) = _
      rw [dif_pos h]
    rw [b]
    rfl

theorem so_s (l : m ≤ d) {s : Sr} (h : so m n q c s = true) :
    Sp (pa d n q c s.a) (pa d n q c s.b) := by
  simp only [so, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at h
  refine ⟨ln d (gl s.g) m, ((s.r : ℤ) : ℝ), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, a, b, rfl⟩ := pa_mem.1 hx
    rw [ln_pt _ _ m l]
    rcases (h i a).1 with z | z
    · exact absurd b z
    · exact Int.cast_lt.2 z
  · intro x hx
    obtain ⟨i, a, b, rfl⟩ := pa_mem.1 hx
    rw [ln_pt _ _ m l]
    rcases (h i a).2 with z | z
    · exact absurd b z
    · exact Int.cast_lt.2 z

theorem ck_s {W : List Rw} {N : List Sr} (l : m ≤ d) (h0 : ∀ i t, m ≤ t → q i t = 0)
    (h : ck m n k q c W N = true) :
    (∀ i, i < n → ∀ j, j < k → c i ≠ j → ∃ b, b < k ∧ b ≠ j ∧
      ¬Disjoint (hu (insert (pt d q i) (pa d n q c j)))
        (hu ((pa d n q c b).erase (pt d q i)))) ∧
    (∀ x, x < k → ∀ y, y < k → x ≠ y → Sp (pa d n q c x) (pa d n q c y)) ∧
    ∀ a, a < k → (pa d n q c a).Nonempty := by
  simp only [ck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨a, b, e⟩ := h
  have z : ∀ x, x < k → ∀ y, y < k → x < y → Sp (pa d n q c x) (pa d n q c y) := by
    intro x hx y hy g
    rcases b x hx y hy with r | ⟨s, _, g1, g2, g3⟩
    · omega
    · have r := so_s (d := d) l g3
      rw [g1, g2] at r
      exact r
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj g
    rcases a i hi j hj with r | ⟨w, _, g1, g2, g3⟩
    · exact absurd r g
    · obtain ⟨u, v, t⟩ := ok_s (d := d) l h0 g3
      rw [g1, g2] at t
      rw [g2] at u
      exact ⟨w.b, v, u, t⟩
  · intro x hx y hy g
    rcases Nat.lt_or_gt_of_ne g with r | r
    · exact z x hx y hy r
    · exact (z y hy x hx r).symm
  · intro x hx
    obtain ⟨i, u, v⟩ := e x hx
    exact ⟨_, pa_mem.2 ⟨i, u, v, rfl⟩⟩

theorem tw_s (l : m ≤ d) {a i j : ℕ} (h : tw m n q c a i j = true) :
    1 < (pa d n q c a).card := by
  simp only [tw, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u, v, w, x, y⟩ := h
  exact Finset.one_lt_card.2
    ⟨_, pa_mem.2 ⟨i, u, w, rfl⟩, _, pa_mem.2 ⟨j, v, x, rfl⟩, nq_ne l y⟩

theorem pa_0 (h0 : ∀ i t, m ≤ t → q i t = 0) {a : ℕ} {x : Fin d → ℝ}
    (h : x ∈ pa d n q c a) (t : Fin d) (g : m ≤ t.1) : x t = 0 := by
  obtain ⟨i, _, _, rfl⟩ := pa_mem.1 h
  show ((q i t.1 : ℤ) : ℝ) = 0
  rw [h0 i t.1 g, Int.cast_zero]

theorem tab {W : List Rw} {N : List Sr} (l : m ≤ d) (hk : 1 < k)
    (h0 : ∀ i t, m ≤ t → q i t = 0) (h : ck m n k q c W N = true) {i j i' j' : ℕ}
    (u : tw m n q c 0 i j = true) (v : tw m n q c 1 i' j' = true) : Bad d m k := by
  obtain ⟨a, b, e⟩ := ck_s (d := d) l h0 h
  obtain ⟨s, P, Q, r⟩ := iso k (Fintype.card_fin k) (fun x : Fin k => pa d n q c x.1)
    (fun x => e x.1 x.2)
    (fun x y g => b x.1 x.2 y.1 y.2 fun z => g (Fin.ext z))
    (by
      intro x y g z hz _
      obtain ⟨i, i1, i2, rfl⟩ := pa_mem.1 hz
      obtain ⟨o, o1, o2, o3⟩ := a i i1 y.1 y.2 fun z => g (Fin.ext (i2.symm.trans z))
      exact ⟨⟨o, o1⟩, fun z => o2 (congrArg Fin.val z), o3⟩)
    ⟨⟨0, by omega⟩, ⟨1, hk⟩, fun z => Nat.zero_ne_one (congrArg Fin.val z),
      tw_s l u, tw_s l v⟩
  refine ⟨_, s, ?_, P, Q, r⟩
  intro x hx t g
  obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.1 hx
  exact pa_0 h0 hy t g

theorem zk_s (l : m ≤ d) (h0 : ∀ i t, m ≤ t → q i t = 0) {w : Zr}
    (h : zk m n k q c w = true) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    w.b < k ∧ ¬Disjoint (hu (insert (pt d q w.i) {zp d q n s}))
      (hu ((pa d n q c w.b).erase (pt d q w.i))) := by
  simp only [zk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨a, b, e, f, g, p, r⟩ := h
  have a1 : ∀ e ∈ w.u, pt d q e.1 ∈ hu ((pa d n q c w.b).erase (pt d q w.i)) := by
    intro x hx
    obtain ⟨y, z, s⟩ := a x hx
    exact hu_sub (Finset.mem_erase.2 ⟨nq_ne l s, pa_mem.2 ⟨_, y, z, rfl⟩⟩)
  have b1 : ∀ e ∈ w.v, pt d q e.1 ∈ hu ((pa d n q c w.b).erase (pt d q w.i)) := by
    intro x hx
    obtain ⟨y, z, s⟩ := b x hx
    exact hu_sub (Finset.mem_erase.2 ⟨nq_ne l s, pa_mem.2 ⟨_, y, z, rfl⟩⟩)
  obtain ⟨y0, h1, e1⟩ := Set.mem_smul_set.1
    (rs_mem (hu_cv _) (ne_of a1 (by omega)) (pt d q) w.u a1)
  obtain ⟨y1, h2, e2⟩ := Set.mem_smul_set.1
    (rs_mem (hu_cv _) (ne_of b1 (by omega)) (pt d q) w.v b1)
  have f1 : (w.x : ℝ) • pt d q n + (w.y : ℝ) • pt d q w.i = rs (pt d q) w.u := by
    have t := rs_eq (d := d) (u := [(n, w.x), (w.i, w.y)]) (v := w.u) h0
      (fun t ht => by simpa [lc] using (r t ht).1)
    simpa [rs] using t
  have f2 : (w.x : ℝ) • pt d q (n + 1) + (w.w : ℝ) • pt d q w.i = rs (pt d q) w.v := by
    have t := rs_eq (d := d) (u := [(n + 1, w.x), (w.i, w.w)]) (v := w.v) h0
      (fun t ht => by simpa [lc] using (r t ht).2)
    simpa [rs] using t
  have k1 : ((w.x : ℝ) + (w.y : ℝ)) • y0 =
      (w.x : ℝ) • pt d q n + (w.y : ℝ) • pt d q w.i := by
    rw [f1, ← Nat.cast_add, ← g]
    exact e1
  have k2 : ((w.x : ℝ) + (w.w : ℝ)) • y1 =
      (w.x : ℝ) • pt d q (n + 1) + (w.w : ℝ) • pt d q w.i := by
    rw [f2, ← Nat.cast_add, ← p]
    exact e2
  refine ⟨e, seg (hu_cv _) (hu_cv _) (Nat.cast_pos.2 f) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    s0 s1 ?_ (hu_sub (Finset.mem_insert_self _ _)) h1 h2 k1 k2⟩
  show zp d q n s ∈ hu (insert (pt d q w.i) {zp d q n s})
  exact hu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem zs_s (l : m ≤ d) {o : Sr} (h : zs m n q c o = true) {s : ℝ} (s0 : 0 ≤ s)
    (s1 : s ≤ 1) : Sp (pa d n q c o.a) {zp d q n s} := by
  simp only [zs, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨a, b, e⟩ := h
  refine ⟨ln d (gl o.g) m, ((o.r : ℤ) : ℝ), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, u, v, rfl⟩ := pa_mem.1 hx
    rw [ln_pt _ _ m l]
    rcases a i u with z | z
    · exact absurd v z
    · exact Int.cast_lt.2 z
  · intro x hx
    rw [Finset.mem_singleton.1 hx]
    have b' : ((o.r : ℤ) : ℝ) < ln d (gl o.g) m (pt d q n) := by
      rw [ln_pt _ _ m l]
      exact Int.cast_lt.2 b
    have e' : ((o.r : ℤ) : ℝ) < ln d (gl o.g) m (pt d q (n + 1)) := by
      rw [ln_pt _ _ m l]
      exact Int.cast_lt.2 e
    have g : ln d (gl o.g) m (zp d q n s) = (1 - s) * ln d (gl o.g) m (pt d q n) +
        s * ln d (gl o.g) m (pt d q (n + 1)) := by
      unfold zp
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [g]
    have s2 : 0 ≤ 1 - s := by linarith
    rcases le_total (ln d (gl o.g) m (pt d q n)) (ln d (gl o.g) m (pt d q (n + 1))) with t | t
    · have p := mul_nonneg s0 (sub_nonneg.2 t)
      nlinarith
    · have p := mul_nonneg s2 (sub_nonneg.2 t)
      nlinarith

theorem fam {W : List Rw} {N : List Sr} {Z : List Zr} {M : List Sr} (l : m ≤ d) (hm : 0 < m)
    (hk : 1 < k) (h0 : ∀ i t, m ≤ t → q i t = 0) (h : ck m n k q c W N = true)
    (h' : ce m n k q c Z M = true) {i j i' j' : ℕ}
    (u : tw m n q c 0 i j = true) (v : tw m n q c 1 i' j' = true) (r : ℕ) :
    Bad d m (k + r) := by
  obtain ⟨a, b, e⟩ := ck_s (d := d) l h0 h
  simp only [ce, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.mem_range] at h'
  obtain ⟨a', b', c0, c1⟩ := h'
  have t0 : ∀ x : Fin r, 0 ≤ (x.1 : ℝ) / (r : ℝ) := fun x =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have t1 : ∀ x : Fin r, (x.1 : ℝ) / (r : ℝ) ≤ 1 := fun x =>
    div_le_one_of_le₀ (Nat.cast_le.2 x.2.le) (Nat.cast_nonneg _)
  have hd : 0 < d := by omega
  have z0 : ∀ s : ℝ, zp d q n s ⟨0, hd⟩ = s := by
    intro s
    show (1 - s) * ((q n 0 : ℤ) : ℝ) + s * ((q (n + 1) 0 : ℤ) : ℝ) = s
    rw [c0, c1]
    simp
  have z1 : ∀ s s' : ℝ, s < s' → Sp {zp d q n s} {zp d q n s'} := by
    intro s s' g
    refine ⟨LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (⟨0, hd⟩ : Fin d), (s + s') / 2,
      fun x hx => ?_, fun x hx => ?_⟩
    · have o : x ⟨0, hd⟩ = s := by
        rw [Finset.mem_singleton.1 hx]
        exact z0 s
      show x ⟨0, hd⟩ < (s + s') / 2
      rw [o]
      linarith
    · have o : x ⟨0, hd⟩ = s' := by
        rw [Finset.mem_singleton.1 hx]
        exact z0 s'
      show (s + s') / 2 < x ⟨0, hd⟩
      rw [o]
      linarith
  have z2 : ∀ x y : Fin r, x.1 < y.1 → (x.1 : ℝ) / (r : ℝ) < (y.1 : ℝ) / (r : ℝ) := by
    intro x y g
    have p : 0 < r := by omega
    exact div_lt_div_of_pos_right (Nat.cast_lt.2 g) (Nat.cast_pos.2 p)
  have z3 : ∀ x, x < k → ∀ y : Fin r,
      Sp (pa d n q c x) {zp d q n ((y.1 : ℝ) / (r : ℝ))} := by
    intro x hx y
    obtain ⟨s, _, g1, g2⟩ := b' x hx
    have p := zs_s (d := d) l g2 (t0 y) (t1 y)
    rw [g1] at p
    exact p
  let A : Fin k ⊕ Fin r → Finset (Fin d → ℝ) :=
    Sum.elim (fun x => pa d n q c x.1) fun y => {zp d q n ((y.1 : ℝ) / (r : ℝ))}
  have q1 : ∀ x, (A x).Nonempty := by
    intro x
    rcases x with x | x
    · exact e x.1 x.2
    · exact Finset.singleton_nonempty _
  have q2 : ∀ x y, x ≠ y → Sp (A x) (A y) := by
    intro x y g
    rcases x with x | x
    · rcases y with y | y
      · exact b x.1 x.2 y.1 y.2 fun z => g (congrArg Sum.inl (Fin.ext z))
      · exact z3 x.1 x.2 y
    · rcases y with y | y
      · exact (z3 y.1 y.2 x).symm
      · have o : x.1 ≠ y.1 := fun z => g (congrArg Sum.inr (Fin.ext z))
        rcases Nat.lt_or_gt_of_ne o with p | p
        · exact z1 _ _ (z2 x y p)
        · exact (z1 _ _ (z2 y x p)).symm
  have q3 : ∀ x y, x ≠ y → ∀ z ∈ A x, ((A x).erase z).Nonempty →
      ∃ o, o ≠ y ∧ ¬Disjoint (hu (insert z (A y))) (hu ((A o).erase z)) := by
    intro x y g z hz p
    rcases x with x | x
    · have hz' : z ∈ pa d n q c x.1 := hz
      obtain ⟨i, i1, i2, rfl⟩ := pa_mem.1 hz'
      rcases y with y | y
      · obtain ⟨o, o1, o2, o3⟩ := a i i1 y.1 y.2 fun z =>
          g (congrArg Sum.inl (Fin.ext (i2.symm.trans z)))
        exact ⟨Sum.inl ⟨o, o1⟩, fun z => o2 (congrArg Fin.val (Sum.inl.inj z)), o3⟩
      · obtain ⟨w, _, g1, g2⟩ := a' i i1
        obtain ⟨o1, o2⟩ := zk_s (d := d) l h0 g2 (t0 y) (t1 y)
        rw [g1] at o2
        exact ⟨Sum.inl ⟨w.b, o1⟩, Sum.inl_ne_inr, o2⟩
    · exfalso
      have hz' : z = zp d q n ((x.1 : ℝ) / (r : ℝ)) := Finset.mem_singleton.1 hz
      have p' : (({zp d q n ((x.1 : ℝ) / (r : ℝ))} : Finset (Fin d → ℝ)).erase z).Nonempty := p
      rw [hz', Finset.erase_singleton] at p'
      exact Finset.not_nonempty_empty p'
  have q4 : ∃ x y, x ≠ y ∧ 1 < (A x).card ∧ 1 < (A y).card :=
    ⟨Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, hk⟩,
      fun z => Nat.zero_ne_one (congrArg Fin.val (Sum.inl.inj z)), tw_s l u, tw_s l v⟩
  obtain ⟨s, P, Q, o⟩ := iso (k + r) (by simp) A q1 q2 q3 q4
  refine ⟨_, s, ?_, P, Q, o⟩
  intro x hx t g
  obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.1 hx
  rcases y with y | y
  · have hy' : x ∈ pa d n q c y.1 := hy
    exact pa_0 h0 hy' t g
  · have hy' : x = zp d q n ((y.1 : ℝ) / (r : ℝ)) := Finset.mem_singleton.1 hy
    rw [hy']
    show (1 - (y.1 : ℝ) / (r : ℝ)) * ((q n t.1 : ℤ) : ℝ) +
      (y.1 : ℝ) / (r : ℝ) * ((q (n + 1) t.1 : ℤ) : ℝ) = 0
    rw [h0 n t.1 g, h0 (n + 1) t.1 g]
    simp

end

end PG
