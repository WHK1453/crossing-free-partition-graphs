import PartitionGraphs.Gb1

namespace PG.Gb

def lp : (n : ℕ) → (Fin n → Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * A 0 j *
      lp n fun a b => A a.succ (j.succAbove b)

theorem lpd : ∀ (n : ℕ) (A : Fin n → Fin n → ℤ), lp n A = (Matrix.of A).det
  | 0, A => by simp [lp]
  | n + 1, A => by
    rw [Matrix.det_succ_row_zero, lp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lpd n]
    rfl

def rw' (d : ℕ) (q : ℕ → ℕ → ℤ) (i b : ℕ) : ℤ := if b < d then q i b else 1

def sk (d : ℕ) (q : ℕ → ℕ → ℤ) (n : ℕ) (w : Rw) : Bool :=
  (w.u ++ w.v).all (fun e => decide (e.1 < n) && decide (0 < e.2)) &&
  (decide (d + 1 ≤ (w.u ++ w.v).length) &&
  decide (lp (d + 1) (fun a b => rw' d q ((w.u ++ w.v).getD a.1 (0, 0)).1 b.1) ≠ 0))

def cf : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | e :: l, s => (if e.1 = s then e.2 else 0) + cf l s

theorem cf1 {s : ℕ} : ∀ {l : List (ℕ × ℕ)}, cf l s ≠ 0 → ∃ e ∈ l, e.1 = s
  | [], h => absurd rfl h
  | e :: l, h => by
    by_cases a : e.1 = s
    · exact ⟨e, by simp, a⟩
    · obtain ⟨f, f1, f2⟩ := cf1 (l := l) (s := s) (by simpa [cf, a] using h)
      exact ⟨f, by simp [f1], f2⟩

theorem cf2 : ∀ {l : List (ℕ × ℕ)} {e : ℕ × ℕ}, e ∈ l → 0 < e.2 → cf l e.1 ≠ 0
  | [], e, h, _ => by simp at h
  | f :: l, e, h, p => by
    rcases List.mem_cons.1 h with r | r
    · subst r
      simp only [cf, ite_true]
      omega
    · have := cf2 r p
      simp only [cf]
      omega

noncomputable section

theorem cf3 {V : Type*} [AddCommGroup V] [Module ℝ V] (x : ℕ → V) {n : ℕ} :
    ∀ {l : List (ℕ × ℕ)}, (∀ e ∈ l, e.1 < n) →
      ∑ s : Fin n, (cf l s.1 : ℝ) • x s.1 = rs x l
  | [], _ => by simp [cf, rs]
  | e :: l, h => by
    have a := cf3 x (l := l) fun f hf => h f (by simp [hf])
    simp only [cf, rs, Nat.cast_add, add_smul, Finset.sum_add_distrib, a]
    congr 1
    rw [Finset.sum_eq_single ⟨e.1, h e (by simp)⟩]
    · simp
    · intro b _ hb
      have : e.1 ≠ b.1 := fun z => hb (Fin.ext z.symm)
      simp [this]
    · simp

theorem cf4 {n : ℕ} : ∀ {l : List (ℕ × ℕ)}, (∀ e ∈ l, e.1 < n) →
    ∑ s : Fin n, (cf l s.1 : ℝ) = wt l
  | [], _ => by simp [cf, wt]
  | e :: l, h => by
    have a := cf4 (l := l) fun f hf => h f (by simp [hf])
    simp only [cf, wt, Nat.cast_add, Finset.sum_add_distrib, a]
    congr 1
    rw [Finset.sum_eq_single ⟨e.1, h e (by simp)⟩]
    · simp
    · intro b _ hb
      have : e.1 ≠ b.1 := fun z => hb (Fin.ext z.symm)
      simp [this]
    · simp

theorem tp {d : ℕ} {q : ℕ → ℕ → ℤ} {j : Fin (d + 1) → ℕ}
    (h : lp (d + 1) (fun a b => rw' d q (j a) b.1) ≠ 0) (y : E d) :
    y ∈ affineSpan ℝ ((fun a => pt d q (j a)) '' Set.univ) := by
  rw [lpd] at h
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun a b => (rw' d q (j a) b.1 : ℝ)
  have hM : M.det ≠ 0 := by
    have : M = (Matrix.of fun a b : Fin (d + 1) => rw' d q (j a) b.1).map (Int.castRingHom ℝ) :=
      rfl
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (RingHom.injective_int _)).2 h
  let z : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) y 1
  have k : Matrix.vecMul (Matrix.vecMul z M⁻¹) M = z := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (Ne.isUnit hM), Matrix.vecMul_one]
  set μ := Matrix.vecMul z M⁻¹
  have k' : ∀ b, ∑ a, μ a * M a b = z b := fun b => congrFun k b
  refine aff (μ := μ) (fun _ _ => trivial) ?_ ?_
  · have := k' (Fin.last d)
    simpa [z, M, rw'] using this
  · funext b
    have := k' b.castSucc
    simp only [z, M, rw', Fin.snoc_castSucc, Fin.val_castSucc, b.2, ite_true] at this
    simpa [pt] using this

theorem cw {d n k : ℕ} [NeZero k] {q : ℕ → ℕ → ℤ} {c : ℕ → ℕ} {W : List Rw} {N : List Sr}
    (h0 : ∀ i t, d ≤ t → q i t = 0) (hc : ∀ i, i < n → c i < k)
    (h : ck d n k q c W N = true) (h' : W.all (sk d q n) = true) :
    Ws d n k (fun t => pt d q t.1) (fun t => Fin.ofNat k (c t.1)) := by
  have hv : ∀ t : Fin n, (Fin.ofNat k (c t.1)).1 = c t.1 := fun t =>
    Nat.mod_eq_of_lt (hc t.1 t.2)
  obtain ⟨_, a2, a3⟩ := ck_s (d := d) le_rfl h0 h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := a3 i.1 i.2
    obtain ⟨t, t1, t2, _⟩ := pa_mem.1 hx
    exact ⟨⟨t, t1⟩, Fin.ext ((hv ⟨t, t1⟩).trans t2)⟩
  · intro i j ij
    obtain ⟨f, r, b1, b2⟩ := a2 i.1 i.2 j.1 j.2 fun e => ij (Fin.ext e)
    refine ⟨f, r, fun t ht => b1 _ (pa_mem.2 ⟨t.1, t.2, ?_, rfl⟩),
      fun t ht => b2 _ (pa_mem.2 ⟨t.1, t.2, ?_, rfl⟩)⟩
    · rw [← hv t, ht]
    · rw [← hv t, ht]
  · intro t j tj _
    simp only [ck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq, List.mem_range] at h
    have tj' : c t.1 ≠ j.1 := fun e => tj (Fin.ext ((hv t).trans e))
    rcases h.1 t.1 t.2 j.1 j.2 with e | ⟨w, w0, w1, w2, w3⟩
    · exact absurd e tj'
    · have s := List.all_eq_true.1 h' w w0
      simp only [sk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s
      obtain ⟨s1, s2, s3⟩ := s
      simp only [ok, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
        List.mem_range] at w3
      obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := w3
      have l1 : ∀ e ∈ w.u, e.1 < n := fun e he => (s1 e (by simp [he])).1
      have l2 : ∀ e ∈ w.v, e.1 < n := fun e he => (s1 e (by simp [he])).1
      have p2 : (0 : ℝ) < wt w.v := by exact_mod_cast o6
      have p1 : (0 : ℝ) < wt w.u := by rw [o5]; exact p2
      have key := rs_eq (d := d) h0 o7
      refine ⟨⟨w.b, o4⟩, fun s => (cf w.u s.1 : ℝ) / wt w.u, fun s => (cf w.v s.1 : ℝ) / wt w.v,
        fun e => o3 ((congrArg Fin.val e).trans w2.symm), fun s => by positivity,
        fun s => by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs
        obtain ⟨e, e1, e2⟩ := cf1 (l := w.u) (s := s.1) fun z => hs (by simp [z])
        rcases o1 e e1 with r | r
        · exact Or.inl (Fin.ext (e2.symm.trans (r.trans w1)))
        · refine Or.inr (Fin.ext ((hv s).trans ?_))
          rw [← e2, r.2, w2]
      · intro s hs
        obtain ⟨e, e1, e2⟩ := cf1 (l := w.v) (s := s.1) fun z => hs (by simp [z])
        obtain ⟨r1, r2, r3⟩ := o2 e e1
        refine ⟨fun z => nq_ne (d := d) le_rfl r3 ?_, Fin.ext ((hv s).trans ?_)⟩
        · rw [e2, w1, z]
        · rw [← e2, r2]
      · simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, cf4 l1, mul_inv_cancel₀ p1.ne']
      · simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, cf4 l2, mul_inv_cancel₀ p2.ne']
      · simp only [div_eq_inv_mul, mul_smul]
        rw [← Finset.smul_sum, ← Finset.smul_sum, cf3 _ l1, cf3 _ l2, key, o5]
      · rw [eq_top_iff]
        intro y _
        refine affineSpan_mono ℝ ?_ (tp s3 y)
        rintro _ ⟨a, -, rfl⟩
        have la : a.1 < (w.u ++ w.v).length := by have := a.2; omega
        have m : (w.u ++ w.v).getD a.1 (0, 0) ∈ w.u ++ w.v := by
          rw [← List.getElem_eq_getD (h := la) (0, 0)]
          exact List.getElem_mem la
        obtain ⟨m1, m2⟩ := s1 _ m
        refine ⟨⟨_, m1⟩, ?_, rfl⟩
        rcases List.mem_append.1 m with r | r
        · left
          exact div_ne_zero (Nat.cast_ne_zero.2 (cf2 r m2)) p1.ne'
        · right
          exact div_ne_zero (Nat.cast_ne_zero.2 (cf2 r m2)) p2.ne'

end

end PG.Gb
