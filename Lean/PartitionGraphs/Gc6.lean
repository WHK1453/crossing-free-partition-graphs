import PartitionGraphs.Gc5

namespace PG.Gc

set_option linter.unusedSectionVars false

noncomputable section

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {R : Type} [Fintype R]

theorem b7t (u : V3) (l : Bool ⊕ Option R) : ∃ t : ℝ, t ≠ 0 ∧ b7 (Z := Z) u l = (t • u, 0) := by
  rcases l with s | o
  · exact ⟨1, one_ne_zero, by simp [b7]⟩
  · exact ⟨-2, by norm_num, by simp [b7]⟩

theorem a7f (c e : V3) (a : R → Z) (l : Bool ⊕ Option R) :
    ∃ q : ℝ, |q| ≤ 9 / 10 ∧ (a7 c e a l).1 = c + q • e := by
  rcases l with s | o
  · refine ⟨9 / 10 * sb' s, ?_, rfl⟩
    cases s <;> simp [sb'] <;> norm_num [abs_of_pos]
  · exact ⟨0, by norm_num, by simp [a7]⟩

theorem sbp (s : Bool) : sb' s = 1 ∨ sb' s = -1 := by cases s <;> simp [sb']

theorem sba (s : Bool) : 1 ≤ |sb' s| := by cases s <;> simp [sb']

theorem sbi {s t : Bool} (h : sb' s = sb' t) : s = t := by
  revert h
  cases s <;> cases t <;> simp [sb'] <;> norm_num

theorem sbe {y : ℝ} (h : y = 1 ∨ y = -1) : ∃ s, sb' s = y := by
  rcases h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

abbrev K7 (n : ℕ) := (Fin 3 × Bool) ⊕ Fin n

def L7 (n : ℕ) (R : Type) : K7 n → Type
  | .inl _ => Bool ⊕ Option R
  | .inr _ => Unit

instance (n : ℕ) (R : Type) [Fintype R] : ∀ i, Fintype (L7 n R i)
  | .inl _ => inferInstanceAs (Fintype (Bool ⊕ Option R))
  | .inr _ => inferInstanceAs (Fintype Unit)

instance (n : ℕ) (R : Type) : ∀ i, Nonempty (L7 n R i)
  | .inl _ => inferInstanceAs (Nonempty (Bool ⊕ Option R))
  | .inr _ => inferInstanceAs (Nonempty Unit)

def et (n : ℕ) : ℝ := 1 / (40 * (n + 1))

theorem et0 (n : ℕ) : 0 < et n := by unfold et; positivity

theorem et1 (n : ℕ) : et n ≤ 1 / 40 := by
  unfold et
  apply one_div_le_one_div_of_le (by norm_num)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem eti {m n : ℕ} (h : et m = et n) : m = n := by
  unfold et at h
  have a : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have b : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  exact Nat.cast_injective (R := ℝ) (by linarith)

def A7 (n : ℕ) (a : R → Z) : ∀ i, L7 n R i → V3 × Z
  | .inl (i, s) => a7 (cc i (sb' s)) (ee i) a
  | .inr l => fun _ => (oo (et l), 0)

def B7 (n : ℕ) (Z : Type*) [AddCommGroup Z] [Module ℝ Z] : ∀ i, L7 n R i → V3 × Z
  | .inl (i, s) => b7 (uu i (sb' s))
  | .inr _ => fun _ => 0

theorem x7 (n : ℕ) (a : R → Z) (i j : K7 n) (h : i ≠ j) : Sq (A7 n a) (B7 n Z) 0 i j := by
  have w : ∀ (f : V3 →ₗ[ℝ] ℝ) (u : V3), f u = 0 → ∀ l : Bool ⊕ Option R,
      (f ∘ₗ LinearMap.fst ℝ V3 Z) (b7 u l) = 0 := by
    intro f u h l
    obtain ⟨t, _, e⟩ := b7t (Z := Z) u l
    rw [e]
    simp [h]
  have p : ∀ (i i' : Fin 3) (s s' : Bool) (f : V3 →ₗ[ℝ] ℝ) (r : ℝ), f (uu i (sb' s)) = 0 →
      f (uu i' (sb' s')) = 0 → Lo f r i (sb' s) → Hi f r i' (sb' s') →
      Sq (A7 n a) (B7 n Z) 0 (Sum.inl (i, s)) (Sum.inl (i', s')) := by
    intro i i' s s' f r f1 f2 f3 f4
    refine ⟨f ∘ₗ LinearMap.fst ℝ V3 Z, r, map_zero _, fun l => ⟨w f _ f1 l, ?_⟩,
      fun l => ⟨w f _ f2 l, ?_⟩⟩
    · obtain ⟨q, q1, q2⟩ := a7f (cc i (sb' s)) (ee i) a l
      show f (a7 (cc i (sb' s)) (ee i) a l).1 < r
      rw [q2]
      exact f3 q q1
    · obtain ⟨q, q1, q2⟩ := a7f (cc i' (sb' s')) (ee i') a l
      show r < f (a7 (cc i' (sb' s')) (ee i') a l).1
      rw [q2]
      exact f4 q q1
  have z : ∀ (i : Fin 3) (s : Bool) (l : Fin n),
      Sq (A7 n a) (B7 n Z) 0 (Sum.inl (i, s)) (Sum.inr l) := by
    intro i s l
    obtain ⟨f, f1, f2, f3⟩ := so (sb' s) i
    have f2' : ∀ l, (f ∘ₗ LinearMap.fst ℝ V3 Z) (a7 (cc i (sb' s)) (ee i) a l) = sb' s := by
      intro l
      obtain ⟨q, q1, q2⟩ := a7f (cc i (sb' s)) (ee i) a l
      show f (a7 (cc i (sb' s)) (ee i) a l).1 = _
      rw [q2, f2]
    have t0 := et0 l
    have t1 := et1 l
    have f3' : (f ∘ₗ LinearMap.fst ℝ V3 Z) (oo (et l), 0) = et l := f3 _
    cases s
    · refine ⟨f ∘ₗ LinearMap.fst ℝ V3 Z, 0, map_zero _, fun q => ⟨w f _ f1 q, ?_⟩,
        fun q => ⟨map_zero _, ?_⟩⟩
      · exact (f2' q).trans_lt (by simp [sb'])
      · exact t0.trans_eq f3'.symm
    · refine Sq.s ⟨f ∘ₗ LinearMap.fst ℝ V3 Z, 1 / 2, map_zero _, fun q => ⟨map_zero _, ?_⟩,
        fun q => ⟨w f _ f1 q, ?_⟩⟩
      · exact f3'.trans_lt (by linarith)
      · exact lt_of_lt_of_eq (by simp [sb']; norm_num) (f2' q).symm
  rcases i with ⟨i, s⟩ | l <;> rcases j with ⟨j, s'⟩ | l'
  · have m : i ≠ j ∨ sb' s ≠ sb' s' := by
      by_contra c
      push Not at c
      exact h (by rw [c.1, sbi c.2])
    obtain ⟨f, r, f1, f2, ⟨f3, f4⟩ | ⟨f3, f4⟩⟩ := sb (sbp s) (sbp s') i j m
    · exact p _ _ _ _ f r f1 f2 f3 f4
    · exact (p _ _ _ _ f r f2 f1 f3 f4).s
  · exact z i s l'
  · exact (z j s' l).s
  · have m : et l ≠ et l' := fun c => h (by rw [Fin.ext (eti c)])
    have v : ∀ l l' : Fin n, et l < et l' →
        Sq (A7 n a) (B7 (R := R) n Z) 0 (Sum.inr l) (Sum.inr l') := by
      intro l l' c
      refine ⟨dd 1 0 0 ∘ₗ LinearMap.fst ℝ V3 Z, (et l + et l') / 2, map_zero _,
        fun q => ⟨map_zero _, ?_⟩, fun q => ⟨map_zero _, ?_⟩⟩
      · show 1 * et l + 0 * et l + 0 * et l < _
        linarith
      · show _ < 1 * et l' + 0 * et l' + 0 * et l'
        linarith
    rcases lt_or_gt_of_ne m with c | c
    · exact v _ _ c
    · exact (v _ _ c).s

theorem y7 (n : ℕ) (a : R → Z) (ha : ∀ z, ∃ y : R → ℝ, ∑ l, y l • a l = z) (i j : K7 n)
    (l : L7 n R i) (h : i ≠ j) (o : ∃ l', l' ≠ l) : ∃ c, c ≠ j ∧ c ≠ i ∧
      Ob (L7 n R) (A7 n a) (B7 n Z) i l j c := by
  rcases i with ⟨i, s⟩ | q
  · obtain ⟨t, t0, e⟩ := b7t (Z := Z) (uu i (sb' s)) l
    have e' : B7 n Z (Sum.inl (i, s)) l = (t • uu i (sb' s), 0) := e
    rcases j with ⟨j, s'⟩ | q
    · have m : i ≠ j ∨ sb' s ≠ sb' s' := by
        by_contra c
        push Not at c
        exact h (by rw [c.1, sbi c.2])
      obtain ⟨b, y, y1, y2, y3, ⟨r, p, q, r0, E⟩, T⟩ := pl (sba s) (sba s') m t0
      obtain ⟨s2, rfl⟩ := sbe y1
      refine ⟨Sum.inl (b, s2), ?_, ?_, ⟨r, (cc j (sb' s'), 0), (cc b (sb' s2), 0),
        (p • uu j (sb' s'), 0), (q • uu b (sb' s2), 0), r0, c7' _ _ _ _, c7' _ _ _ _, n7 _ _ _ _ _,
        n7 _ _ _ _ _, ?_⟩, ?_⟩
      · intro c
        cases c
        simp at y3
      · intro c
        cases c
        simp at y2
      · rw [e']
        exact Prod.ext E (by simp)
      · rintro ⟨v, z⟩
        obtain ⟨B, P, Q, F⟩ := T v
        obtain ⟨y, rfl⟩ := ha z
        refine ⟨B, (P • uu j (sb' s'), 0), ((0 : ℝ) • ee j, ∑ l, y l • a l),
          (Q • uu b (sb' s2), 0), 0, n7 _ _ _ _ _, m7 _ _ _ _ _ _, n7 _ _ _ _ _, ms0 _ _, ?_⟩
        rw [e', F]
        exact Prod.ext (by simp) (by simp)
    · obtain ⟨y, y1, ⟨r, p, g, r0, p0, E⟩, T⟩ := qs (sbp s) t0 (et0 q) (et1 q) i
      obtain ⟨s2, rfl⟩ := sbe y1
      refine ⟨Sum.inl (i + 2, s2), by simp, ?_, ⟨r, (oo (et q), 0),
        (cc (i + 2) (sb' s2) + p • ee (i + 2), 0), 0, (g • uu (i + 2) (sb' s2), 0), r0, ?_,
        c7 _ _ _ _ p0, ns0 _ _, n7 _ _ _ _ _, ?_⟩, ?_⟩
      · intro c
        have : i + 2 = i := congrArg Prod.fst (Sum.inl_injective c)
        simp at this
      · refine ⟨fun _ => 1, fun _ => one_pos, ?_, ?_, ?_⟩
        · exact Fintype.sum_unique (ι := Unit) (fun _ => (1 : ℝ))
        · exact (Fintype.sum_unique (ι := Unit) (fun _ => (1 : ℝ) • (0 : V3 × Z))).trans (by simp)
        · exact (Fintype.sum_unique (ι := Unit)
            (fun _ => (1 : ℝ) • ((oo (et q), 0) : V3 × Z))).trans (by simp)
      · rw [e', add_zero]
        exact Prod.ext E (by simp)
      · rintro ⟨v, z⟩
        obtain ⟨B, P, Q, F⟩ := T v
        obtain ⟨y, rfl⟩ := ha z
        refine ⟨B, 0, 0, (P • uu (i + 2) (sb' s2), 0), (Q • ee (i + 2), ∑ l, y l • a l),
          ns0 _ _, ms0 _ _, n7 _ _ _ _ _, m7 _ _ _ _ _ _, ?_⟩
        rw [e', F]
        exact Prod.ext (by simp) (by simp)
  · obtain ⟨l', m⟩ := o
    exact absurd (Subsingleton.elim (α := Unit) l' l) m

end

end PG.Gc
