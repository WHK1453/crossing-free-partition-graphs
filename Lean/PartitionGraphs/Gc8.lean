import PartitionGraphs.Gc7

namespace PG.Gc

noncomputable section

abbrev Zz (q p : ℕ) := (Fin q → ℝ) × (Fin p → ℝ)

def av (q p : ℕ) (c : ℝ) (r : ℕ) (l : Fin r) : Zz q p :=
  (fun n => if n.1 = l.1 then c else 0, fun n => if n.1 = l.1 then 1 else 0)

theorem fs (Y : ℕ → ℝ) (c : ℝ) (r n : ℕ) :
    ∑ l : Fin r, Y l.1 * (if n = l.1 then c else 0) = if n < r then Y n * c else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro l _ g
      have : n ≠ l.1 := fun e => g (Fin.ext e.symm)
      simp [this]
    · intro g
      exact absurd (Finset.mem_univ _) g
  · refine Finset.sum_eq_zero fun l _ => ?_
    have : n ≠ l.1 := fun e => h (by rw [e]; exact l.2)
    simp [this]

theorem wf {q p r r' : ℕ} {c c' : ℝ} (hp : p ≤ q) (h : c = 0 ∧ r = p ∨ r = q)
    (h' : c' = 0 ∧ r' = p ∨ r' = q) (n : c ≠ c') (z : Zz q p) :
    ∃ (y : Fin r → ℝ) (y' : Fin r' → ℝ),
      ∑ l, y l • av q p c r l + ∑ l, y' l • av q p c' r' l = z := by
  let U : ℕ → ℝ := fun t => if h : t < q then z.1 ⟨t, h⟩ else 0
  let W : ℕ → ℝ := fun t => if h : t < p then z.2 ⟨t, h⟩ else 0
  have d : c' - c ≠ 0 := sub_ne_zero.2 n.symm
  refine ⟨fun l => (W l.1 * c' - U l.1) / (c' - c), fun l => (U l.1 - c * W l.1) / (c' - c), ?_⟩
  refine Prod.ext ?_ ?_
  · ext t
    have u : z.1 t = U t.1 := by simp [U]
    simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, av]
    rw [fs (fun l => (W l * c' - U l) / (c' - c)), fs (fun l => (U l - c * W l) / (c' - c)), u]
    have k : (if t.1 < r then (W t.1 * c' - U t.1) / (c' - c) * c else 0) =
        (W t.1 * c' - U t.1) / (c' - c) * c := by
      rcases h with ⟨h, _⟩ | h
      · simp [h]
      · rw [h, ite_eq_left t.2]
    have k' : (if t.1 < r' then (U t.1 - c * W t.1) / (c' - c) * c' else 0) =
        (U t.1 - c * W t.1) / (c' - c) * c' := by
      rcases h' with ⟨h, _⟩ | h
      · simp [h]
      · rw [h, ite_eq_left t.2]
    rw [k, k']
    field_simp
    ring
  · ext t
    have u : z.2 t = W t.1 := by simp [W]
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, av]
    rw [fs (fun l => (W l * c' - U l) / (c' - c)), fs (fun l => (U l - c * W l) / (c' - c)), u]
    have t1 := t.2
    have k : t.1 < r := by omega
    have k' : t.1 < r' := by omega
    rw [ite_eq_left k, ite_eq_left k']
    field_simp
    ring

def Ax {n : ℕ} : K7 n → Fin 3
  | .inl (i, _) => i
  | .inr _ => 0

def Xx {n : ℕ} : K7 n → ℝ
  | .inl (_, s) => sb' s
  | .inr l => l.1 + 2

theorem xx1 {n : ℕ} (i : K7 n) : 1 ≤ |Xx i| := by
  rcases i with ⟨i, s⟩ | l
  · exact sba s
  · have : (0 : ℝ) ≤ l.1 := Nat.cast_nonneg _
    show 1 ≤ |(l.1 : ℝ) + 2|
    rw [abs_of_pos (by linarith)]
    linarith

theorem xxi {n : ℕ} {i j : K7 n} (h : i ≠ j) : Ax i ≠ Ax j ∨ Xx i ≠ Xx j := by
  by_contra c
  push Not at c
  apply h
  obtain ⟨c1, c2⟩ := c
  have k : ∀ (s : Bool) (l : Fin n), sb' s ≠ (l.1 : ℝ) + 2 := by
    intro s l e
    have : (0 : ℝ) ≤ l.1 := Nat.cast_nonneg _
    rcases sbp s with g | g <;> rw [g] at e <;> linarith
  rcases i with ⟨i, s⟩ | l <;> rcases j with ⟨j, s'⟩ | l'
  · rw [show i = j from c1, sbi (show sb' s = sb' s' from c2)]
  · exact absurd c2 (k s l')
  · exact absurd c2.symm (k s' l)
  · have : (l.1 : ℝ) + 2 = l'.1 + 2 := c2
    rw [Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel this))]

variable {n q p : ℕ}

def A6 (q p : ℕ) (c : K7 n → ℝ) (r : K7 n → ℕ) (i : K7 n) :
    Option (Option (Fin (r i))) → V3 × Zz q p :=
  a6 (cc (Ax i) (Xx i)) (av q p (c i) (r i))

def B6 (q p : ℕ) (r : K7 n → ℕ) (i : K7 n) : Option (Option (Fin (r i))) → V3 × Zz q p :=
  b6 (uu (Ax i) (Xx i))

theorem b6t {Z : Type*} {R : Type} [AddCommGroup Z] [Module ℝ Z] (u : V3) (l : Option (Option R)) :
    ∃ t : ℝ, t ≠ 0 ∧ b6 (Z := Z) u l = (t • u, 0) := by
  rcases l with _ | o
  · exact ⟨1, one_ne_zero, by simp [b6]⟩
  · exact ⟨-1, by norm_num, by simp [b6]⟩

theorem x6 (c : K7 n → ℝ) (r : K7 n → ℕ) (z : Zz q p) (i j : K7 n) (h : i ≠ j) :
    Sq (A6 q p c r) (B6 q p r) (0, z) i j := by
  have g : ∀ i j : K7 n, ∀ f : V3 →ₗ[ℝ] ℝ, f (uu (Ax i) (Xx i)) = 0 → f (uu (Ax j) (Xx j)) = 0 →
      f (cc (Ax i) (Xx i)) < f (cc (Ax j) (Xx j)) → Sq (A6 q p c r) (B6 q p r) (0, z) i j := by
    intro i j f f1 f2 f3
    have w : ∀ i, f (uu (Ax i) (Xx i)) = 0 → ∀ l,
        (f ∘ₗ LinearMap.fst ℝ V3 (Zz q p)) (B6 q p r i l) = 0 := by
      intro i h l
      obtain ⟨t, _, e⟩ := b6t (Z := Zz q p) (uu (Ax i) (Xx i)) l
      have e' : B6 q p r i l = (t • uu (Ax i) (Xx i), 0) := e
      rw [e']
      simp [h]
    have v : ∀ i, ∀ l, (f ∘ₗ LinearMap.fst ℝ V3 (Zz q p)) (A6 q p c r i l) =
        f (cc (Ax i) (Xx i)) := by
      rintro i (_ | l) <;> rfl
    refine ⟨f ∘ₗ LinearMap.fst ℝ V3 (Zz q p),
      (f (cc (Ax i) (Xx i)) + f (cc (Ax j) (Xx j))) / 2, map_zero f, fun l => ⟨w i f1 l, ?_⟩,
      fun l => ⟨w j f2 l, ?_⟩⟩
    · rw [v]
      linarith
    · rw [v]
      linarith
  obtain ⟨f, f1, f2, f3⟩ := sl (xx1 i) (xx1 j) (Ax i) (Ax j) (xxi h)
  rcases lt_or_gt_of_ne f3 with k | k
  · exact g i j f f1 f2 k
  · exact (g j i f f2 f1 k).s

theorem y6 (hp : p ≤ q) (c : K7 n → ℝ) (r : K7 n → ℕ) (hc : Function.Injective c)
    (hr : ∀ i, c i = 0 ∧ r i = p ∨ r i = q) (i j : K7 n) (l : Option (Option (Fin (r i))))
    (h : i ≠ j) : ∃ k, k ≠ j ∧ k ≠ i ∧
      Ob (fun i => Option (Option (Fin (r i)))) (A6 q p c r) (B6 q p r) i l j k := by
  obtain ⟨t, t0, e⟩ := b6t (Z := Zz q p) (uu (Ax i) (Xx i)) l
  have e' : B6 q p r i l = (t • uu (Ax i) (Xx i), 0) := e
  obtain ⟨b, y, y1, y2, y3, ⟨r1, p1, q1, r0, E⟩, T⟩ := pl (xx1 i) (xx1 j) (xxi h) t0
  obtain ⟨s, rfl⟩ := sbe y1
  have n1 : (Sum.inl (b, s) : K7 n) ≠ j := by
    rintro rfl
    exact y3.elim (fun z => z rfl) fun z => z rfl
  have n2 : (Sum.inl (b, s) : K7 n) ≠ i := by
    rintro rfl
    exact y2.elim (fun z => z rfl) fun z => z rfl
  refine ⟨Sum.inl (b, s), n1, n2, ⟨r1, (cc (Ax j) (Xx j), 0), (cc b (sb' s), 0),
    (p1 • uu (Ax j) (Xx j), 0), (q1 • uu b (sb' s), 0), r0, c6 _ _ _, c6 _ _ _, n6 _ _ _ _,
    n6 _ _ _ _, ?_⟩, ?_⟩
  · rw [e']
    exact Prod.ext E (by simp)
  · rintro ⟨v, z⟩
    obtain ⟨B, P, Q, F⟩ := T v
    obtain ⟨y, y', rfl⟩ := wf hp (hr j) (hr (Sum.inl (b, s))) (fun z => n1 (hc z).symm) z
    refine ⟨B, (P • uu (Ax j) (Xx j), 0), (0, _), (Q • uu b (sb' s), 0), (0, _), n6 _ _ _ _,
      m6 _ _ _ y, n6 _ _ _ _, m6 _ _ _ y', ?_⟩
    rw [e', F]
    exact Prod.ext (by simp) (by simp)

def lf (d q p : ℕ) (h : d = 3 + (q + p)) : (V3 × Zz q p) ≃ₗ[ℝ] PG.E d :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, Module.finrank_prod]
    simp [h])

end

end PG.Gc

theorem PG.pc6 : PG.Pc6 := by
  classical
  intro d k hd hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨n, rfl⟩ : ∃ n, k = 6 + n := Nat.exists_eq_add_of_le hk
  obtain ⟨p, hp⟩ : ∃ p, p = (3 + m - 3) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (3 + m - 2) / 2 := ⟨_, rfl⟩
  have cF : Fintype.card (Gc.K7 n) = 6 + n := by simp
  let F := Fintype.equivFinOfCardEq cF
  let c : Gc.K7 n → ℝ := fun i => ((F i).1 : ℝ)
  let r : Gc.K7 n → ℕ := fun i => if (F i).1 = 0 then p else q
  have hc : Function.Injective c := fun i j h => F.injective (Fin.ext (Nat.cast_injective h))
  have hr : ∀ i, c i = 0 ∧ r i = p ∨ r i = q := by
    intro i
    by_cases h : (F i).1 = 0
    · exact Or.inl ⟨by simp only [c, h, Nat.cast_zero], ite_eq_left h⟩
    · exact Or.inr (ite_eq_right h)
  obtain ⟨x, h, g⟩ := Gc.as (Λ := fun i => Option (Option (Fin (r i))))
    (Gc.x6 (q := q) (p := p) c r (fun _ => 1, fun _ => 1))
    (fun i j l h _ => Gc.y6 (by omega) c r hc hr i j l h)
  have cE : Fintype.card (Σ i, Option (Option (Fin (r i)))) =
      2 * (6 + n) + (3 + m - 3) / 2 + (6 + n - 1) * ((3 + m - 2) / 2) := by
    rw [Fintype.card_sigma, ← hp, ← hq]
    simp only [Fintype.card_option, Fintype.card_fin, r]
    rw [Equiv.sum_comp F fun i : Fin (6 + n) => (if i.1 = 0 then p else q) + 1 + 1]
    have a : 6 + n = (5 + n) + 1 := by omega
    rw [a, Fin.sum_univ_succ]
    simp
    ring
  let E := Fintype.equivFinOfCardEq cE
  refine ⟨_, _, Gc.tr h E F (Gc.lf _ q p (by omega)), fun h4 =>
    Gc.tl g ?_ E F (Gc.lf _ q p (by omega))⟩
  intro z
  have z1 := congrFun (congrArg (fun v => v.2.1) z) ⟨0, by omega⟩
  simp at z1
