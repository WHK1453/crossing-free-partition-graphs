import PartitionGraphs.Com

namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

theorem sm {I : Type*} (s : Finset I) (a b : I → ℝ) (h : ∀ i ∈ s, 0 < a i) (z : Finset ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ∉ z ∧ ∀ i ∈ s, 0 < a i + t * b i := by
  classical
  have q : ∃ u : ℝ, 0 < u ∧ ∀ t, 0 < t → t < u → ∀ i ∈ s, 0 < a i + t * b i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun t _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert j s _ ih =>
      obtain ⟨u, u0, k⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      have aj := h j (Finset.mem_insert_self j s)
      have p : 0 < 1 + |b j| := by
        have := abs_nonneg (b j)
        linarith
      refine ⟨min u (a j / (1 + |b j|)), lt_min u0 (div_pos aj p), fun t t0 t1 i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with g | g
      · rw [g]
        have v : t * (1 + |b j|) < a j := (lt_div_iff₀ p).1 (t1.trans_le (min_le_right _ _))
        have w : -(t * |b j|) ≤ t * b j := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le (b j)) t0.le
          linarith
        have r : t * (1 + |b j|) = t + t * |b j| := by ring
        linarith
      · exact k t t0 (t1.trans_le (min_le_left _ _)) i g
  obtain ⟨u, u0, k⟩ := q
  obtain ⟨t, ht, tz⟩ := ((Set.Ioo_infinite u0).sdiff z.finite_toSet).nonempty
  exact ⟨t, ht.1, fun g => tz (Finset.mem_coe.2 g), k t ht.1 ht.2⟩

section A

variable {V W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℝ W]

def An (M : Fin 4 → Fin 4 → W) : Prop := ∀ i j, i ≠ j → M j i = -M i j

def Re (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (M : Fin 4 → Fin 4 → W) (c : V → Fin 4) : Prop :=
  ∀ x ∈ S, ∀ j, j ≠ c x → 0 < e (M (c x) j) x

def Sj (S : Finset V) (c : V → Fin 4) : Prop := ∀ i, ∃ x ∈ S, c x = i

def Ok (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (c : V → Fin 4) : Prop :=
  Sj S c ∧ ∃ M, An M ∧ Re e S M c

inductive Pt (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) : ℕ → (V → Fin 4) → (V → Fin 4) → Prop
  | z {c} : Ok e S c → Pt e S 0 c c
  | s {n c c' x j} : Ok e S c → x ∈ S → Pt e S n (Function.update c x j) c' → Pt e S (n + 1) c c'

def H1 (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ H : W, e H x ≠ 0 ∧ e H y = 0

def F1 (S : Finset V) (c : V → Fin 4) : Prop := ∃ x ∈ S, ∀ y ∈ S, c y = c x → y = x

def F2 (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (c : V → Fin 4) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ f : W, ∀ x ∈ S, (c x = i → 0 < e f x) ∧
    (c x = j → e f x < 0) ∧ (c x = k → e f x < 0)

def F3 (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (c : V → Fin 4) : Prop :=
  ∃ a : Fin 4 → W, ∀ x ∈ S, ∀ j, j ≠ c x → e (a j) x < e (a (c x)) x

def Gl (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (n : ℕ) (c : V → Fin 4) : Prop :=
  ∃ m ≤ n, ∃ c', Pt e S m c c' ∧ (F1 S c' ∨ F2 e S c' ∨ F3 e S c')

variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V}

theorem Pt.a {n : ℕ} {c c' : V → Fin 4} (h : Pt e S n c c') : Ok e S c := by
  cases h with
  | z h => exact h
  | s h _ _ => exact h

theorem Pt.b {n : ℕ} {c c' : V → Fin 4} (h : Pt e S n c c') : Ok e S c' := by
  induction h with
  | z h => exact h
  | s _ _ _ ih => exact ih

theorem Pt.t {m n : ℕ} {c c' d : V → Fin 4} (h : Pt e S m c c') (h' : Pt e S n c' d) :
    Pt e S (m + n) c d := by
  induction h with
  | z _ => rw [Nat.zero_add]; exact h'
  | s a b _ ih =>
    rw [Nat.add_right_comm]
    exact Pt.s a b (ih h')

theorem Gl.t {m n : ℕ} {c c' : V → Fin 4} (h : Pt e S m c c') (g : Gl e S n c') :
    Gl e S (m + n) c := by
  obtain ⟨k, l, d, p, f⟩ := g
  exact ⟨m + k, by omega, d, h.t p, f⟩

theorem Gl.w {m n : ℕ} {c : V → Fin 4} (g : Gl e S m c) (h : m ≤ n) : Gl e S n c := by
  obtain ⟨k, l, d, p, f⟩ := g
  exact ⟨k, l.trans h, d, p, f⟩

def up (M : Fin 4 → Fin 4 → W) (i j : Fin 4) (G : W) : Fin 4 → Fin 4 → W := fun a b =>
  if a = i ∧ b = j then G else if a = j ∧ b = i then -G else M a b

theorem up1 (M : Fin 4 → Fin 4 → W) (i j : Fin 4) (G : W) : up M i j G i j = G := by simp [up]

theorem up2 (M : Fin 4 → Fin 4 → W) {i j : Fin 4} (G : W) (n : i ≠ j) :
    up M i j G j i = -G := by simp [up, n, n.symm]

theorem up3 (M : Fin 4 → Fin 4 → W) {i j a b : Fin 4} (G : W) (h : ¬(a = i ∧ b = j))
    (h' : ¬(a = j ∧ b = i)) : up M i j G a b = M a b := by simp only [up, ite_eq_right h, ite_eq_right h']

theorem upu (M : Fin 4 → Fin 4 → W) (i j : Fin 4) (F G : W) :
    up (up M i j F) i j G = up M i j G := by
  funext a b
  simp only [up]
  split_ifs <;> rfl

theorem ups (M : Fin 4 → Fin 4 → W) {i j : Fin 4} (G : W) (n : i ≠ j) :
    up M j i (-G) = up M i j G := by
  funext a b
  simp only [up]
  split_ifs with h1 h2 h2
  · exact absurd (h1.1.symm.trans h2.1) n.symm
  · rfl
  · exact neg_neg G
  · rfl

theorem upa {M : Fin 4 → Fin 4 → W} (h : An M) {i j : Fin 4} (G : W) (n : i ≠ j) :
    An (up M i j G) := by
  intro a b k
  by_cases p : a = i ∧ b = j
  · rw [p.1, p.2, up1, up2 _ _ n]
  · by_cases q : a = j ∧ b = i
    · rw [q.1, q.2, up1, up2 _ _ n, neg_neg]
    · rw [up3 _ _ p q, up3 _ _ (fun r => q ⟨r.2, r.1⟩) (fun r => p ⟨r.2, r.1⟩)]
      exact h a b k

theorem upm {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (T : Z →ₗ[ℝ] W) (M : Fin 4 → Fin 4 → Z)
    (i j : Fin 4) (G : Z) :
    (fun a b => T (up M i j G a b)) = up (fun a b => T (M a b)) i j (T G) := by
  funext a b
  simp only [up]
  split_ifs
  · rfl
  · exact map_neg T G
  · rfl

theorem ngx (F : W) (x : V) : e (-F) x = -e F x := by rw [map_neg, Pi.neg_apply]

theorem adx (F G : W) (x : V) : e (F + G) x = e F x + e G x := by rw [map_add, Pi.add_apply]

theorem smx (t : ℝ) (F : W) (x : V) : e (t • F) x = t * e F x := by
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

theorem Re.n {M : Fin 4 → Fin 4 → W} {c : V → Fin 4} (h : Re e S M c) (a : An M) {x : V}
    (hx : x ∈ S) {j : Fin 4} (n : j ≠ c x) : e (M j (c x)) x < 0 := by
  rw [a _ _ n.symm, ngx]
  have := h x hx j n
  linarith

theorem st {M : Fin 4 → Fin 4 → W} {c : V → Fin 4} (h : Re e S M c) {i j : Fin 4} (n : i ≠ j)
    {F : W} {x : V} (hc : c x = i) (a : ∀ y ∈ S, y ≠ x → c y = i → 0 < e F y)
    (b : ∀ y ∈ S, c y = j → e F y < 0) (f : e F x < 0)
    (k : ∀ l, l ≠ i → l ≠ j → 0 < e (M j l) x) :
    Re e S (up M i j F) (Function.update c x j) := by
  intro y hy l hl
  by_cases q : y = x
  · subst q
    rw [Function.update_self] at hl ⊢
    by_cases r : l = i
    · rw [r, up2 _ _ n, ngx]
      linarith
    · rw [up3 _ _ (fun s => n s.1.symm) fun s => r s.2]
      exact k l r hl
  · rw [Function.update_of_ne q] at hl ⊢
    by_cases r : c y = i ∧ l = j
    · rw [r.1, r.2, up1]
      exact a y hy q r.1
    · by_cases r' : c y = j ∧ l = i
      · rw [r'.1, r'.2, up2 _ _ n, ngx]
        have := b y hy r'.1
        linarith
      · rw [up3 _ _ r r']
        exact h y hy l hl

theorem pk (h1 : H1 e S) {s : V → ℝ} {T : Finset V} (ts : T ⊆ S) {F G : W}
    (a : ∀ x ∈ T, 0 < s x * e F x) (b : ∀ x ∈ T, e G x ≠ 0)
    (n : ∃ x ∈ T, s x * e G x < 0) : ∃ x ∈ T, s x * e G x < 0 ∧
      ∃ F' : W, s x * e F' x < 0 ∧ ∀ y ∈ T, y ≠ x → 0 < s y * e F' y := by
  have s0 : ∀ x ∈ T, s x ≠ 0 := fun x hx q => by
    have := a x hx
    rw [q, zero_mul] at this
    exact lt_irrefl _ this
  obtain ⟨H, hH⟩ : ∃ H : W, ∀ i : {i : T × T // i.1 ≠ i.2},
      e H i.1.1 * e G i.1.2 - e H i.1.2 * e G i.1.1 ≠ 0 := by
    have := Module.Dual.exists_forall_ne_zero_of_forall_exists (K := ℝ) (M := W)
      (fun i : {i : T × T // i.1 ≠ i.2} =>
        (e G i.1.2) • ((LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) (i.1.1 : V)).comp e) -
        (e G i.1.1) • ((LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) (i.1.2 : V)).comp e)) (by
      rintro ⟨⟨y, z⟩, q⟩
      obtain ⟨H, u, v⟩ := h1 y (ts y.2) z (ts z.2) fun r => q (Subtype.ext r)
      refine ⟨H, ?_⟩
      show e G z * e H y - e G y * e H z ≠ 0
      rw [v, mul_zero, sub_zero]
      exact mul_ne_zero (b z z.2) u)
    obtain ⟨H, k⟩ := this
    refine ⟨H, fun i q => k i ?_⟩
    show e G i.1.2 * e H i.1.1 - e G i.1.1 * e H i.1.2 = 0
    linarith
  obtain ⟨t, t0, tz, tp⟩ := sm T (fun x => s x * e F x) (fun x => s x * e H x) a
    ((T ×ˢ T).image fun i => -(e F i.1 * e G i.2 - e F i.2 * e G i.1) /
      (e H i.1 * e G i.2 - e H i.2 * e G i.1))
  obtain ⟨K, hK⟩ : ∃ K : W, K = F + t • H := ⟨_, rfl⟩
  have kx : ∀ x, e K x = e F x + t * e H x := fun x => by rw [hK, adx, smx]
  have a' : ∀ x ∈ T, 0 < s x * e K x := fun x hx => by
    have := tp x hx
    rw [kx]
    linarith
  have d : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → e K y * e G z - e K z * e G y ≠ 0 := by
    intro y hy z hz q r
    apply tz
    refine Finset.mem_image.2 ⟨(y, z), Finset.mem_product.2 ⟨hy, hz⟩, ?_⟩
    have g := hH ⟨(⟨y, hy⟩, ⟨z, hz⟩), fun p => q (congrArg Subtype.val p)⟩
    show -(e F y * e G z - e F z * e G y) / (e H y * e G z - e H z * e G y) = t
    rw [div_eq_iff g]
    rw [kx, kx] at r
    linarith
  obtain ⟨x, hx, mx⟩ := Finset.exists_min_image (T.filter fun x => s x * e G x < 0)
    (fun x => s x * e K x / (-(s x * e G x))) (by
      obtain ⟨x, hx, g⟩ := n
      exact ⟨x, Finset.mem_filter.2 ⟨hx, g⟩⟩)
  obtain ⟨xT, xn⟩ := Finset.mem_filter.1 hx
  obtain ⟨r, hr⟩ : ∃ r, r = s x * e K x / (-(s x * e G x)) := ⟨_, rfl⟩
  have xn' : 0 < -(s x * e G x) := by linarith
  have r0 : 0 < r := by
    rw [hr]
    exact div_pos (a' x xT) xn'
  have rx : s x * e K x + r * (s x * e G x) = 0 := by
    have : r * (-(s x * e G x)) = s x * e K x := by
      rw [hr]
      exact div_mul_cancel₀ _ xn'.ne'
    linarith
  have rx' : e K x + r * e G x = 0 := by
    apply mul_left_cancel₀ (s0 x xT)
    rw [mul_zero, ← rx]
    ring
  have ry : ∀ y ∈ T.erase x, 0 < s y * e K y + r * (s y * e G y) := by
    intro y hy
    obtain ⟨yx, yT⟩ := Finset.mem_erase.1 hy
    have g := mul_ne_zero (s0 y yT) (b y yT)
    rcases lt_or_gt_of_ne g with g | g
    · have m := mx y (Finset.mem_filter.2 ⟨yT, g⟩)
      have g' : 0 < -(s y * e G y) := by linarith
      have m' : r ≤ s y * e K y / (-(s y * e G y)) := by rw [hr]; exact m
      rw [le_div_iff₀ g'] at m'
      refine lt_of_le_of_ne (by linarith) fun q => ?_
      have q' : e K y + r * e G y = 0 := by
        apply mul_left_cancel₀ (s0 y yT)
        rw [mul_zero, q]
        ring
      apply d y yT x xT yx
      have w1 : e K y = -(r * e G y) := by linarith
      have w2 : e K x = -(r * e G x) := by linarith
      rw [w1, w2]
      ring
    · have := a' y yT
      have := mul_pos r0 g
      linarith
  obtain ⟨u, u0, _, up⟩ := sm (T.erase x) _ (fun y => s y * e G y) ry ∅
  refine ⟨x, xT, xn, K + (r + u) • G, ?_, fun y hy q => ?_⟩
  · rw [adx, smx]
    have w : s x * (e K x + (r + u) * e G x) =
        (s x * e K x + r * (s x * e G x)) + u * (s x * e G x) := by ring
    rw [w, rx, zero_add]
    exact mul_neg_of_pos_of_neg u0 xn
  · rw [adx, smx]
    have := up y (Finset.mem_erase.2 ⟨q, hy⟩)
    have w : s y * (e K y + (r + u) * e G y) =
        (s y * e K y + r * (s y * e G y)) + u * (s y * e G y) := by ring
    rw [w]
    exact this

end A

end

end PG.Fa
