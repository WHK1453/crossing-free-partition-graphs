import PartitionGraphs.Re7

namespace PG.Re

noncomputable section

open Finset

def g (t : ℕ) : E 3 := Pi.single 0 (t : ℝ)

theorem g0 (t : ℕ) : g t 0 = t := by simp [g]

theorem gi : Function.Injective g := fun a b e => by
  have := congrFun e 0
  rw [g0, g0] at this
  exact_mod_cast this

def Sn (n : ℕ) : Finset (E 3) := (range n).image g

def ga (P : Finset (Finset ℕ)) : Finset (Finset (E 3)) := P.image fun A => A.image g

theorem gai : Function.Injective fun A : Finset ℕ => A.image g := image_injective gi

theorem se_s {A B : Finset ℕ} (b : B.Nonempty) (h : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    Sp (A.image g) (B.image g) := by
  refine ⟨LinearMap.proj 0, mi B - 1 / 2, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    have : t + 1 ≤ mi B := h t ht _ (mi_m b)
    have : (t : ℝ) + 1 ≤ mi B := by exact_mod_cast this
    rw [LinearMap.proj_apply, g0]
    linarith
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    have : (mi B : ℝ) ≤ t := by exact_mod_cast mi_l ht
    rw [LinearMap.proj_apply, g0]
    linarith

theorem s_se {A B : Finset ℕ} (h : Sp (A.image g) (B.image g)) : Se A B := by
  obtain ⟨f, r, h1, h2⟩ := h
  have e : ∀ t : ℕ, f (g t) = t * f (Pi.single 0 1) := by
    intro t
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext i
    simp [g, Pi.single_apply]
  have k : ∀ a ∈ A, ∀ b ∈ B, (a : ℝ) * f (Pi.single 0 1) < b * f (Pi.single 0 1) := by
    intro a ha b hb
    rw [← e, ← e]
    exact (h1 _ (mem_image_of_mem g ha)).trans (h2 _ (mem_image_of_mem g hb))
  rcases le_or_gt 0 (f (Pi.single 0 1)) with c | c
  · exact Or.inl fun a ha b hb => by exact_mod_cast lt_of_mul_lt_mul_right (k a ha b hb) c
  · refine Or.inr fun a ha b hb => ?_
    have := k a ha b hb
    exact_mod_cast (mul_lt_mul_right_of_neg c).1 this

theorem iv_c {n : ℕ} {P : Finset (Finset ℕ)} (h : Iv 4 n P) : Cf (Sn n) 4 (ga P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨A, a, rfl⟩ := mem_image.1 hX
    exact (h.a A a).image _
  · intro X hX Y hY m
    obtain ⟨A, a, rfl⟩ := mem_image.1 hX
    obtain ⟨B, b, rfl⟩ := mem_image.1 hY
    rcases h.b A a B b fun e => m (by rw [e]) with q | q
    · exact (se_s (h.a B b) q).dj
    · exact (se_s (h.a A a) fun x hx y hy => q y hy x hx).symm.dj
  · ext x
    simp only [mem_biUnion, ga, mem_image, Sn, mem_range, id]
    constructor
    · rintro ⟨_, ⟨A, a, rfl⟩, hx⟩
      obtain ⟨t, ht, e⟩ := mem_image.1 hx
      exact ⟨t, (h.c t).2 ⟨A, a, ht⟩, e⟩
    · rintro ⟨t, ht, e⟩
      obtain ⟨A, a, q⟩ := (h.c t).1 ht
      exact ⟨_, ⟨A, a, rfl⟩, mem_image.2 ⟨t, q, e⟩⟩
  · rw [ga, card_image_of_injective _ gai, h.d]

theorem c_iv {n : ℕ} {P : Finset (Finset (E 3))} (h : Cf (Sn n) 4 P) :
    ∃ Q, Iv 4 n Q ∧ P = ga Q := by
  classical
  have k : ∀ A ∈ P, ∃ B : Finset ℕ, B.image g = A := by
    intro A a
    refine ⟨(range n).filter fun t => g t ∈ A, ?_⟩
    ext x
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨t, ⟨_, h⟩, rfl⟩
      exact h
    · intro hx
      obtain ⟨t, ht, rfl⟩ := mem_image.1 (cf_s h a hx)
      exact ⟨t, ⟨ht, hx⟩, rfl⟩
  have e : P = ga (P.preimage (fun A => A.image g) gai.injOn) := by
    rw [ga, image_preimage]
    ext A
    simp only [mem_filter, Set.mem_range]
    exact ⟨fun a => ⟨a, k A a⟩, fun a => a.1⟩
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, e⟩
  · intro A a
    exact image_nonempty.1 (h.a _ (mem_preimage.1 a))
  · intro A a B b m
    exact s_se (cf_p h (mem_preimage.1 a) (mem_preimage.1 b) fun q => m (gai q))
  · intro t
    constructor
    · intro ht
      obtain ⟨A, a, q⟩ := cf_x h (mem_image_of_mem g (mem_range.2 ht) : g t ∈ Sn n)
      obtain ⟨B, rfl⟩ := k A a
      obtain ⟨s, hs, u⟩ := mem_image.1 q
      rw [gi u] at hs
      exact ⟨B, mem_preimage.2 a, hs⟩
    · rintro ⟨B, b, q⟩
      obtain ⟨s, hs, u⟩ := mem_image.1 (cf_s h (mem_preimage.1 b) (mem_image_of_mem g q))
      rw [← gi u]
      exact mem_range.1 hs
  · have := h.d
    rw [e, ga, card_image_of_injective _ gai] at this
    exact this

theorem mv_i {P Q : Finset (Finset ℕ)} (h : Mv P Q) : Mv (ga P) (ga Q) := by
  obtain ⟨R, A, B, x, a, b, rfl, rfl⟩ := h
  have k : ∀ C : Finset ℕ, x ∉ C → g x ∉ C.image g := fun C h m => by
    obtain ⟨y, hy, e⟩ := mem_image.1 m
    rw [gi e] at hy
    exact h hy
  refine ⟨ga R, A.image g, B.image g, g x, k A a, k B b, ?_, ?_⟩ <;> simp only [ga, image_insert]

theorem mv_o {P Q : Finset (Finset ℕ)} (h : Mv (ga P) (ga Q)) : Mv P Q := by
  classical
  obtain ⟨R, A, B, x, a, b, e1, e2⟩ := h
  have k : ∀ P : Finset (Finset ℕ), ∀ X ∈ ga P, ∃ Y : Finset ℕ, Y.image g = X := by
    intro P X hX
    obtain ⟨Y, _, e⟩ := mem_image.1 hX
    exact ⟨Y, e⟩
  obtain ⟨A, rfl⟩ := k Q A (by simp [e2])
  obtain ⟨B, rfl⟩ := k P B (by simp [e1])
  obtain ⟨C, c⟩ := k P (insert x (A.image g)) (by simp [e1])
  have hx : x ∈ C.image g := by
    rw [c]
    exact mem_insert_self _ _
  obtain ⟨t, _, rfl⟩ := mem_image.1 hx
  obtain ⟨T, rfl⟩ : ∃ T, R = ga T := by
    refine ⟨R.preimage (fun A => A.image g) gai.injOn, ?_⟩
    rw [ga, image_preimage]
    ext X
    simp only [mem_filter, Set.mem_range]
    exact ⟨fun h => ⟨h, k P X (by simp [e1, h])⟩, fun h => h.1⟩
  have gg : Function.Injective ga := image_injective gai
  refine ⟨T, A, B, t, fun h => a (mem_image_of_mem g h), fun h => b (mem_image_of_mem g h),
    gg ?_, gg ?_⟩
  · rw [e1]
    simp only [ga, image_insert]
  · rw [e2]
    simp only [ga, image_insert]

theorem wl {n : ℕ} {u v : Vx (Sn n) 4} (w : (G (Sn n) 4).Walk u v) : ∀ {P Q},
    Iv 4 n P → Iv 4 n Q → u.1 = ga P → v.1 = ga Q → ph P ≤ ph Q + w.length := by
  have gg : Function.Injective ga := image_injective gai
  induction w with
  | nil =>
    intro P Q _ _ a b
    rw [gg (a.symm.trans b)]
    exact Nat.le_add_right _ _
  | @cons u v z h w ih =>
    intro P Q p q a b
    obtain ⟨T, t, e⟩ := c_iv v.2
    have m : Mv u.1 v.1 := h.2
    rw [a, e] at m
    have h1 := lp p t (mv_o m)
    have h2 := ih t q e b
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem i1 {a b : ℕ} (h : a ≤ b) : insert b (Ico a b) = Ico a (b + 1) := by
  ext x
  simp only [mem_insert, mem_Ico]
  omega

theorem i2 {a b : ℕ} (h : a < b) : insert a (Ico (a + 1) b) = Ico a b := by
  ext x
  simp only [mem_insert, mem_Ico]
  omega

theorem rm {n : ℕ} {P Q : Finset (Finset ℕ)} (p : Iv 4 n P) (q : Iv 4 n Q) (m : Mv P Q) :
    Rl (Sn n) 4 1 (ga P) (ga Q) := rl_m (iv_c p) (iv_c q) (mv_i m)

theorem ra {n a b c : ℕ} (h0 : 0 < a) (h2 : b < c) (h3 : c < n) : ∀ i, a + i < b →
    Rl (Sn n) 4 i (ga (Pc n (a + i) b c)) (ga (Pc n a b c)) := by
  intro i
  induction i with
  | zero => exact fun h => rl_r 0 (iv_c (pcv h0 h h2 h3))
  | succ i ih =>
    intro h
    have t := (rm (pcv (by omega) h h2 h3) (pcv (by omega) (by omega) h2 h3)
      ⟨{Ico b c, Ico c n}, Ico 0 (a + i), Ico (a + i + 1) b, a + i, by simp, by simp, by
        rw [i1 (Nat.zero_le _)]
        rfl, by
        rw [i2 (by omega)]
        rfl⟩).t (ih (by omega))
    exact t.w (by omega)

theorem rb {n a b c : ℕ} (h0 : 0 < a) (h1 : a < b) (h3 : c < n) : ∀ i, b + i < c →
    Rl (Sn n) 4 i (ga (Pc n a (b + i) c)) (ga (Pc n a b c)) := by
  intro i
  induction i with
  | zero => exact fun h => rl_r 0 (iv_c (pcv h0 h1 h h3))
  | succ i ih =>
    intro h
    have t := (rm (pcv h0 (by omega) h h3) (pcv h0 (by omega) (by omega) h3)
      ⟨{Ico 0 a, Ico c n}, Ico a (b + i), Ico (b + i + 1) c, b + i, by simp, by simp, by
        rw [i1 (by omega)]
        ext X
        simp only [Pc, mem_insert, mem_singleton]
        tauto, by
        rw [i2 (by omega)]
        ext X
        simp only [Pc, mem_insert, mem_singleton]
        tauto⟩).t (ih (by omega))
    exact t.w (by omega)

theorem rc {n a b c : ℕ} (h0 : 0 < a) (h1 : a < b) (h2 : b < c) : ∀ i, c + i < n →
    Rl (Sn n) 4 i (ga (Pc n a b (c + i))) (ga (Pc n a b c)) := by
  intro i
  induction i with
  | zero => exact fun h => rl_r 0 (iv_c (pcv h0 h1 h2 h))
  | succ i ih =>
    intro h
    have t := (rm (pcv h0 h1 (by omega) h) (pcv h0 h1 (by omega) (by omega))
      ⟨{Ico 0 a, Ico a b}, Ico b (c + i), Ico (c + i + 1) n, c + i, by simp, by simp, by
        rw [i1 (by omega)]
        ext X
        simp only [Pc, mem_insert, mem_singleton]
        tauto, by
        rw [i2 (by omega)]
        ext X
        simp only [Pc, mem_insert, mem_singleton]
        tauto⟩).t (ih (by omega))
    exact t.w (by omega)

theorem ro {n a b c a' b' c' : ℕ} (h0 : 0 < a) (h1 : a < b) (h2 : b < c) (h0' : a ≤ a')
    (h1' : b ≤ b') (h2' : c ≤ c') (h3 : a' < b') (h4 : b' < c') (h5 : c' < n) :
    Rl (Sn n) 4 (a' + b' + c' - (a + b + c)) (ga (Pc n a' b' c')) (ga (Pc n a b c)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h0'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h2'
  exact (((ra h0 h4 h5 i h3).t (rb h0 h1 h5 j h4)).t (rc h0 h1 h2 l h5)).w (by omega)

theorem dm {n : ℕ} {P Q : Finset (Finset ℕ)} (p : Iv 4 n P) (q : Iv 4 n Q) :
    Rl (Sn n) 4 (3 * (n - 4)) (ga P) (ga Q) := by
  obtain ⟨a, b, c, h0, h1, h2, h3, rfl⟩ := p.s
  obtain ⟨a', b', c', h0', h1', h2', h3', rfl⟩ := q.s
  by_cases h : a + b + c + (a' + b' + c') ≤ 3 * n
  · have u := ro (n := n) (a := 1) (b := 2) (c := 3) (a' := a) (b' := b) (c' := c)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
    have v := ro (n := n) (a := 1) (b := 2) (c := 3) (a' := a') (b' := b') (c' := c')
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1' h2' h3'
    exact (u.t v.s).w (by omega)
  · have u := ro (n := n) (a' := n - 3) (b' := n - 2) (c' := n - 1) h0 h1 h2
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have v := ro (n := n) (a' := n - 3) (b' := n - 2) (c' := n - 1) h0' h1' h2'
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact (u.s.t v).w (by omega)

theorem e1 (n : ℕ) (h : 4 ≤ n) :
    ∃ S : Finset (Fin 3 → ℝ), S.card = n ∧ Collinear ℝ (S : Set (Fin 3 → ℝ)) ∧
      (G S 4).Connected ∧ (∀ P Q, (G S 4).dist P Q ≤ 3 * (n - 4)) ∧
      ∃ P Q, (G S 4).dist P Q = 3 * (n - 4) := by
  have p : Iv 4 n (Pc n 1 2 3) := pcv (by omega) (by omega) (by omega) (by omega)
  have q : Iv 4 n (Pc n (n - 3) (n - 2) (n - 1)) :=
    pcv (by omega) (by omega) (by omega) (by omega)
  have k : ∀ P Q : Vx (Sn n) 4, ∃ w : (G (Sn n) 4).Walk P Q, w.length ≤ 3 * (n - 4) := by
    rintro ⟨P, a⟩ ⟨Q, b⟩
    obtain ⟨P, a', rfl⟩ := c_iv a
    obtain ⟨Q, b', rfl⟩ := c_iv b
    obtain ⟨_, _, w, l⟩ := dm a' b'
    exact ⟨w, l⟩
  have m : ∀ P Q, (G (Sn n) 4).dist P Q ≤ 3 * (n - 4) := by
    intro P Q
    obtain ⟨w, l⟩ := k P Q
    exact (SimpleGraph.dist_le w).trans l
  have cn : (G (Sn n) 4).Connected := by
    have : Nonempty (Vx (Sn n) 4) := ⟨⟨_, iv_c p⟩⟩
    refine ⟨fun P Q => ?_⟩
    obtain ⟨w, _⟩ := k P Q
    exact ⟨w⟩
  refine ⟨Sn n, ?_, ?_, cn, m, ⟨_, iv_c q⟩, ⟨_, iv_c p⟩, le_antisymm (m _ _) ?_⟩
  · rw [Sn, card_image_of_injective _ gi, card_range]
  · have o : g 0 ∈ (Sn n : Set (E 3)) :=
      mem_coe.2 (mem_image_of_mem g (mem_range.2 (by omega)))
    refine (collinear_iff_of_mem o).2 ?_
    refine ⟨Pi.single 0 1, fun x hx => ?_⟩
    obtain ⟨t, _, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    refine ⟨t, ?_⟩
    ext i
    simp [g, Pi.single_apply]
  · obtain ⟨w, l⟩ := (cn.preconnected ⟨_, iv_c q⟩ ⟨_, iv_c p⟩).exists_walk_length_eq_dist
    have := wl w q p rfl rfl
    rw [l, ph_c (by omega) (by omega) (by omega) (by omega),
      ph_c (by omega) (by omega) (by omega) (by omega)] at this
    omega

end

end PG.Re
