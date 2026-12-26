import PartitionGraphs.Fa1

namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℝ W]

def mm (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (G : W) (i j : Fin 4) (c : V → Fin 4) : Finset V :=
  S.filter fun x => (c x = i ∧ e G x < 0) ∨ (c x = j ∧ 0 < e G x)

structure Hp (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (M : Fin 4 → Fin 4 → W) (c : V → Fin 4)
    (i j : Fin 4) (G : W) : Prop where
  n : i ≠ j
  a : An M
  s : Sj S c
  r : Re e S M c
  z : ∀ x ∈ S, c x = i ∨ c x = j → e G x ≠ 0
  p : ∀ x ∈ S, c x = i → e G x < 0 → ∀ l, l ≠ i → l ≠ j → 0 < e (M j l) x
  q : ∀ x ∈ S, c x = j → 0 < e G x → ∀ l, l ≠ i → l ≠ j → 0 < e (M i l) x

def Cl (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (M : Fin 4 → Fin 4 → W) (c : V → Fin 4)
    (i j : Fin 4) (G : W) (m : ℕ) : Prop :=
  (∃ m' ≤ m, ∃ c', Pt e S m' c c' ∧ F1 S c') ∨
    ∃ c', Pt e S m c c' ∧ Re e S (up M i j G) c' ∧
      ∀ x, c' x ≠ c x → (c x = i ∨ c x = j) ∧ (c' x = i ∨ c' x = j)

variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {M : Fin 4 → Fin 4 → W} {c : V → Fin 4}
  {i j : Fin 4} {G : W}

theorem Hp.s' (h : Hp e S M c i j G) : Hp e S M c j i (-G) where
  n := h.n.symm
  a := h.a
  s := h.s
  r := h.r
  z x hx k := by
    rw [ngx]
    exact neg_ne_zero.2 (h.z x hx k.symm)
  p x hx k g l u v := h.q x hx k (by rw [ngx] at g; linarith) l v u
  q x hx k g l u v := h.p x hx k (by rw [ngx] at g; linarith) l v u

theorem mms : mm e S (-G) j i c = mm e S G i j c := by
  ext x
  simp only [mm, Finset.mem_filter, ngx, neg_lt_zero, neg_pos]
  rw [or_comm]

theorem Cl.s' {m : ℕ} (n : i ≠ j) (h : Cl e S M c j i (-G) m) : Cl e S M c i j G m := by
  rcases h with h | ⟨c', a, b, d⟩
  · exact Or.inl h
  · rw [ups _ _ n] at b
    exact Or.inr ⟨c', a, b, fun x u => ⟨(d x u).1.symm, (d x u).2.symm⟩⟩

theorem ss {m : ℕ} (ih : ∀ i j G M c, Hp e S M c i j G → (mm e S G i j c).card = m →
    Cl e S M c i j G m) (h : Hp e S M c i j G) (hm : (mm e S G i j c).card = m + 1) {x : V}
    (hx : x ∈ S) (hc : c x = i) (gx : e G x < 0) {F : W} (fx : e F x < 0)
    (a : ∀ y ∈ S, y ≠ x → c y = i → 0 < e F y) (b : ∀ y ∈ S, c y = j → e F y < 0) :
    Cl e S M c i j G (m + 1) := by
  have ok : Ok e S c := ⟨h.s, M, h.a, h.r⟩
  by_cases o : ∀ y ∈ S, c y = c x → y = x
  · exact Or.inl ⟨0, Nat.zero_le _, c, Pt.z ok, x, hx, o⟩
  push Not at o
  obtain ⟨w, wS, wc, wx⟩ := o
  have n := h.n
  have r1 := st h.r n hc a b fx (h.p x hx hc gx)
  have s1 : Sj S (Function.update c x j) := by
    intro t
    by_cases q : t = i
    · exact ⟨w, wS, by rw [Function.update_of_ne wx, wc, hc, q]⟩
    · obtain ⟨y, yS, yc⟩ := h.s t
      refine ⟨y, yS, ?_⟩
      rw [Function.update_of_ne]
      · exact yc
      · intro r
        rw [r, hc] at yc
        exact q yc.symm
  have h' : Hp e S (up M i j F) (Function.update c x j) i j G := by
    refine ⟨n, upa h.a F n, s1, r1, fun y hy k => ?_, fun y hy k g l u v => ?_,
      fun y hy k g l u v => ?_⟩
    · by_cases q : y = x
      · rw [q]
        exact gx.ne
      · rw [Function.update_of_ne q] at k
        exact h.z y hy k
    · by_cases q : y = x
      · rw [q, Function.update_self] at k
        exact absurd k.symm n
      · rw [Function.update_of_ne q] at k
        rw [up3 _ _ (fun s => n s.1.symm) fun s => u s.2]
        exact h.p y hy k g l u v
    · by_cases q : y = x
      · rw [q] at g
        exact absurd g (lt_asymm gx)
      · rw [Function.update_of_ne q] at k
        rw [up3 _ _ (fun s => v s.2) fun s => n s.1]
        exact h.q y hy k g l u v
  have hm' : (mm e S G i j (Function.update c x j)).card = m := by
    have xm : x ∈ mm e S G i j c := Finset.mem_filter.2 ⟨hx, Or.inl ⟨hc, gx⟩⟩
    have q : mm e S G i j (Function.update c x j) = (mm e S G i j c).erase x := by
      ext y
      simp only [mm, Finset.mem_filter, Finset.mem_erase]
      by_cases q : y = x
      · rw [q, Function.update_self]
        constructor
        · rintro ⟨_, k | k⟩
          · exact absurd k.1.symm n
          · exact absurd k.2 (lt_asymm gx)
        · rintro ⟨k, _⟩
          exact absurd rfl k
      · rw [Function.update_of_ne q]
        exact ⟨fun k => ⟨q, k⟩, fun k => k.2⟩
    rw [q, Finset.card_erase_of_mem xm, hm]
    rfl
  rcases ih _ _ _ _ _ h' hm' with ⟨m', l, c', p, f⟩ | ⟨c', p, r, f⟩
  · exact Or.inl ⟨m' + 1, by omega, c', Pt.s ok hx p, f⟩
  · refine Or.inr ⟨c', Pt.s ok hx p, ?_, fun y u => ?_⟩
    · rw [upu] at r
      exact r
    · by_cases q : y = x
      · refine ⟨Or.inl (by rw [q, hc]), ?_⟩
        by_cases z : c' y = Function.update c x j y
        · right
          rw [z, q, Function.update_self]
        · exact (f y z).2
      · have g := f y
        rw [Function.update_of_ne q] at g
        exact g u

theorem sw (h1 : H1 e S) : ∀ (m : ℕ) (i j : Fin 4) (G : W) (M : Fin 4 → Fin 4 → W)
    (c : V → Fin 4), Hp e S M c i j G → (mm e S G i j c).card = m → Cl e S M c i j G m := by
  intro m
  induction m with
  | zero =>
    intro i j G M c h hm
    refine Or.inr ⟨c, Pt.z ⟨h.s, M, h.a, h.r⟩, fun x hx l hl => ?_, fun _ u => absurd rfl u⟩
    have k : x ∉ mm e S G i j c := by
      rw [Finset.card_eq_zero.1 hm]
      exact Finset.notMem_empty x
    have k' : ¬((c x = i ∧ e G x < 0) ∨ (c x = j ∧ 0 < e G x)) := fun q =>
      k (Finset.mem_filter.2 ⟨hx, q⟩)
    by_cases r : c x = i ∧ l = j
    · rw [r.1, r.2, up1]
      exact lt_of_le_of_ne (not_lt.1 fun q => k' (Or.inl ⟨r.1, q⟩))
        (h.z x hx (Or.inl r.1)).symm
    · by_cases r' : c x = j ∧ l = i
      · rw [r'.1, r'.2, up2 _ _ h.n, ngx, neg_pos]
        exact lt_of_le_of_ne (not_lt.1 fun q => k' (Or.inr ⟨r'.1, q⟩))
          (h.z x hx (Or.inr r'.1))
      · rw [up3 _ _ r r']
        exact h.r x hx l hl
  | succ m ih =>
    intro i j G M c h hm
    have n := h.n
    let s : V → ℝ := fun x => if c x = i then 1 else -1
    have si : ∀ x, c x = i → s x = 1 := fun x k => by simp only [s, ite_eq_left k]
    have sj : ∀ x, c x = j → s x = -1 := fun x k => by
      have : c x ≠ i := fun q => n (q.symm.trans k)
      simp only [s, ite_eq_right this]
    obtain ⟨x0, h0⟩ : (mm e S G i j c).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, gx, F, fx, fy⟩ := pk (e := e) h1 (s := s)
      (T := S.filter fun x => c x = i ∨ c x = j) (Finset.filter_subset _ _) (F := M i j) (G := G)
      (fun x hx => by
        obtain ⟨u, v | v⟩ := Finset.mem_filter.1 hx
        · rw [si x v, one_mul, ← v]
          exact h.r x u j (by rw [v]; exact n.symm)
        · have := h.r.n h.a u (j := i) (by rw [v]; exact n)
          rw [v] at this
          rw [sj x v]
          linarith)
      (fun x hx => by
        obtain ⟨u, v⟩ := Finset.mem_filter.1 hx
        exact h.z x u v)
      (by
        obtain ⟨u, v | v⟩ := Finset.mem_filter.1 h0
        · exact ⟨x0, Finset.mem_filter.2 ⟨u, Or.inl v.1⟩, by rw [si x0 v.1]; linarith [v.2]⟩
        · exact ⟨x0, Finset.mem_filter.2 ⟨u, Or.inr v.1⟩, by rw [sj x0 v.1]; linarith [v.2]⟩)
    obtain ⟨xS, v | v⟩ := Finset.mem_filter.1 hx
    · rw [si x v, one_mul] at gx fx
      refine ss ih h hm xS v gx fx (fun y yS q k => ?_) fun y yS k => ?_
      · have := fy y (Finset.mem_filter.2 ⟨yS, Or.inl k⟩) q
        rwa [si y k, one_mul] at this
      · have := fy y (Finset.mem_filter.2 ⟨yS, Or.inr k⟩) fun q =>
          n (by rw [← v, ← k, q])
        rw [sj y k] at this
        linarith
    · rw [sj x v] at gx fx
      refine Cl.s' n (ss ih h.s' (by rw [mms]; exact hm) xS v (F := -F) ?_ ?_
        (fun y yS q k => ?_) fun y yS k => ?_)
      · rw [ngx]
        linarith
      · rw [ngx]
        linarith
      · have := fy y (Finset.mem_filter.2 ⟨yS, Or.inr k⟩) q
        rw [sj y k] at this
        rw [ngx]
        linarith
      · have := fy y (Finset.mem_filter.2 ⟨yS, Or.inl k⟩) fun q =>
          n (by rw [← v, ← k, q])
        rw [si y k] at this
        rw [ngx]
        linarith

end A

end

end PG.Fa
