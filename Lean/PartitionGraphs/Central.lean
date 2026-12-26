import PartitionGraphs.Whole
namespace PG.Ra

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}


inductive Relay (S : Finset (E d)) (k : ℕ) (p : E d) (h : E d →ₗ[ℝ] ℝ) :
    ℕ → Finset (Finset (E d)) → Finset (E d) → Finset (E d) → Finset (Finset (E d)) → Prop
  | stop {P A D} : Cf S k P → Rd p P → (∀ x ∈ D, h (x - p) < 0) → Relay S k p h 0 P A D P
  | step {n P Q R A D x} : Cf S k P → Rd p P → P = insert D (insert A R) →
    x ∈ D → 0 < h (x - p) → x ∉ A →
    Relay S k p h n (insert (D.erase x) (insert (insert x A) R)) (insert x A) (D.erase x) Q →
    Relay S k p h (n+1) P A D Q

theorem mixed86 {S : Finset (E d)} {k : ℕ} {p : E d} {h : E d →ₗ[ℝ] ℝ} (g : Gn S p)
    (z : ∀ x ∈ S, h (x - p) ≠ 0) : ∀ (n : ℕ) (P : Finset (Finset (E d))) (A D : Finset (E d)),
    (D.filter fun x => 0 < h (x - p)).card = n → Cf S k P → Rd p P → A ∈ P → D ∈ P → D ≠ A →
    (∀ x ∈ A, 0 < h (x - p)) → (∃ x ∈ D, h (x - p) < 0) →
    (∀ C ∈ P, C ≠ A → C ≠ D → ∀ x ∈ C, h (x - p) < 0) →
    ∃ Q, Rp S k p P Q ∧ Relay S k p h n P A D Q := by
  intro n
  induction n with
  | zero =>
    intro P A D e c r hA hD n a _ q
    have f : ∀ x ∈ D, h (x - p) < 0 := by
      intro x hx
      rcases lt_or_gt_of_ne (z x (cf_s c hD hx)) with l | l
      · exact l
      · have m : x ∈ D.filter fun x => 0 < h (x - p) := Finset.mem_filter.2 ⟨hx, l⟩
        rw [Finset.card_eq_zero.1 e] at m
        exact absurd m (Finset.notMem_empty x)
    refine ⟨P, rp_r c r, .stop c r f⟩
  | succ n ih =>
    intro P A D e c r hA hD g' a v q
    obtain ⟨x, xD, xh, s⟩ := o1 g z (cf_s c hA) (cf_s c hD) (r D hD A hA g') a (by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (D.filter fun x => 0 < h (x - p)).card)
      exact ⟨x, Finset.mem_filter.1 hx⟩)
    obtain ⟨R, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ds c hD hA g'
    have RP : ∀ C ∈ R, C ∈ P ∧ C ≠ A ∧ C ≠ D := fun C hC => by
      refine ⟨?_, fun e => r3 (by rw [← e]; exact hC), fun e => r2 (by rw [← e]; exact hC)⟩
      rw [r1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC)
    have Rn : ∀ C ∈ R, ∀ x ∈ C, h (x - p) < 0 := fun C hC =>
      q C (RP C hC).1 (RP C hC).2.1 (RP C hC).2.2
    have a' : ∀ y ∈ insert x A, 0 < h (y - p) := by
      intro y hy
      rcases Finset.mem_insert.1 hy with u | u
      · rw [u]
        exact xh
      · exact a y u
    have xA : x ∉ A := fun m => g' (cf_q c hD hA xD m)
    obtain ⟨w, wD, wh⟩ := v
    have wx : w ≠ x := fun e => by
      rw [e] at wh
      exact lt_asymm wh xh
    have wE : w ∈ D.erase x := Finset.mem_erase.2 ⟨wx, wD⟩
    have t1 : ∀ C ∈ R, Sc p C (D.erase x) := fun C hC =>
      Sc.m (r C (RP C hC).1 D hD (RP C hC).2.2) (Finset.Subset.refl _) (Finset.erase_subset _ _)
    have t2 : ∀ C ∈ R, Sc p C (insert x A) := fun C hC => Sc.s ⟨h, a', Rn C hC⟩
    have s' : S = D.erase x ∪ (insert x A ∪ R.biUnion id) := by
      rw [r9]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (u | u | u)
        · by_cases w : y = x
          · exact Or.inr (Or.inl (Or.inl w))
          · exact Or.inl ⟨w, u⟩
        · exact Or.inr (Or.inl (Or.inr u))
        · exact Or.inr (Or.inr u)
      · rintro (⟨_, u⟩ | (u | u) | u)
        · exact Or.inl u
        · rw [u]
          exact Or.inl xD
        · exact Or.inr (Or.inl u)
        · exact Or.inr (Or.inr u)
    have c' : Cf S k (insert (D.erase x) (insert (insert x A) R)) :=
      mk2 ⟨w, wE⟩ (Finset.insert_nonempty x A) s.p r5 (fun C hC => (t1 C hC).p)
        (fun C hC => (t2 C hC).p) r8 s' r4
    have r' : Rd p (insert (D.erase x) (insert (insert x A) R)) := by
      intro X hX Y hY m
      rcases Finset.mem_insert.1 hX with u | u
      · rcases Finset.mem_insert.1 hY with v | v
        · exact absurd (u.trans v.symm) m
        · rcases Finset.mem_insert.1 v with v | v
          · rw [u, v]
            exact s
          · rw [u]
            exact (t1 Y v).s
      · rcases Finset.mem_insert.1 u with u | u
        · rcases Finset.mem_insert.1 hY with v | v
          · rw [u, v]
            exact s.s
          · rcases Finset.mem_insert.1 v with v | v
            · exact absurd (u.trans v.symm) m
            · rw [u]
              exact (t2 Y v).s
        · rcases Finset.mem_insert.1 hY with v | v
          · rw [v]
            exact t1 X u
          · rcases Finset.mem_insert.1 v with v | v
            · rw [v]
              exact t2 X u
            · exact r X (RP X u).1 Y (RP Y v).1 m
    have mv : Mv P (insert (D.erase x) (insert (insert x A) R)) :=
      ⟨R, D.erase x, A, x, Finset.notMem_erase x D, xA, by rw [Finset.insert_erase xD, r1], rfl⟩
    have e' : ((D.erase x).filter fun y => 0 < h (y - p)).card = n := by
      have o : x ∈ D.filter fun y => 0 < h (y - p) := Finset.mem_filter.2 ⟨xD, xh⟩
      have v := Finset.card_erase_of_mem o
      rw [Finset.filter_erase]
      omega
    obtain ⟨Q, y, y'⟩ := ih _ (insert x A) (D.erase x) e' c' r'
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
      (fun e => Finset.notMem_erase x D (by rw [e]; exact Finset.mem_insert_self _ _)) a'
      ⟨w, wE, wh⟩ (fun C hC n1 n2 => by
        rcases Finset.mem_insert.1 hC with u | u
        · exact absurd u n2
        · rcases Finset.mem_insert.1 u with u | u
          · exact absurd u n1
          · exact Rn C u)
    exact ⟨Q, (rp_m c c' r r' mv).t y, .step c r r1 xD xh xA y'⟩


end
end PG.Ra
namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℝ W]


inductive Once (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) :
    Finset V → ℕ → (V → Fin 4) → (V → Fin 4) → Prop
  | z {U c} : Ok e S c → Once e S U 0 c c
  | s {U n c c' x j} : Ok e S c → x ∈ S → x ∈ U → c x ≠ j →
    Once e S (U.erase x) n (Function.update c x j) c' → Once e S U (n+1) c c'

theorem Once.path {e : W →ₗ[ℝ] (V → ℝ)} {S U : Finset V} {n : ℕ} {c c' : V → Fin 4}
    (h : Once e S U n c c') : Pt e S n c c' := by
  induction h with
  | z a => exact .z a
  | s a b _ _ _ ih => exact .s a b ih

def SweepOnce (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (M : Fin 4 → Fin 4 → W) (c : V → Fin 4)
    (i j : Fin 4) (G : W) (m : ℕ) : Prop :=
  (∃ m' ≤ m, ∃ c', Once e S (mm e S G i j c) m' c c' ∧ F1 S c') ∨
    ∃ c', Once e S (mm e S G i j c) m c c' ∧ Re e S (up M i j G) c' ∧
      ∀ x, c' x ≠ c x → (c x = i ∨ c x = j) ∧ (c' x = i ∨ c' x = j)

variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {M : Fin 4 → Fin 4 → W} {c : V → Fin 4}
  {i j : Fin 4} {G : W}

theorem SweepOnce.s' {m : ℕ} (n : i ≠ j) (h : SweepOnce e S M c j i (-G) m) : SweepOnce e S M c i j G m := by
  unfold SweepOnce at h
  rw [mms] at h
  rcases h with h | ⟨c', a, b, d⟩
  · exact Or.inl h
  · rw [ups _ _ n] at b
    exact Or.inr ⟨c', a, b, fun x u => ⟨(d x u).1.symm, (d x u).2.symm⟩⟩

theorem ssOnce {m : ℕ} (ih : ∀ i j G M c, Hp e S M c i j G → (mm e S G i j c).card = m →
    SweepOnce e S M c i j G m) (h : Hp e S M c i j G) (hm : (mm e S G i j c).card = m + 1) {x : V}
    (hx : x ∈ S) (hc : c x = i) (gx : e G x < 0) {F : W} (fx : e F x < 0)
    (a : ∀ y ∈ S, y ≠ x → c y = i → 0 < e F y) (b : ∀ y ∈ S, c y = j → e F y < 0) :
    SweepOnce e S M c i j G (m + 1) := by
  have ok : Ok e S c := ⟨h.s, M, h.a, h.r⟩
  by_cases o : ∀ y ∈ S, c y = c x → y = x
  · exact Or.inl ⟨0, Nat.zero_le _, c, Once.z ok, x, hx, o⟩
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
  have hm' : (mm e S G i j (Function.update c x j)).card = m := by
    rw [q, Finset.card_erase_of_mem xm, hm]
    rfl
  rcases ih _ _ _ _ _ h' hm' with ⟨m', l, c', p, f⟩ | ⟨c', p, r, f⟩
  · exact Or.inl ⟨m' + 1, by omega, c', Once.s ok hx xm (by rw [hc]; exact n : c x ≠ j) (q ▸ p), f⟩
  · refine Or.inr ⟨c', Once.s ok hx xm (by rw [hc]; exact n : c x ≠ j) (q ▸ p), ?_, fun y u => ?_⟩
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

theorem sweepOnce (h1 : H1 e S) : ∀ (m : ℕ) (i j : Fin 4) (G : W) (M : Fin 4 → Fin 4 → W)
    (c : V → Fin 4), Hp e S M c i j G → (mm e S G i j c).card = m → SweepOnce e S M c i j G m := by
  intro m
  induction m with
  | zero =>
    intro i j G M c h hm
    refine Or.inr ⟨c, Once.z ⟨h.s, M, h.a, h.r⟩, fun x hx l hl => ?_, fun _ u => absurd rfl u⟩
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
      refine ssOnce ih h hm xS v gx fx (fun y yS q k => ?_) fun y yS k => ?_
      · have := fy y (Finset.mem_filter.2 ⟨yS, Or.inl k⟩) q
        rwa [si y k, one_mul] at this
      · have := fy y (Finset.mem_filter.2 ⟨yS, Or.inr k⟩) fun q =>
          n (by rw [← v, ← k, q])
        rw [sj y k] at this
        linarith
    · rw [sj x v] at gx fx
      refine SweepOnce.s' n (ssOnce ih h.s' (by rw [mms]; exact hm) xS v (F := -F) ?_ ?_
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
