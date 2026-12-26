import PartitionGraphs.RotBits
import PartitionGraphs.EdgeSound
namespace PG.Sv
noncomputable section
variable {l : List ℕ} {f : ℕ → ℕ} {p b : ℕ}
def swp (r : Bool) (i : ℕ) := if r then rot i else i
def perm (r : Bool) (f : ℕ → ℕ) := fun x => f (swp r x)
theorem rc {i : ℕ} (h : i < 13) : rot i < 13 := by interval_cases i <;> decide
theorem sc (r : Bool) {i : ℕ} (h : i < 13) : swp r i < 13 := by cases r; exact h; exact rc h
theorem ss (r : Bool) (i : ℕ) : swp r (swp r i) = i := by
  by_cases h : i < 13
  · cases r <;> interval_cases i <;> decide
  · have e : Nat.blt i 5 = false := Bool.eq_false_iff.mpr (fun u => by have := Nat.blt_eq.mp u; omega)
    have t : Nat.blt i 10 = false := Bool.eq_false_iff.mpr (fun u => by have := Nat.blt_eq.mp u; omega)
    cases r <;> simp [swp,rot,e,t]
theorem ps (r : Bool) : Su f ↔ Su (perm r f) := by
  constructor
  · intro h a ha
    obtain ⟨j,u,v⟩ := h a ha
    exact ⟨_,sc r u,by simp [perm,ss,v]⟩
  · intro h a ha
    obtain ⟨j,u,v⟩ := h a ha
    exact ⟨_,sc r u,v⟩
theorem rtq (h : Hy l f) {a b c : ℕ} (ha : a < 13) : ∀ q : Q, (∀ e ∈ fq a b c q, bn e = true) →
    (bt f (qr l a q) ↔ ∃ e ∈ fq a b c q, f (rot e.x) = f (rot e.y) ∧ f (rot e.z) ≠ f (rot a)) := by
  intro q
  induction q with
  | n =>
    intro _
    simp [qr, fq, t_0]
  | c x y z t ih =>
    intro k
    obtain ⟨_, _, _, u, v, w⟩ := bn_s (k ⟨a, b, c, x, y, z⟩ (by simp [fq]))
    rw [qr, t_o, t_l, t_e h (rc u) (rc v), t_d h (rc w) (rc ha), ih fun e he => k e (List.mem_cons_of_mem _ he)]
    constructor
    · rintro (r | ⟨e, r, s⟩)
      · exact ⟨⟨a, b, c, x, y, z⟩, by simp [fq], r⟩
      · exact ⟨e, List.mem_cons_of_mem _ r, s⟩
    · rintro ⟨e, r, s⟩
      rcases List.mem_cons.1 r with g | g
      · rw [g] at s
        exact Or.inl s
      · exact Or.inr ⟨e, g, s⟩

theorem rtt (c t : ℕ) (q : Q) : bt f (qtr l c q t) ↔ bt f t ∧ bt f (qr l c q) := by
  unfold qtr
  by_cases e : t = 0
  · rw [e1 e, e]
    simp [t_0]
  · rw [e0 e]
    exact t_l _ _

theorem rtr (h : Hy l f) : ∀ r : R, (∀ e ∈ fr r, bn e = true) →
    (bt f (rr l r) ↔ ∃ e ∈ fr r, vi (perm true f) e) := by
  intro r
  induction r with
  | n =>
    intro _
    simp [rr, fr, t_0]
  | c a b c q t ih =>
    intro k
    rw [rr, t_o, rtt, t_l, ih fun e he => k e (List.mem_append_right _ he)]
    have k' : ∀ e ∈ fq a b c q, bn e = true := fun e he => k e (List.mem_append_left _ he)
    constructor
    · rintro (⟨⟨r, s⟩, u⟩ | ⟨e, r, s⟩)
      · cases q with
        | n => exact absurd u t_0
        | c x y z q =>
          obtain ⟨a1, b1, c1, _⟩ := bn_s (k' ⟨a, b, c, x, y, z⟩ (by simp [fq]))
          obtain ⟨e, he, v⟩ := (rtq h a1 _ k').1 u
          obtain ⟨o1, o2, o3⟩ := fq_a he
          refine ⟨e, List.mem_append_left _ he, ?_⟩
          unfold vi
          rw [o1, o2, o3]
          exact ⟨(t_e h (rc a1) (rc b1)).1 r, (t_e h (rc a1) (rc c1)).1 s, v⟩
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
        exact Or.inl ⟨⟨(t_e h (rc a1) (rc b1)).2 v.1, (t_e h (rc a1) (rc c1)).2 v.2.1⟩,
          (rtq h a1 _ k').2 ⟨e, g, v.2.2⟩⟩
      · exact Or.inr ⟨e, g, v⟩

theorem rtc (h : Hy l f) : ∀ L : List R, (∀ e ∈ L.flatMap fr, bn e = true) →
    (bt f (badr l L) ↔ ∃ e ∈ L.flatMap fr, vi (perm true f) e) := by
  intro L
  induction L with
  | nil =>
    intro _
    simp [badr, t_0]
  | cons r L ih =>
    intro k
    rw [List.flatMap_cons] at k ⊢
    rw [badr, t_o, rtr h r fun e he => k e (List.mem_append_left _ he),
      ih fun e he => k e (List.mem_append_right _ he)]
    constructor
    · rintro (⟨e, a, b⟩ | ⟨e, a, b⟩)
      · exact ⟨e, List.mem_append_left _ a, b⟩
      · exact ⟨e, List.mem_append_right _ a, b⟩
    · rintro ⟨e, a, b⟩
      rcases List.mem_append.1 a with a | a
      · exact Or.inl ⟨e, a, b⟩
      · exact Or.inr ⟨e, a, b⟩

theorem valOk (r : Bool) (h : Hy l f) :
    bt f (valMask r l) ↔ Cf S 6 (Pf (perm r f)) := by
  have a : ∀ i, perm r f i < 6 := fun _ => h.a _
  suffices v : bt f (valMask r l) ↔ Su (perm r f) ∧ ¬Bd (perm r f) from
    v.trans ⟨fun z => cf_f a z.1 z.2,fun z => ⟨cf_u z,cf_b a z⟩⟩
  cases r
  · exact v_b h
  · change bt f (vr l) ↔ _
    rw [vr,t_l,t_n h,t_s h 6 le_rfl,rtc h D (List.all_eq_true.1 F_b)]
    exact and_congr (ps true) Iff.rfl
theorem rshift (r : Bool) (h : Hy l f) {i : ℕ} (hi : i < 8) :
    bt f (h2 i (Nat.shiftRight (valMask r l) (b * 6^i)) 6) ↔ bt (Function.update f (5+i) b) (valMask r l) := by
  unfold bt
  have e : (fun j => Function.update f (5 + i) b (5 + j)) =
      Function.update (fun j => f (5 + j)) i b := by
    funext j
    by_cases r : j = i
    · rw [r, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne r, Function.update_of_ne (by omega)]
  have k := ix_u (fun j => f (5 + j)) i b 8 hi
  rw [← e] at k
  have le := ix_u (fun j => f (5+j)) i 0 8 hi
  rw [zero_mul,add_zero] at le
  have t : f (5+i)*6^i ≤ ix (fun j => f (5+j)) 8 := by omega
  have u : b*6^i + (ix (fun j => f (5+j)) 8 - f (5+i)*6^i) =
      ix (fun j => Function.update f (5+i) b (5+j)) 8 := by omega
  constructor
  · intro m
    obtain ⟨a,ha,_,x,y⟩ := h2_b 6 m
    rw [U_b (fun i => h.a _) 8 i a ha hi,decide_eq_true_eq] at y
    rw [br,← y,u] at x
    exact x
  · intro m
    apply h2_in t _ _ 6 (h.a _)
    · rw [br,u]; exact m
    · rw [U_b (fun i => h.a _) 8 i _ (h.a _) hi, decide_eq_true_eq]

theorem perm_up (r : Bool) (p b : ℕ) (f : ℕ → ℕ) :
    perm r (Function.update f p b) = Function.update (perm r f) (swp r p) b := by
  funext j
  unfold perm
  by_cases e : j = swp r p
  · rw [e,ss,Function.update_self,Function.update_self]
  · rw [Function.update_of_ne e,Function.update_of_ne (show swp r j ≠ p from
      fun q => e (by rw [← q,ss]))]
theorem amOk (r : Bool) {i : ℕ} (hi : i < 8) (hb : b < 6) (h : Hy l f) :
    bt f (am r i b l) ↔ (Cf S 6 (Pf (perm r f)) ∧ Cn f 13) ∧
      legal (swp r (5+i)) b (perm r f) := by
  simp only [am,t_l,valOk r h,t_n h,t_2 h 13 le_rfl,not_not,t_a h (p := 5+i) (by omega) hb,
    rshift r h hi,valOk r (h.u (p := 5+i) (by omega) hb),perm_up,legal]
  simp [perm,ss]
end
end PG.Sv
