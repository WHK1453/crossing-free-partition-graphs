import PartitionGraphs.EdgeBits
namespace PG.Sv
noncomputable section
variable {l : List ℕ} {f : ℕ → ℕ} {p b : ℕ}
theorem h2_in {i X k a : ℕ} (v : a*6^i ≤ k)
    (w : X.testBit (k-a*6^i) = true) (z : (U 8 i a).testBit k = true) :
    ∀ n, a < n → (h2 i X n).testBit k = true := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro r
    rw [h2,bo,Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.1 r with e|e
    · exact Or.inl (ih e)
    subst n
    right
    rw [bl,bs,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨v,w⟩,z⟩

theorem shifted (h : Hy l f) {i : ℕ} (hi : i < 8) :
    bt f (shift l i b) ↔ bt (Function.update f (5+i) b) (va l) := by
  unfold bt shift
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

def legal (p b : ℕ) (f : ℕ → ℕ) :=
  f p ≠ b ∧ Cf S 6 (Pf (Function.update f p b))

theorem sound (hp : p < 13) (hb : b < 6) (h : Hy l f) :
    bt f (arcs p b l) ↔ ((Su f ∧ ¬Bd f) ∧ Cn f 13) ∧ legal p b f := by
  have a : ∀ j, Function.update f p b j < 6 := by
    intro j
    by_cases e : j = p
    · rwa [e,Function.update_self]
    · rw [Function.update_of_ne e]; exact h.a _
  have v : ∀ t, Hy t (Function.update f p b) →
      (bt (Function.update f p b) (va t) ↔ Cf S 6 (Pf (Function.update f p b))) :=
    fun t g => (v_b g).trans ⟨fun z => cf_f a z.1 z.2,fun z => ⟨cf_u z,cf_b a z⟩⟩
  rw [arcs,t_l,t_l,c_b h,t_n h,t_a h hp hb,legal,dest]
  split
  · rename_i r
    have t : Hy (pref l p b) (Function.update f p b) := by
      refine ⟨a,fun j hj => ?_⟩
      have q : Function.update f p b j = Function.update (g l) p b j := by
        by_cases e : j = p
        · rw [e,Function.update_self,Function.update_self]
        · rw [Function.update_of_ne e,Function.update_of_ne e,h.b j hj]
      rw [q]; interval_cases j <;> rfl
    have e : (fun i => f (5+i)) = fun i => Function.update f p b (5+i) := by
      funext i; rw [Function.update_of_ne (by omega)]
    rw [← v _ t]
    unfold bt
    rw [e]
  · rename_i r
    have j : p = 5+(p-5) := by omega
    have t := shifted (b := b) h (i := p-5) (by omega)
    rw [← j] at t
    rw [t,v _ (h.u (by omega) hb)]
end
end PG.Sv
