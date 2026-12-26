import PartitionGraphs.OctVertices
namespace PG.Oct
open Eight
open Sv (bl bo bs br)
set_option maxHeartbeats 1800000
def low (w : ℕ) := Nat.div full (Nat.add (Nat.pow 2 w) 1)
theorem tables : ∀ i, i < 8 →
    low (4^i) = Nat.lor (tag i 0) (tag i 2) ∧
    low (2*4^i) = Nat.lor (tag i 0) (tag i 1) ∧
    Nat.land (low (4^i)) (Nat.shiftLeft (low (4^i)) (4^i)) = 0 ∧
    Nat.land (low (2*4^i)) (Nat.shiftLeft (low (2*4^i)) (2*4^i)) = 0 := by decide +kernel

theorem lowCase (w z j : ℕ) (a : (low w).testBit j = true)
    (d : Nat.land (low w) (Nat.shiftLeft (low w) w) = 0) :
    (spread w z).testBit j = true ↔ z.testBit j = true ∨ z.testBit (j+w) = true := by
  have u := congrArg (fun x : ℕ => x.testBit j) d
  rw [bl,bs,a,Bool.true_and,Nat.zero_testBit] at u
  unfold spread
  change (Nat.lor (Nat.land (low w) _) (Nat.shiftLeft (Nat.land (low w) _) w)).testBit j = true ↔ _
  rw [bo,bs,bl,bl,← Bool.and_assoc,u,a,Bool.false_and,Bool.or_false,Bool.true_and,bo,br,add_comm w,Bool.or_eq_true]

theorem highCase (w z j : ℕ) (a : (low w).testBit j = true)
    (b : (low w).testBit (j+w) ≠ true) :
    (spread w z).testBit (j+w) = true ↔ z.testBit j = true ∨ z.testBit (j+w) = true := by
  unfold spread
  change (Nat.lor (Nat.land (low w) _) (Nat.shiftLeft (Nat.land (low w) _) w)).testBit (j+w) = true ↔ _
  rw [bo,bs,bl,decide_eq_true (by omega),Nat.add_sub_cancel,bl,a,Bool.eq_false_iff.mpr b,
    Bool.false_and,Bool.false_or,Bool.true_and,Bool.true_and,bo,br,add_comm w,Bool.or_eq_true]

variable {f : ℕ → ℕ} {i : ℕ}
theorem ul (h : Legal f) (i : ℕ) {b : ℕ} (l : b < 4) : Legal (Function.update f i b) := by
  intro j
  by_cases q : j = i
  · subst j;simpa using l
  rw [Function.update_of_ne q];exact h j
theorem two (h : Legal f) (hi : i < 8) (z a b k : ℕ) (l : b < 4) (e : b = a + k)
    (m : ∀ g, Legal g → g i = a → bt g (low (k*4^i)))
    (n : ∀ g, Legal g → g i = b → ¬bt g (low (k*4^i)))
    (d : Nat.land (low (k*4^i)) (Nat.shiftLeft (low (k*4^i)) (k*4^i)) = 0)
    (q : f i = a ∨ f i = b) :
    bt f (spread (k*4^i) z) ↔ bt (Function.update f i a) z ∨ bt (Function.update f i b) z := by
  have lo : bt (Function.update f i a) (low (k*4^i)) :=
    m _ (ul h i (by omega)) (Function.update_self ..)
  have hi' := n (Function.update f i b) (ul h i l) (Function.update_self ..)
  have t : code (Function.update f i b) = code (Function.update f i a) + k*4^i := by
    have x := ix_u f i a 8 hi
    have y := ix_u f i b 8 hi
    rw [show b*4^i = a*4^i + k*4^i by rw [e,add_mul]] at y
    unfold code
    omega
  unfold bt at *
  rw [t] at hi' ⊢
  rcases q with q|q
  · have r := lowCase _ z _ lo d
    rw [← q,Function.update_eq_self] at r ⊢
    exact r
  · have r := highCase _ z _ lo hi'
    have s : code f = code (Function.update f i a) + k*4^i := by
      simpa only [← q,Function.update_eq_self] using t
    rw [s]
    exact r
end PG.Oct
