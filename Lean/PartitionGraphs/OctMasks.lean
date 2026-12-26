import PartitionGraphs.OctDigits
import PartitionGraphs.Oct0
namespace PG.Oct
open Eight
open Sv (bo bl)
set_option maxHeartbeats 2000000
def code (f : ℕ → ℕ) := ix f 8
def dec (n i : ℕ) := n / 4^i % 4
abbrev Legal (f : ℕ → ℕ) := ∀ i, f i < 4
theorem dl (n) : Legal (dec n) := fun _ => Nat.mod_lt _ (by decide)
theorem enc {n} (h : n < 65536) : code (dec n) = n :=
  (ix_d n 8).trans (Nat.mod_eq_of_lt h)
theorem digits {f} (h : Legal f) {i} (a : i < 8) : dec (code f) i = f i := ix_b f h 8 i a
def bt (f : ℕ → ℕ) (z : ℕ) := z.testBit (code f) = true
variable {f : ℕ → ℕ}
theorem ta (a b) : bt f (Nat.land a b) ↔ bt f a ∧ bt f b := by simp only [bt,bl,Bool.and_eq_true]
theorem to' (a b) : bt f (Nat.lor a b) ↔ bt f a ∨ bt f b := by simp only [bt,bo,Bool.or_eq_true]
theorem tf (h : Legal f) : bt f full := by
  have aux (n i : ℕ) : (Nat.sub (Nat.pow 2 n) 1).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
  unfold bt full
  rw [aux]; exact decide_eq_true (show code f < 65536 from ix_l h 8)
def neg (a : ℕ) := Nat.xor full a
theorem tn (h : Legal f) (a) : bt f (neg a) ↔ ¬ bt f a := by
  change (full ^^^ a).testBit (code f) = true ↔ _
  have u : full.testBit (code f) = true := tf h
  rw [Nat.testBit_xor,u]
  simp [bt]
def allM (n : ℕ) (a : ℕ → ℕ) := (List.range n).foldr (fun i z => Nat.land (a i) z) full
def someM (n : ℕ) (a : ℕ → ℕ) := (List.range n).foldr (fun i z => Nat.lor (a i) z) 0
theorem allT (h : Legal f) (n a) : bt f (allM n a) ↔ ∀ i, i < n → bt f (a i) := by
  simp only [allM,← List.mem_range]
  induction List.range n with
  | nil => simp [tf h]
  | cons i t ih => rw [List.foldr_cons,ta,ih,List.forall_mem_cons]
theorem someT (n a) : bt f (someM n a) ↔ ∃ i, i < n ∧ bt f (a i) := by
  simp only [someM,← List.mem_range]
  induction List.range n with
  | nil => simp [bt]
  | cons i t ih => rw [List.foldr_cons,to',ih];simp
def tag (i a) := U 8 i a
theorem tagT (h : Legal f) {i a} (u : i < 8) (v : a < 4) : bt f (tag i a) ↔ f i = a := by
  unfold bt code tag
  rw [U_b h _ _ _ v u,decide_eq_true_eq]
def eqM (i j) := someM 4 fun a => Nat.land (tag i a) (tag j a)
theorem eqT (h : Legal f) {i j} (u : i < 8) (v : j < 8) : bt f (eqM i j) ↔ f i = f j := by
  rw [eqM,someT]
  constructor
  · rintro ⟨a,g,t⟩
    rw [ta,tagT h u g,tagT h v g] at t
    exact t.1.trans t.2.symm
  · intro e
    refine ⟨f i,h i,?_⟩
    rw [ta,tagT h u (h i),tagT h v (h i)]
    exact ⟨rfl,e.symm⟩
def kill (e : It) := Nat.land (eqM e.a e.b) (Nat.land (eqM e.a e.c)
  (Nat.land (eqM e.x e.y) (neg (eqM e.z e.a))))
def banned := F.foldr (fun e z => Nat.lor (kill e) z) 0
theorem bannedT (h : Legal f) : bt f banned ↔ Bd f := by
  have t : ∀ e ∈ F, bt f (kill e) ↔ vi f e := by
    intro e m
    obtain ⟨a,b,c,x,y,z⟩ := bn_s (List.all_eq_true.mp F_b e m)
    rw [kill,ta,ta,ta,tn h,eqT h a b,eqT h a c,eqT h x y,eqT h z a]
    rfl
  unfold banned Bd
  generalize F = l at *
  induction l with
  | nil => simp [bt]
  | cons e l ih =>
    have u := ih (fun a m => t a (List.mem_cons_of_mem _ m))
    rw [List.foldr_cons,to']
    exact (or_congr (t e (List.mem_cons_self ..)) u).trans (by simp)
def used := allM 4 fun a => someM 8 fun i => tag i a
def orderedM := allM 8 fun i => allM 3 fun a =>
  Nat.lor (neg (tag i (a+1))) (someM i fun j => tag j a)
theorem mask : valid = Nat.land used (neg banned) ∧ canonical = Nat.land valid orderedM := by decide +kernel
end PG.Oct
