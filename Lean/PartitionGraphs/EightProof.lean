import PartitionGraphs.EightBalls
import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.ByContra
namespace PG.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 25000
set_option Elab.async false
abbrev V := Int × Int × Int
def pos : Nat → V
  | 0 => (-20,0,0)
  | 1 => (20,0,0)
  | 2 => (0,-20,1)
  | 3 => (0,20,1)
  | 4 => (1,1,-20)
  | 5 => (1,1,20)
  | 6 => (-18,-17,-15)
  | _ => (22,23,25)
def diff (x y : V) : V := (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)
def triple (x y z : V) : Int :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1)-x.2.1*(y.1*z.2.2-y.2.2*z.1)+x.2.2*(y.1*z.2.1-y.2.1*z.1)
def det (a b c d : Nat) := triple (diff (pos a) (pos d)) (diff (pos b) (pos d)) (diff (pos c) (pos d))
def support (a b c d e : Nat) :=
  [(a,det b c d e),(b,-det a c d e),(c,det a b d e),(d,-det a b c e),(e,det a b c d)]
def mono (l : List Nat) : Nat :=
  match l with
  | [] => 0
  | i::t => t.foldr (fun j z => Nat.land (same i j) z) full
def cuts (l : List (Nat × Int)) : Nat :=
  let s := (l.filter fun a => 0 < a.2).map Prod.fst
  let t := (l.filter fun a => a.2 < 0).map Prod.fst
  Nat.land (Nat.land (mono s) (mono t)) (Nat.xor full (same s.head! t.head!))
def after (i : Nat) := (List.range 8).filter (i < ·)
def circuits :=
  (List.range 8).flatMap fun i => (after i).flatMap fun j =>
    (after j).flatMap fun k => (after k).flatMap fun l => (after l).map (support i j k l)
theorem dataCheck : circuits.length = 56 ∧
    (circuits.all fun l => l.all fun a => a.2 != 0) = true ∧
    circuits.foldr (fun l z => Nat.lor (cuts l) z) 0 = bad := by decide +kernel

theorem complete (l : List Nat) (n : Nat) : (pack l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons a t ih =>
    change (2^a ||| pack t).testBit n = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,beq_iff_eq]
    all_goals simp only [eq_comm (a := a)]
theorem pass (l : List Nat) (h : allSix l = true) (i : Nat) (e : i ∈ l) : six i = valid := by
  induction l with
  | nil => simp at e
  | cons a t ih =>
    rw [allSix] at h
    cases u : Nat.beq (six a) valid <;> simp [u] at h
    rcases List.mem_cons.mp e with rfl|m
    · exact Nat.eq_of_beq_eq_true u
    exact ih h m
theorem reaches (n : Nat) (e : canonical.testBit n = true) : six n = valid := by
  rw [← cover,complete,List.mem_flatten] at e
  obtain ⟨b,h,u⟩ := e
  exact pass _ (all_pass b h) _ u
def ball (n : Nat) : Nat → Nat
  | 0 => orbit n
  | a+1 => step (ball n a)
def covers (k : Nat) := ∀ n, canonical.testBit n = true → ball n k = valid
theorem exactRadius : IsLeast {k | covers k} 6 := by
  refine ⟨reaches,?_⟩
  intro k h
  by_contra! e
  have a : ∀ i ∈ List.range 6, ball 58368 i ≠ valid := by decide +kernel
  exact a k (List.mem_range.mpr e) (h 58368 (by decide +kernel))
theorem statistics : pop canonical = 1371 ∧ edges = 11730 ∧ IsLeast {k | covers k} 6 :=
  ⟨counts.1,counts.2.2,exactRadius⟩
end PG.Eight
