import PartitionGraphs.Com
namespace PG.Oct


inductive Q | n | c (x y z : Nat) (t : Q)

inductive R | n | c (x y z : Nat) (q : Q) (t : R)

def D := [
  R.c 2 3 4 (.c 0 1 0 .n) .n,
  R.c 0 1 5 (.c 2 3 2 .n) .n,
  R.c 2 3 6 (.c 0 1 0 .n) .n,
  R.c 0 1 7 (.c 2 3 2 .n) .n,
  R.c 2 4 5 (.c 0 1 0 .n) .n,
  R.c 0 2 4 (.c 1 6 1 .n) .n,
  R.c 2 4 7 (.c 0 1 0 .n) .n,
  R.c 0 1 2 (.c 5 6 5 .n) .n,
  R.c 0 2 7 (.c 1 5 1 .n) .n,
  R.c 0 1 2 (.c 6 7 6 .n) .n,
  R.c 0 1 3 (.c 4 5 4 .n) .n,
  R.c 0 1 4 (.c 3 6 3 .n) .n,
  R.c 0 4 7 (.c 1 3 1 .n) .n,
  R.c 3 5 6 (.c 0 1 0 .n) .n,
  R.c 0 1 7 (.c 3 5 3 .n) .n,
  R.c 3 6 7 (.c 0 1 0 .n) .n,
  R.c 4 5 6 (.c 0 1 0 .n) .n,
  R.c 0 1 7 (.c 4 5 4 .n) .n,
  R.c 4 6 7 (.c 0 1 0 .n) .n,
  R.c 0 1 5 (.c 6 7 6 .n) .n,
  R.c 0 4 5 (.c 2 3 2 .n) .n,
  R.c 0 2 4 (.c 3 6 3 .n) .n,
  R.c 0 4 7 (.c 2 3 2 .n) .n,
  R.c 0 2 3 (.c 5 6 5 .n) .n,
  R.c 0 2 7 (.c 3 5 3 .n) .n,
  R.c 0 2 3 (.c 6 7 6 .n) .n,
  R.c 0 2 4 (.c 5 6 5 .n) .n,
  R.c 0 2 7 (.c 4 5 4 .n) .n,
  R.c 0 2 4 (.c 6 7 6 .n) .n,
  R.c 0 2 7 (.c 5 6 5 .n) .n,
  R.c 0 4 5 (.c 3 6 3 .n) .n,
  R.c 0 4 7 (.c 3 5 3 .n) .n,
  R.c 0 4 7 (.c 3 6 3 .n) .n,
  R.c 0 6 7 (.c 3 5 3 .n) .n,
  R.c 0 4 5 (.c 6 7 6 .n) .n,
  R.c 1 2 3 (.c 4 5 4 .n) .n,
  R.c 2 3 4 (.c 1 6 1 .n) .n,
  R.c 2 4 7 (.c 1 3 1 .n) .n,
  R.c 1 5 6 (.c 2 3 2 .n) .n,
  R.c 2 3 7 (.c 1 5 1 .n) .n,
  R.c 1 6 7 (.c 2 3 2 .n) .n,
  R.c 2 4 5 (.c 1 6 1 .n) .n,
  R.c 2 4 7 (.c 1 5 1 .n) .n,
  R.c 2 4 7 (.c 1 6 1 .n) .n,
  R.c 2 6 7 (.c 1 5 1 .n) .n,
  R.c 1 3 6 (.c 4 5 4 .n) .n,
  R.c 4 5 7 (.c 1 3 1 .n) .n,
  R.c 4 6 7 (.c 1 3 1 .n) .n,
  R.c 1 3 5 (.c 6 7 6 .n) .n,
  R.c 1 6 7 (.c 4 5 4 .n) .n,
  R.c 4 5 6 (.c 2 3 2 .n) .n,
  R.c 2 3 7 (.c 4 5 4 .n) .n,
  R.c 4 6 7 (.c 2 3 2 .n) .n,
  R.c 2 3 5 (.c 6 7 6 .n) .n,
  R.c 2 6 7 (.c 4 5 4 .n) .n,
  R.c 3 4 5 (.c 6 7 6 .n) .n]
set_option maxHeartbeats 0
def T : List (List Int) := [[-20, 0, 0], [20, 0, 0], [0, -20, 1], [0, 20, 1], [1, 1, -20], [1, 1, 20], [-18, -17, -15], [22, 23, 25]]

def gi : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => gi l n

def gr : List (List Int) → Nat → List Int
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, n + 1 => gr l n

def q (i t : Nat) : Int := gi (gr T i) t

def dd (i j k l : Nat) : Int :=
  (q i 0 - q l 0) * ((q j 1 - q l 1) * (q k 2 - q l 2) - (q j 2 - q l 2) * (q k 1 - q l 1)) +
  (q i 1 - q l 1) * ((q j 2 - q l 2) * (q k 0 - q l 0) - (q j 0 - q l 0) * (q k 2 - q l 2)) +
  (q i 2 - q l 2) * ((q j 0 - q l 0) * (q k 1 - q l 1) - (q j 1 - q l 1) * (q k 0 - q l 0))

def co (a b c d e : Nat) : Nat → Int
  | 0 => dd b c d e
  | 1 => -dd a c d e
  | 2 => dd a b d e
  | 3 => -dd a b c e
  | _ => dd a b c d

def sg (a b c d e i : Nat) : Int :=
  bif Nat.beq i a then co a b c d e 0 else bif Nat.beq i b then co a b c d e 1 else
  bif Nat.beq i c then co a b c d e 2 else bif Nat.beq i d then co a b c d e 3 else
  bif Nat.beq i e then co a b c d e 4 else 0

def qa (s : Nat → Int) (a : Nat) : Q → Bool
  | .n => false
  | .c x y z t => (decide (0 < s x * s y) && decide (s z * s a < 0)) || qa s a t

def ra (s : Nat → Int) (u v w : Nat) : R → Bool
  | .n => false
  | .c a b c q t => bif Nat.beq a u && (Nat.beq b v && Nat.beq c w) then
      decide (0 < s a * s b) && (decide (0 < s a * s c) && qa s a q) else ra s u v w t

def rb (s : Nat → Int) : List Nat → Bool
  | u :: v :: w :: _ => D.any fun r => ra s u v w r
  | _ => false

def fp (s : Nat → Int) : List Nat → List Nat
  | [] => []
  | a :: l => bif decide (0 < s a) then a :: fp s l else fp s l

def fn (s : Nat → Int) : List Nat → List Nat
  | [] => []
  | a :: l => bif decide (0 < s a) then fn s l else a :: fn s l

def z4 : Bool := (List.range 8).all fun a => (List.range a).all fun b =>
  (List.range b).all fun c => (List.range c).all fun d => decide (dd a b c d ≠ 0)

def z5 : Bool := (List.range 8).all fun a => (List.range a).all fun b =>
  (List.range b).all fun c => (List.range c).all fun d => (List.range d).all fun e =>
    rb (sg a b c d e) (fp (sg a b c d e) [e, d, c, b, a]) ||
      rb (sg a b c d e) (fn (sg a b c d e) [e, d, c, b, a])

theorem z4t : z4 = true := by decide +kernel

theorem z5t : z5 = true := by decide +kernel

structure It where
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat

def fq (a b c : Nat) : Q → List It
  | .n => []
  | .c x y z t => ⟨a, b, c, x, y, z⟩ :: fq a b c t

def fr : R → List It
  | .n => []
  | .c a b c q t => fq a b c q ++ fr t

def F : List It := D.flatMap fr

def bn (e : It) : Bool :=
  Nat.blt e.a 8 && (Nat.blt e.b 8 && (Nat.blt e.c 8 && (Nat.blt e.x 8 && (Nat.blt e.y 8 &&
    Nat.blt e.z 8))))

def ic (e : It) : Bool :=
  (decide (e.z = e.x) && (decide (0 < co e.a e.b e.c e.x e.y 0 * co e.a e.b e.c e.x e.y 1) &&
    (decide (0 < co e.a e.b e.c e.x e.y 0 * co e.a e.b e.c e.x e.y 2) &&
    (decide (co e.a e.b e.c e.x e.y 0 * co e.a e.b e.c e.x e.y 3 < 0) &&
    decide (co e.a e.b e.c e.x e.y 0 * co e.a e.b e.c e.x e.y 4 < 0))))) ||
  (decide (e.x = e.a) && (decide (0 < co e.a e.b e.c e.y e.z 0 * co e.a e.b e.c e.y e.z 1) &&
    (decide (0 < co e.a e.b e.c e.y e.z 0 * co e.a e.b e.c e.y e.z 2) &&
    (decide (0 < co e.a e.b e.c e.y e.z 0 * co e.a e.b e.c e.y e.z 3) &&
    decide (co e.a e.b e.c e.y e.z 0 * co e.a e.b e.c e.y e.z 4 < 0)))))

theorem F_b : F.all bn = true := by decide +kernel

theorem ict : F.all ic = true := by decide +kernel



def vi (f : ℕ → ℕ) (e : It) : Prop :=
  f e.a = f e.b ∧ f e.a = f e.c ∧ f e.x = f e.y ∧ f e.z ≠ f e.a

def Bd (f : ℕ → ℕ) : Prop := ∃ e ∈ F, vi f e

theorem bn_s {e : It} (h : bn e = true) :
    e.a < 8 ∧ e.b < 8 ∧ e.c < 8 ∧ e.x < 8 ∧ e.y < 8 ∧ e.z < 8 := by
  simp only [bn, Bool.and_eq_true, Nat.blt_eq] at h
  exact h

theorem fq_a {a b c : ℕ} : ∀ {q : Q} {e : It}, e ∈ fq a b c q → e.a = a ∧ e.b = b ∧ e.c = c := by
  intro q
  induction q with
  | n =>
    intro e h
    simp [fq] at h
  | c x y z t ih =>
    intro e h
    rcases List.mem_cons.1 h with h | h
    · rw [h]
      exact ⟨rfl, rfl, rfl⟩
    · exact ih h

def Cn (f : ℕ → ℕ) (n : ℕ) : Prop := ∀ p, p < n → ∀ a, f p = a + 1 → ∃ q, q < p ∧ f q = a
def Su (f : ℕ → ℕ) : Prop := ∀ b, b < 4 → ∃ q, q < 8 ∧ f q = b
end PG.Oct
