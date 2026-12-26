import PartitionGraphs.Sv1

set_option Elab.async false

namespace PG.Sv

def T : List (List Int) :=
  [[-1003, -100001, 199993], [992, -100008, -200010], [-200005, -1001, 99999],
    [-199990, 1001, -100008], [372, -681, -972], [-998, 100005, -200006],
    [1002, 100007, 199999], [-100009, 199997, -994], [100007, -199999, -1002],
    [-100005, -200007, 998], [99996, 199990, 1010], [199998, -1002, -100004],
    [200009, 1000, 100002]]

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

def z4 : Bool := (List.range 13).all fun a => (List.range a).all fun b =>
  (List.range b).all fun c => (List.range c).all fun d => decide (dd a b c d ≠ 0)

def z5 : Bool := (List.range 13).all fun a => (List.range a).all fun b =>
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
  Nat.blt e.a 13 && (Nat.blt e.b 13 && (Nat.blt e.c 13 && (Nat.blt e.x 13 && (Nat.blt e.y 13 &&
    Nat.blt e.z 13))))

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

end PG.Sv
