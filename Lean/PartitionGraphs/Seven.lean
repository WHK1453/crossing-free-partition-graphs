import PartitionGraphs.EdgeBits
namespace PG.Sv.Seven
def fu : Nat := Nat.sub (Nat.pow 2 (Nat.pow 6 7)) 1

def nt (X : Nat) : Nat := Nat.xor fu X

def at' (l : List Nat) (p a : Nat) : Nat :=
  bif Nat.ble 6 p then U 7 (Nat.sub p 6) a else bif Nat.beq (g l p) a then fu else 0

def eb (l : List Nat) (x y a : Nat) : Nat := Nat.land (at' l x a) (at' l y a)

def rawEq (l : List Nat) (x y : Nat) : Nat :=
  Nat.lor (eb l x y 0) (Nat.lor (eb l x y 1) (Nat.lor (eb l x y 2)
    (Nat.lor (eb l x y 3) (Nat.lor (eb l x y 4) (eb l x y 5)))))

def eq (l : List Nat) (x y : Nat) : Nat :=
  if x < 6 then at' l y (g l x) else if y < 6 then at' l x (g l y) else rawEq [] x y

def ne (l : List Nat) (x y : Nat) : Nat := nt (bif Nat.ble x y then eq l x y else eq l y x)

def qe (l : List Nat) (c : Nat) : Q → Nat
  | .n => 0
  | .c x y z t => Nat.lor (Nat.land (eq l x y) (ne l z c)) (qe l c t)

def qt (l : List Nat) (c : Nat) (q : Q) (t : Nat) : Nat :=
  bif Nat.beq t 0 then 0 else Nat.land t (qe l c q)

def re (l : List Nat) : R → Nat
  | .n => 0
  | .c a b c q t => if eq l a b = 0 then re l t else Nat.lor (qt l a q (Nat.land (eq l a b) (eq l a c))) (re l t)

def rs' (l : List Nat) : List R → Nat
  | [] => 0
  | r :: t => Nat.lor (re l r) (rs' l t)

def ev (l : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | p + 1, a => Nat.lor (ev l p a) (at' l p a)

def tw (l : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | p + 1, a => Nat.lor (tw l p a) (Nat.land (ev l p a) (at' l p a))

def su (l : List Nat) : Nat → Nat
  | 0 => fu
  | a + 1 => Nat.land (su l a) (ev l 13 a)

def n1 (l : List Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => Nat.lor (n1 l p a) (Nat.land (at' l p (a + 1)) (nt (ev l p a)))

def n2 (l : List Nat) : Nat → Nat
  | 0 => 0
  | p + 1 => Nat.lor (n2 l p) (n1 l p 5)

def pe (l : List Nat) : Nat :=
  Nat.land (eq l 0 5) (Nat.land (eq l 1 6) (Nat.land (eq l 7 8) (Nat.land (eq l 9 10)
    (Nat.land (eq l 2 11) (Nat.land (eq l 3 12) (Nat.lor (eq l 0 4) (Nat.lor (eq l 1 4)
      (Nat.lor (eq l 2 4) (Nat.lor (eq l 3 4) (Nat.lor (eq l 4 7) (eq l 4 9)))))))))))

def h2 (i X : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => Nat.lor (h2 i X a) (Nat.land (Nat.shiftLeft X (Nat.mul a (Nat.pow 6 i))) (U 7 i a))

def bd (l : List Nat) : Nat := rs' l D

def va (l : List Nat) : Nat := Nat.land (su l 6) (nt (bd l))

def vc (l : List Nat) : Nat := Nat.land (va l) (nt (n2 l 13))

def pref (l : List ℕ) (p b : ℕ) : List ℕ :=
  let h := Function.update (g l) p b
  [h 0,h 1,h 2,h 3,h 4,h 5]
def shift (l : List ℕ) (i b : ℕ) : ℕ :=
  h2 i (Nat.shiftRight (va l) (b * 6^i)) 6
def dest (l : List ℕ) (p b : ℕ) : ℕ :=
  if p < 6 then va (pref l p b) else shift l (p-6) b
def arcs (p b : ℕ) (l : List ℕ) : ℕ :=
  Nat.land (vc l) (Nat.land (nt (at' l p b)) (dest l p b))
def plusBit (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x = 0 then y :: ys else Nat.xor x y :: plusBit (Nat.land x y) ys
def countBit : List ℕ → List ℕ
  | [] => []
  | x :: xs => plusBit x (countBit xs)
def lanes (l : List ℕ) :=
  (List.range 13).flatMap fun i => (List.range 6).map fun j => arcs i j l
def clip : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: b, i+1 => clip b i
def unionBits : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.lor x (unionBits xs)
def fault (l : List ℕ) :=
  let v := countBit (lanes l)
  let lo := Nat.land (clip v 0) (Nat.land (clip v 1) (clip v 2))
  let small := Nat.lor lo (unionBits (v.drop 3))
  let half := Nat.land (clip v 6) (unionBits (v.take 6))
  let big := Nat.lor half (unionBits (v.drop 7))
  Nat.land (vc l) (Nat.lor (Nat.land (nt (pe l)) (nt small)) big)
end PG.Sv.Seven
