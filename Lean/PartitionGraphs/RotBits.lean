import PartitionGraphs.EdgeBits
namespace PG.Sv
def rot (i : Nat) := bif Nat.blt i 5 then Nat.add i 5 else
  bif Nat.blt i 10 then Nat.sub i 5 else i
def qr (l : List Nat) (c : Nat) : Q → Nat
  | .n => 0
  | .c x y z t => Nat.lor (Nat.land (eq l (rot x) (rot y)) (ne l (rot z) (rot c))) (qr l c t)
def qtr (l : List Nat) (c : Nat) (q : Q) (t : Nat) : Nat :=
  bif Nat.beq t 0 then 0 else Nat.land t (qr l c q)
def rr (l : List Nat) : R → Nat
  | .n => 0
  | .c a b c q t => Nat.lor (qtr l a q (Nat.land (eq l (rot a) (rot b)) (eq l (rot a) (rot c)))) (rr l t)
def badr (l : List Nat) : List R → Nat
  | [] => 0
  | r :: t => Nat.lor (rr l r) (badr l t)
def vr (l : List Nat) := Nat.land (su l 6) (nt (badr l D))
def valMask (r : Bool) (l : List Nat) := if r then vr l else va l
def am (r : Bool) (i b : Nat) (l : List Nat) :=
  let v := valMask r l
  Nat.land (Nat.land v (nt (n2 l 13))) (Nat.land (nt (at' l (5+i) b))
    (h2 i (Nat.shiftRight v (b * 6^i)) 6))
def result (r : Bool) (l : List Nat) :=
  ((List.range (if r then 5 else 8)).map fun i =>
    ((List.range 6).map fun b => pc (am r i b l)).sum).sum
end PG.Sv
