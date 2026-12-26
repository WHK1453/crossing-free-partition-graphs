import PartitionGraphs.Sv14
namespace PG.Sv
def pref (l : List ℕ) (p b : ℕ) : List ℕ :=
  let h := Function.update (g l) p b
  [h 0,h 1,h 2,h 3,h 4]
def shift (l : List ℕ) (i b : ℕ) : ℕ :=
  h2 i (Nat.shiftRight (va l) (b * 6^i)) 6
def dest (l : List ℕ) (p b : ℕ) : ℕ :=
  if p < 5 then va (pref l p b) else shift l (p-5) b
def arcs (p b : ℕ) (l : List ℕ) : ℕ :=
  Nat.land (vc l) (Nat.land (nt (at' l p b)) (dest l p b))
def total (l : List ℕ) : ℕ := ((List.range 13).map fun p =>
  ((List.range 6).map fun b => pc (arcs p b l)).sum).sum
end PG.Sv
