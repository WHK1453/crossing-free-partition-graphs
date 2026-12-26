import PartitionGraphs.Ap2
namespace PG.Lines
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def T : List (List ℤ) := [[-1, -100, 200], [-1, 100, -200], [1, -100, -200], [1, 100, 200], [-100, 200, -1], [100, -200, -1], [-100, -200, 1], [100, 200, 1], [200, -1, -100], [-200, -1, 100], [-200, 1, -100], [200, 1, 100]]
def N : List Sr := [⟨0,1,[1000000000000, 0, 0],0⟩,
⟨0,2,[2666666666667, 1333333333333, 666666666667],-1666666666667⟩,
⟨0,3,[2666666666667, -1333333333333, -666666666667],-1666666666667⟩,
⟨0,4,[-666666666667, -2666666666667, -1333333333333],1666666666667⟩,
⟨0,5,[-666666666667, 2666666666667, 1333333333333],1666666666667⟩,
⟨1,2,[-2666666666667, -1333333333333, 666666666667],-1666666666667⟩,
⟨1,3,[-2666666666667, 1333333333333, -666666666667],-1666666666667⟩,
⟨1,4,[666666666667, -2666666666667, 1333333333333],1666666666667⟩,
⟨1,5,[666666666667, 2666666666667, -1333333333333],1666666666667⟩,
⟨2,3,[0, 0, 1000000000000],0⟩,
⟨2,4,[1333333333333, 666666666667, 2666666666667],-1666666666667⟩,
⟨2,5,[-1333333333333, -666666666667, 2666666666667],-1666666666667⟩,
⟨3,4,[-1333333333333, 666666666667, -2666666666667],-1666666666667⟩,
⟨3,5,[1333333333333, -666666666667, -2666666666667],-1666666666667⟩,
⟨4,5,[0, 1000000000000, 0],0⟩]
def q := tb 3 T
def col (i : ℕ) := i / 2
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


def moves := (List.range 12).flatMap fun i =>
  ((List.range 6).filter fun j => j != col i).map fun j => (i,j)
def others (m : ℕ × ℕ) := (List.range 6).filter fun b => b != col m.1 && b != m.2
def coeff (m : ℕ × ℕ) (b : ℕ) := co m.1 (2*m.2) (2*m.2+1) (2*b) (2*b+1)
def trans (m : ℕ × ℕ) (b : ℕ) := decide (coeff m b 0 + coeff m b 1 + coeff m b 2 ≠ 0)
def hits (m : ℕ × ℕ) := (others m).filter fun b =>
  let f := coeff m b
  decide (0 < f 0 * f 1) && decide (0 < f 0 * f 2) &&
    decide (f 0 * f 3 < 0) && decide (f 0 * f 4 < 0)
def row (m : ℕ × ℕ) (b : ℕ) : Rw :=
  let f := fun i => (coeff m b i).natAbs
  ⟨m.1,m.2,b,[(m.1,f 0),(2*m.2,f 1),(2*m.2+1,f 2)],[(2*b,f 3),(2*b+1,f 4)]⟩
def W := moves.flatMap fun m => (hits m).map (row m)
def weight (m : ℕ × ℕ) (b : ℕ) : ℚ :=
  let f := fun i => (coeff m b i).natAbs
  ((min (min (f 0) (f 1)) (min (f 2) (min (f 3) (f 4))) : ℕ) : ℚ) / (wt (row m b).u : ℚ)
def weights (m : ℕ × ℕ) := (hits m).map (weight m)
def best (m : ℕ × ℕ) := (weights m).foldl max 0
theorem totals : moves.length = 60 ∧ W.length = 120 ∧
    (moves.all fun m => (others m).all (trans m)) = true ∧
    (W.all fun w => ok 3 12 6 q col w) = true := by decide +kernel
theorem minima : (moves.flatMap weights).min? = some (1/302) ∧
    (moves.map best).min? = some (1/299) := by decide +kernel
theorem pass : ck 3 12 6 q col W N = true := by decide +kernel
theorem inj : Ap.ij 3 12 q = true := by decide +kernel
theorem pairs : (List.range 6).all (fun a => tw 3 12 q col a (2*a) (2*a+1)) = true := by decide +kernel
end PG.Lines
