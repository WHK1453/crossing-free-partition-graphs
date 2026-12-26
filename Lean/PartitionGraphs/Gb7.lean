import PartitionGraphs.Gb3
import PartitionGraphs.Gb6

namespace PG.Gb

def en (L : List (List ℤ)) (i b : ℕ) : ℤ := (L.getD i []).getD b 0

def fc (k : ℕ) [NeZero k] (L : List ℕ) (i : ℕ) : Fin k := Fin.ofNat k (L.getD i 0)

theorem da : Cd 4 4 30 :=
  ⟨Fin 30, inferInstance, _, _, _, _, _, _, _, Fintype.card_fin 30,
    ofi (m := 4) (fun t b => en Pa t.1 b.1) (fun t => fc 4 Ca t.1) (fun t => fc 4 Oa t.1)
      (fun t => fc 4 Ra t.1) (fun t => Aa.getD t.1 0) Ma Qa
      (fun i j b => en Fa (4 * i.1 + j.1) b.1) (fun i j b => en Na (4 * i.1 + j.1) b.1)
      (fun i j => en Fa (4 * i.1 + j.1) 4) (fun t b => en Ua t.1 b.1) (fun t => en Ua t.1 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)⟩

theorem db : Cd 3 5 40 :=
  ⟨Fin 40, inferInstance, _, _, _, _, _, _, _, Fintype.card_fin 40,
    ofi (m := 3) (fun t b => en Pb t.1 b.1) (fun t => fc 5 Cb t.1) (fun t => fc 5 Ob t.1)
      (fun t => fc 5 Rb t.1) (fun t => Ab.getD t.1 0) Mb Qb
      (fun i j b => en Fb (5 * i.1 + j.1) b.1) (fun i j b => en Nb (5 * i.1 + j.1) b.1)
      (fun i j => en Fb (5 * i.1 + j.1) 3) (fun t b => en Ub t.1 b.1) (fun t => en Ub t.1 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)⟩

end PG.Gb
