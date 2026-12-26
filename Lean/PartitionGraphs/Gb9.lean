import PartitionGraphs.Gb5
import PartitionGraphs.Gb7
import PartitionGraphs.Gb8

namespace PG.Gb

set_option maxRecDepth 100000

theorem s26 : W4.all (sk 4 (tb 4 T4) 26) = true := by decide +kernel

theorem c26 : ∀ i, i < 26 → gc C4 i < 4 := by decide +kernel

theorem w26 : Ws 4 26 4 (fun t => pt 4 (tb 4 T4) t.1) (fun t => Fin.ofNat 4 (gc C4 t.1)) :=
  cw (tb0 4 T4) c26 a4 s26

theorem k4 : Fintype.card (Z 4) = 6 := by decide +kernel

theorem k5 : Fintype.card (Z 5) = 10 := by decide +kernel

end PG.Gb

namespace PG

theorem pc4 : Pc4 := by
  intro d hd
  rcases Nat.eq_or_lt_of_le hd with e | e
  · subst e
    exact ⟨26, _, _, by norm_num, by norm_num, fun _ => rfl, Gb.w26, fun h => by omega⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt e
    obtain ⟨x, c, a, b⟩ := (Gb.mor Gb.da r).w (by norm_num)
    have := Gb.k4
    exact ⟨_, x, c, by omega, by rw [this]; omega, fun h => by omega, a, fun _ => b⟩

theorem pc5 : Pc5 := by
  intro d hd
  rcases Nat.eq_or_lt_of_le hd with e | e
  · subst e
    obtain ⟨x, c, a⟩ := Gb.db.w (by norm_num)
    exact ⟨40, x, c, by norm_num, by norm_num, a, fun h => by omega⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt e
    obtain ⟨x, c, a, b⟩ := (Gb.mor Gb.db r).w (by norm_num)
    have := Gb.k5
    exact ⟨_, x, c, by omega, by rw [this]; omega, a, fun _ => b⟩

end PG
