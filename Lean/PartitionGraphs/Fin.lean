import PartitionGraphs.Com

namespace PG

theorem q13 (g : Pg1) (a : Pc4) (b : Pc5) (e : Pc6) : P13 := by
  intro d k n h
  rcases h with ⟨h, i, j⟩ | ⟨h, i, j⟩ | ⟨h, i, j⟩
  · subst h
    obtain ⟨m, x, c, u, v, _, w, _⟩ := a d i
    obtain ⟨S, s1, s2, s3, s4, P, s5, _⟩ := g d m 4 n x c (by omega) (by omega) u (by omega) w
    exact ⟨S, s1, s2, s3, by omega, ⟨P, s5⟩, s4⟩
  · subst h
    obtain ⟨m, x, c, u, v, w, _⟩ := b d i
    obtain ⟨S, s1, s2, s3, s4, P, s5, _⟩ := g d m 5 n x c (by omega) (by omega) u (by omega) w
    exact ⟨S, s1, s2, s3, by omega, ⟨P, s5⟩, s4⟩
  · obtain ⟨x, c, w, _⟩ := e d k i h
    obtain ⟨S, s1, s2, s3, s4, P, s5, _⟩ :=
      g d _ k n x c (by omega) (by omega) (by omega) j w
    exact ⟨S, s1, s2, s3, by omega, ⟨P, s5⟩, s4⟩

theorem q26 (g : Pg1) (a : Pc4) : P26 := by
  intro n h
  obtain ⟨m, x, c, u, _, v, w, _⟩ := a 4 le_rfl
  have v' := v rfl
  obtain ⟨S, s1, s2, s3, s4, P, s5, _⟩ := g 4 m 4 n x c (by omega) (by omega) u (by omega) w
  exact ⟨S, s1, s2, s3, by omega, ⟨P, s5⟩, s4⟩

theorem q72 (g : Pg1) (a : Pc7) : P72 := by
  intro d k n h i j
  obtain ⟨x, c, w, v⟩ := a d k h i
  obtain ⟨S, s1, s2, s3, s4, P, s5, s6⟩ :=
    g d _ k n x c (by omega) (by omega) (by omega) j w
  exact ⟨S, s1, s2, s3, s4, P, s5, by rw [s6, v]⟩

theorem q81 (g : Pg2) (a : Pc4) (b : Pc5) (e : Pc6) (d k : ℕ)
    (h : (4 ≤ d ∧ 5 ≤ k) ∨ (5 ≤ d ∧ k = 4)) :
    ∃ (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ), k + 2 ≤ S.card ∧ Gq S ∧ Gn S p ∧
      ((∃ P, (Gp S k p).IsIsolated P) ∧ ¬(Gp S k p).Connected) ∧
      (∃ P, (Gr S k).IsIsolated P) ∧ ¬(Gr S k).Connected := by
  have t : ∃ (m : ℕ) (x : Fin m → E d) (c : Fin m → Fin k), k < m ∧ Ws d m k x c ∧
      Lz d m k x c := by
    rcases h with ⟨i, j⟩ | ⟨i, j⟩
    · rcases Nat.eq_or_lt_of_le j with r | r
      · subst r
        obtain ⟨m, x, c, u, _, w, z⟩ := b d (by omega)
        exact ⟨m, x, c, u, w, z i⟩
      · obtain ⟨x, c, w, z⟩ := e d k (by omega) r
        exact ⟨_, x, c, by omega, w, z i⟩
    · subst j
      obtain ⟨m, x, c, u, _, _, w, z⟩ := a d (by omega)
      exact ⟨m, x, c, u, w, z i⟩
  obtain ⟨m, x, c, u, w, z⟩ := t
  obtain ⟨S, p, s1, s2⟩ := g d m k (m + 2) x c (by omega) (by omega) u (by omega) w z
  exact ⟨S, p, by omega, s2⟩

theorem q810 (g : Pg2) (a : Pc4) (b : Pc5) (e : Pc6) : P810 := by
  intro d k h
  obtain ⟨S, p, s1, s2⟩ := q81 g a b e d k h
  exact ⟨S, p, by omega, s2⟩

theorem q811 (g : Pg2) (a : Pc4) (b : Pc5) (e : Pc6) (h : P811a) (f : P88) (r : P89) :
    P811 := by
  refine ⟨h, fun d hd => ?_⟩
  obtain ⟨S, p, s1, s2, s3, ⟨_, s4⟩, _, s5⟩ :=
    q81 g a b e d (if d = 4 then 5 else 4) (by split_ifs <;> omega)
  have k4 : 4 ≤ (if d = 4 then 5 else 4) := by split_ifs <;> omega
  obtain ⟨t1, t2⟩ := h d S (by omega) (by omega)
  exact ⟨S, p, s2, s3, f.1 d 2 (by omega) le_rfl (by omega) S p (by omega) s3,
    r d 2 (by omega) le_rfl (by omega) S (by omega), s4, s5, by omega, t1 p s3, t2⟩

end PG
