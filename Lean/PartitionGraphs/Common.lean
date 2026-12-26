import PartitionGraphs.Whole
namespace PG
open Ga
def PgBoth : Prop :=
  ∀ (d n k N : ℕ) (x : Fin n → E d) (c : Fin n → Fin k), 2 ≤ d → 2 ≤ k → k < n → n ≤ N →
    Ws d n k x c → Lz d n k x c →
    ∃ (S : Finset (E d)) (p : E d), S.card = N ∧ Gq S ∧ Gn S p ∧
      ∃ (P : Vx S k) (r : Rd p P.val), (Gp S k p).IsIsolated ⟨P,r⟩ ∧
      (Gr S k).IsIsolated ⟨P,p,r⟩ ∧ ¬(Gp S k p).Connected ∧ ¬(Gr S k).Connected

theorem pgBoth (h : Psc) : PgBoth := by
  intro d n k N x c d2 k2 kn nN hw hl
  obtain ⟨y, e, w, lz, _⟩ := du kn nN hw
  obtain ⟨p0, z⟩ := zc (lz hl)
  obtain ⟨l, q, l0, _, zq, qg, qi, pi, P, P1, iP⟩ :=
    cr (by omega) Fin.succ (Fin.succ_injective N) (Fin.cons p0 y) w _ (zo z)
  have qi' : Function.Injective (q ∘ Fin.succ) := qi.comp (Fin.succ_injective N)
  obtain ⟨T, t1, t2, t3, t4⟩ := ts k2 (kn.trans_le nN) qi' e
  have g := gz d2 q qg
  have pS : q 0 ∉ Finset.univ.image (q ∘ Fin.succ) := by
    intro m
    obtain ⟨s, _, r⟩ := Finset.mem_image.1 m
    exact Fin.succ_ne_zero s (qi r)
  obtain ⟨Q, Q1, rQ, Q2⟩ := h d _ T (q 0) g pS t1 t3
  rw [t2] at Q1
  have n : P ≠ ⟨Q, Q1⟩ := by
    intro g
    apply t4
    rw [← P1, g]
    exact Q2
  have rP : Rd (q 0) P.1 := by
    rw [P1]
    intro A a B b ab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 a
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 b
    obtain ⟨f, u, v⟩ := zq i j fun r => ab (by rw [r])
    have ev : ∀ t : Fin N, f ((l • q) t.succ - (l • q) 0) = (l • f) (q t.succ - q 0) := by
      intro t
      rw [LinearMap.smul_apply, ← map_smul, smul_sub]
      rfl
    refine ⟨l • f, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨t, a, rfl⟩ := pt_m.1 hz
      have := u t a
      rw [ev] at this
      exact this
    · obtain ⟨t, a, rfl⟩ := pt_m.1 hz
      have := v t a
      rw [ev] at this
      exact this
  have j : ∀ w, ¬(G (Finset.univ.image (q ∘ Fin.succ)) k).Adj P w := iP
  have i1 : (Gp (Finset.univ.image (q ∘ Fin.succ)) k (q 0)).IsIsolated ⟨P, rP⟩ := by
    show ∀ w, ¬(Gp (Finset.univ.image (q ∘ Fin.succ)) k (q 0)).Adj ⟨P, rP⟩ w
    intro w a
    exact j w.1 a
  have i2 : (Gr (Finset.univ.image (q ∘ Fin.succ)) k).IsIsolated ⟨P, q 0, rP⟩ := by
    show ∀ w, ¬(Gr (Finset.univ.image (q ∘ Fin.succ)) k).Adj ⟨P, q 0, rP⟩ w
    intro w a
    exact j w.1 a
  refine ⟨Finset.univ.image (q ∘ Fin.succ), q 0, ?_, gg Fin.succ q qg, g,
    P, rP, i1, i2, nc i1 (Q := ⟨⟨Q, Q1⟩, rQ⟩) fun e => n (congrArg Subtype.val e),
    nc i2 (Q := ⟨⟨Q, Q1⟩, q 0, rQ⟩) fun e => n (congrArg Subtype.val e)⟩
  rw [Finset.card_image_of_injective _ qi', Finset.card_univ, Fintype.card_fin]

theorem qBoth (g : PgBoth) (a : Pc4) (b : Pc5) (e : Pc6) (d k : ℕ)
    (h : (4 ≤ d ∧ 5 ≤ k) ∨ (5 ≤ d ∧ k = 4)) :
    ∃ (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ), k + 2 ≤ S.card ∧ Gq S ∧ Gn S p ∧
      ∃ (P : Vx S k) (r : Rd p P.val), (Gp S k p).IsIsolated ⟨P,r⟩ ∧
      (Gr S k).IsIsolated ⟨P,p,r⟩ ∧ ¬(Gp S k p).Connected ∧ ¬(Gr S k).Connected := by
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

theorem h5Full (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) (h : ¬Uf d k ∨ ¬Ur d k) :
    ∃ (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ), k + 2 ≤ S.card ∧ Gq S ∧ Gn S p ∧
      ∃ (P : Vx S k) (r : Rd p P.val), (Gp S k p).IsIsolated ⟨P,r⟩ ∧
      (Gr S k).IsIsolated ⟨P,p,r⟩ ∧ ¬(Gp S k p).Connected ∧ ¬(Gr S k).Connected := by
  have h' : ¬(d = 2 ∨ d = 3 ∨ k ≤ 3 ∨ (d = 4 ∧ k = 4)) := by
    intro t
    rcases h with h | h
    · exact h ((h2 d k hd hk).2 t)
    · exact h ((h3 d k hd hk).2 t)
  exact qBoth (pgBoth psc) pc4 pc5 pc6 d k (by omega)

end PG
