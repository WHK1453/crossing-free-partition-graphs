import PartitionGraphs.Ga2

namespace PG.Ga

noncomputable section

theorem su {n N : ℕ} {M : Type*} [AddCommMonoid M] {g : Fin N → Fin n} {r : Fin n → Fin N}
    (h : ∀ a, g (r a) = a) (F : Fin n → M) :
    ∑ s, (if r (g s) = s then F (g s) else 0) = ∑ a, F a := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' g r ?_ ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_univ _
  · intro a _
    rw [Finset.mem_filter, h]
    exact ⟨Finset.mem_univ _, rfl⟩
  · intro s hs
    exact (Finset.mem_filter.1 hs).2
  · intro a _
    exact h a
  · intro s _
    rfl

theorem dw {d n N k : ℕ} {x : Fin n → E d} {c : Fin n → Fin k} (h : Ws d n k x c)
    {g : Fin N → Fin n} {r : Fin n → Fin N} (gr : ∀ a, g (r a) = a) {t0 : Fin n}
    (h0 : ∃ s, s ≠ t0 ∧ c s = c t0) (hg : ∀ s s', s ≠ s' → g s = g s' → g s = t0) :
    Ws d N k (x ∘ g) (c ∘ g) := by
  classical
  refine ⟨fun i => ?_, fun i j n => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h.a i
    exact ⟨r a, by rw [Function.comp_apply, gr, ha]⟩
  · obtain ⟨f, e, p, q⟩ := h.b i j n
    exact ⟨f, e, fun t => p (g t), fun t => q (g t)⟩
  · rintro t j tj ⟨s, st, sc⟩
    have h1 : ∃ s, s ≠ g t ∧ c s = c (g t) := by
      by_cases e : g s = g t
      · rw [hg t s st.symm e.symm]
        exact h0
      · exact ⟨g s, e, sc⟩
    obtain ⟨b, u, v, bj, u0, v0, us, vs, u1, v1, uv, sp⟩ := h.c (g t) j tj h1
    let q : Fin n → Fin N := fun a => if a = g t then t else r a
    have gq : ∀ a, g (q a) = a := by
      intro a
      by_cases e : a = g t
      · simp [q, e]
      · simp [q, e, gr]
    have qt : q (g t) = t := by simp [q]
    have z : ∀ w : Fin n → ℝ, ∀ s, (if q (g s) = s then w (g s) else 0) ≠ 0 →
        q (g s) = s ∧ w (g s) ≠ 0 := by
      intro w s p
      by_cases e : q (g s) = s
      · rw [ite_eq_left e] at p
        exact ⟨e, p⟩
      · rw [ite_eq_right e] at p
        exact absurd rfl p
    have ss : ∀ w : Fin n → ℝ, ∑ s, (if q (g s) = s then w (g s) else 0) • (x ∘ g) s =
        ∑ a, w a • x a := by
      intro w
      rw [← su gq fun a => w a • x a]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases e : q (g s) = s
      · rw [ite_eq_left e, ite_eq_left e]
        rfl
      · rw [ite_eq_right e, ite_eq_right e, zero_smul]
    refine ⟨b, fun s => if q (g s) = s then u (g s) else 0,
      fun s => if q (g s) = s then v (g s) else 0, bj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s
      dsimp only
      split_ifs
      · exact u0 _
      · exact le_rfl
    · intro s
      dsimp only
      split_ifs
      · exact v0 _
      · exact le_rfl
    · intro s p
      obtain ⟨p1, p2⟩ := z u s p
      rcases us _ p2 with e | e
      · left
        rw [← p1, e, qt]
      · exact Or.inr e
    · intro s p
      obtain ⟨_, p2⟩ := z v s p
      obtain ⟨e, e'⟩ := vs _ p2
      exact ⟨fun l => e (by rw [l]), e'⟩
    · rw [su gq u, u1]
    · rw [su gq v, v1]
    · rw [ss u, ss v, uv]
    · rw [← sp]
      congr 1
      ext y
      constructor
      · rintro ⟨s, p, rfl⟩
        rcases p with p | p
        · exact ⟨g s, Or.inl (z u s p).2, rfl⟩
        · exact ⟨g s, Or.inr (z v s p).2, rfl⟩
      · rintro ⟨a, p, rfl⟩
        refine ⟨q a, ?_, by rw [Function.comp_apply, gq]⟩
        show (if q (g (q a)) = q a then u (g (q a)) else 0) ≠ 0 ∨
          (if q (g (q a)) = q a then v (g (q a)) else 0) ≠ 0
        rw [gq, ite_eq_left rfl, ite_eq_left rfl]
        exact p

theorem dc {n N k : ℕ} {c : Fin n → Fin k} {g : Fin N → Fin n} {r : Fin n → Fin N}
    (gr : ∀ a, g (r a) = a) {t0 : Fin n} (h0 : ∃ s, s ≠ t0 ∧ c s = c t0)
    (hg : ∀ s s', s ≠ s' → g s = g s' → g s = t0) (i : Fin k) :
    (Finset.univ.filter fun t => (c ∘ g) t = i).card = 1 ↔
      (Finset.univ.filter fun t => c t = i).card = 1 := by
  classical
  by_cases e : i = c t0
  · subst e
    obtain ⟨s, s1, s2⟩ := h0
    have a : 1 < (Finset.univ.filter fun t => c t = c t0).card :=
      Finset.one_lt_card.2 ⟨s, by simp [s2], t0, by simp, s1⟩
    have b : 1 < (Finset.univ.filter fun t => (c ∘ g) t = c t0).card :=
      Finset.one_lt_card.2 ⟨r s, by simp [gr, s2], r t0, by simp [gr], fun q => s1 (by
        rw [← gr s, q, gr])⟩
    constructor <;> intro q <;> omega
  · have q : (Finset.univ.filter fun t => (c ∘ g) t = i).card =
        (Finset.univ.filter fun t => c t = i).card := by
      refine Finset.card_bij (fun s _ => g s) ?_ ?_ ?_
      · intro s hs
        simpa using hs
      · intro s hs s' _ p
        by_contra l
        have m : c (g s) = i := by simpa using hs
        rw [hg s s' l p] at m
        exact e m.symm
      · intro a ha
        refine ⟨r a, ?_, gr a⟩
        simpa [gr] using ha
    rw [q]

theorem du {d n k N : ℕ} {x : Fin n → E d} {c : Fin n → Fin k} (kn : k < n) (nN : n ≤ N)
    (h : Ws d n k x c) : ∃ (y : Fin N → E d) (e : Fin N → Fin k), Ws d N k y e ∧
      (Lz d n k x c → Lz d N k y e) ∧
      (Finset.univ.filter fun i => (Finset.univ.filter fun t => e t = i).card = 1).card =
        (Finset.univ.filter fun i => (Finset.univ.filter fun t => c t = i).card = 1).card := by
  obtain ⟨t0, s, ne, q⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simpa using kn)
  have h0 : ∃ s, s ≠ t0 ∧ c s = c t0 := ⟨s, ne.symm, q.symm⟩
  let g : Fin N → Fin n := fun s => if l : (s : ℕ) < n then ⟨s, l⟩ else t0
  let r : Fin n → Fin N := fun a => ⟨a, a.2.trans_le nN⟩
  have gr : ∀ a, g (r a) = a := by
    intro a
    simp [g, r]
  have hg : ∀ s s', s ≠ s' → g s = g s' → g s = t0 := by
    intro s s' l p
    by_cases a : (s : ℕ) < n
    · by_cases b : (s' : ℕ) < n
      · simp only [g, dite_eq_left a, dite_eq_left b, Fin.mk.injEq] at p
        exact absurd (Fin.ext p) l
      · rw [p]
        simp only [g, dite_eq_right b]
    · simp only [g, dite_eq_right a]
  refine ⟨x ∘ g, c ∘ g, dw h gr h0 hg, ?_, ?_⟩
  · rintro ⟨e, e0, w⟩
    refine ⟨e, e0, fun i j n => ?_⟩
    obtain ⟨f, b, z, p, q⟩ := w i j n
    exact ⟨f, b, z, fun t => p (g t), fun t => q (g t)⟩
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact dc gr h0 hg i

end

end PG.Ga
