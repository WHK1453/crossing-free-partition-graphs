import PartitionGraphs.Pl3

namespace PG.Pl

noncomputable section

theorem sg_c (q : ℤ) : sg q = 1 ∨ sg q = -1 := by
  unfold sg
  split_ifs <;> simp

theorem nn {S : Finset (E 2)} {p : E 2} (g : Gn S p) (c : 2 ≤ S.card) {x : E 2} (hx : x ∈ S) :
    -(x - p) + p ∉ S := by
  intro h
  by_cases e : x = -(x - p) + p
  · apply gp g c x hx
    funext i
    have := congrFun e i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at this
    linarith
  · refine dz g hx h e ?_
    rw [add_sub_cancel_right, dt_n, dt_z, neg_zero]

theorem ge {S : Finset (E 2)} {p : E 2} (g : Gn S p) (c : 2 ≤ S.card) :
    ∃ u, Ge S p S.card u := by
  have n2 : (2 : ℤ) ≤ S.card := by exact_mod_cast c
  obtain ⟨a, a1, a2⟩ := ha (gp g c)
  let K : E 2 → ℝ := fun x => lb a (x - p) / la a (x - p)
  have i : ∀ x ∈ S, ∀ y ∈ S, K x = K y → x = y := by
    intro x hx y hy e
    by_contra n
    have e' : lb a (x - p) / la a (x - p) = lb a (y - p) / la a (y - p) := e
    rw [div_eq_div_iff (a1 x hx) (a1 y hy)] at e'
    have h : (a 0 ^ 2 + a 1 ^ 2) * dt (x - p) (y - p) = 0 := by
      have : (a 0 ^ 2 + a 1 ^ 2) * dt (x - p) (y - p) =
          la a (x - p) * lb a (y - p) - lb a (x - p) * la a (y - p) := by
        simp only [dt_e, la, lb]
        ring
      rw [this]
      linarith
    rcases mul_eq_zero.1 h with h | h
    · have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      apply a1 x hx
      rw [la, h0, h1]
      ring
    · exact dz g hx hy n h
  obtain ⟨e, e1, e2, e3⟩ := en (Finset.card_pos.1 (by omega)) K i
  let w : ℤ → E 2 := fun r => if 0 < la a (e r - p) then e r - p else -(e r - p)
  have wc : ∀ r, w r = e r - p ∨ w r = -(e r - p) := by
    intro r
    show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
    split_ifs <;> simp
  have l1 : ∀ v, la a (-v) = -la a v := by
    intro v
    simp only [la, Pi.neg_apply]
    ring
  have l2 : ∀ v, lb a (-v) = -lb a v := by
    intro v
    simp only [lb, Pi.neg_apply]
    ring
  have w1 : ∀ r : ℤ, 0 ≤ r → r < S.card → 0 < la a (w r) := by
    intro r r0 r1
    show 0 < la a (if _ then _ else _)
    split_ifs with h
    · exact h
    · rw [l1]
      have := lt_of_le_of_ne (not_lt.1 h) (a1 _ (e1 r r0 r1))
      linarith
  have w2 : ∀ r, lb a (w r) / la a (w r) = K (e r) := by
    intro r
    rcases wc r with h | h
    · rw [h]
    · rw [h, l1, l2, neg_div_neg_eq]
  have G : Go S.card fun j => sg (j / S.card) • w (j % S.card) := by
    refine gb (by omega) w fun r s r0 rs s1 => ?_
    refine dk (w1 r r0 (by omega)) (w1 s (by omega) s1) ?_
    rw [w2, w2]
    exact e2 r s r0 rs s1
  obtain ⟨u, hu⟩ : ∃ u : ℤ → E 2, u = fun j => sg (j / S.card) • w (j % S.card) := ⟨_, rfl⟩
  rw [← hu] at G
  have u0 : ∀ j : ℤ, 0 ≤ j → j < S.card → u j = w j := by
    intro j j0 j1
    rw [hu]
    show sg (j / S.card) • w (j % S.card) = w j
    rw [Int.ediv_eq_zero_of_lt j0 j1, Int.emod_eq_of_lt j0 j1]
    simp [sg]
  have uc : ∀ t, ∃ x ∈ S, u t = x - p ∨ u t = -(x - p) := by
    intro t
    refine ⟨e (t % S.card), e1 _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)), ?_⟩
    rw [hu]
    show sg (t / S.card) • w (t % S.card) = _ ∨ sg (t / S.card) • w (t % S.card) = _
    rcases sg_c (t / S.card) with h | h <;> rcases wc (t % S.card) with h' | h' <;>
      rw [h, h'] <;> simp
  have X : ∀ x ∈ S, ∃ t, u t = x - p := by
    intro x hx
    obtain ⟨r, r0, r1, r2⟩ := e3 x hx
    rcases wc r with h | h
    · exact ⟨r, by rw [u0 r r0 r1, h, r2]⟩
    · exact ⟨r + S.card, by rw [G.o, u0 r r0 r1, h, r2, neg_neg]⟩
  refine ⟨u, G, X, fun t => ?_, ?_⟩
  · rw [G.o]
    obtain ⟨x, hx, h | h⟩ := uc t
    · rw [h, sub_add_cancel]
      exact ⟨fun z => absurd z (nn g c hx), fun z => absurd hx z⟩
    · rw [h, neg_neg, sub_add_cancel]
      exact ⟨fun _ => nn g c hx, fun _ => hx⟩
  · rcases a2 with a2 | a2
    · refine Or.inr fun t t0 t1 => ?_
      have : w t = e t - p := by
        show (if _ then _ else _) = _
        rw [ite_eq_left (a2 _ (e1 t t0 t1))]
      rw [u0 t t0 t1, this, sub_add_cancel]
      exact e1 t t0 t1
    · left
      intro m
      by_contra N
      push Not at N
      refine a2 ⟨fo u (m + S.card), fun x hx => ?_⟩
      obtain ⟨t, ht⟩ := X x hx
      obtain ⟨q, q1, q2⟩ := sh (by omega : (1 : ℤ) ≤ S.card) t m
      rw [← ht, ← G.q t q]
      refine G.f n2 ?_ (by linarith)
      by_contra z
      have := N _ (by rw [G.q, ht, sub_add_cancel]; exact hx) q1
      omega

end

end PG.Pl
