import PartitionGraphs.Ap5

namespace PG.Ap

def wk (m n k : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (W : List Rw) (D : List ℕ) : Bool :=
  (List.range n).all fun i => (List.range k).all fun j => decide (c i = j) ||
    W.any fun w => decide (w.i = i) && (decide (w.j = j) && (ok m n k q c w &&
      (w.u.all (fun e => decide (e.1 = w.i) || (decide (e.1 < n) && !decide (e.1 ∈ D))) &&
        w.v.all fun e => decide (e.1 < n) && !decide (e.1 ∈ D))))

def ar (A : List Ar) : List (ℕ × ℕ) := A.map fun a => (a.t, a.r)

theorem wk_s {d n k : ℕ} {q : ℕ → ℕ → ℤ} {c : ℕ → ℕ} {U : Finset ℕ} {W : List Rw} {D : List ℕ}
    (h0 : ∀ i t, d ≤ t → q i t = 0) (h : wk d n k q c W D = true)
    (g : ∀ i, i < n → i ∉ D → i ∈ U) : ∀ i, i < n → ∀ j, j < k → c i ≠ j → ∃ b, b < k ∧ b ≠ j ∧
      ¬Disjoint (hu (insert (pt d q i) (pu d q c U j)))
        (hu ((pu d q c U b).erase (pt d q i))) := by
  intro i hi j hj e
  simp only [wk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h i hi j hj with r | ⟨w, _, g1, g2, g3, g4, g5⟩
  · exact absurd r e
  · obtain ⟨u, v, t⟩ := ok_u (U := U) h0 g3
      (fun x hx => (g4 x hx).imp id fun y => g _ y.1 y.2) fun x hx => g _ (g5 x hx).1 (g5 x hx).2
    rw [g1, g2] at t
    rw [g2] at u
    exact ⟨w.b, v, u, t⟩

theorem md' {d n k : ℕ} {T : List (List ℤ)} {C : List ℕ} {W : List Rw} {N : List Sr}
    {D : List ℕ} {x0 y0 x1 y1 : ℕ} (hk : 1 < k)
    (h1 : ij d n (tb d T) = true) (h2 : sb d n k (tb d T) (gc C) N = true)
    (h3 : wk d n k (tb d T) (gc C) W D = true)
    (z0 : x0 < n ∧ y0 < n ∧ x0 ∉ D ∧ y0 ∉ D ∧ gc C x0 = 0 ∧ gc C y0 = 0 ∧ x0 ≠ y0)
    (z1 : x1 < n ∧ y1 < n ∧ x1 ∉ D ∧ y1 ∉ D ∧ gc C x1 = 1 ∧ gc C y1 = 1 ∧ x1 ≠ y1)
    (U : Finset ℕ) (u : U ⊆ Finset.range n) (e : ∀ a, a < k → ∃ i ∈ U, gc C i = a)
    (r : ∀ i, i < n → i ∉ D → i ∈ U) :
    ∃ P : Vx (U.image (pt d (tb d T))) k,
      P.1 = (Finset.range k).image (pu d (tb d T) (gc C) U) ∧
      (G (U.image (pt d (tb d T))) k).IsIsolated P ∧ ∃ Q, P ≠ Q := by
  have i' := ij_s h1 u
  obtain ⟨ck, S⟩ := sb_s h2
  have w := wk_s (U := U) (tb0 d T) h3 r
  have cd : ∀ {x y a : ℕ}, x < n ∧ y < n ∧ x ∉ D ∧ y ∉ D ∧ gc C x = a ∧ gc C y = a ∧ x ≠ y →
      1 < (pu d (tb d T) (gc C) U a).card := by
    rintro x y a ⟨a1, a2, a3, a4, a5, a6, a7⟩
    exact Finset.one_lt_card.2 ⟨_, pu_m.2 ⟨x, r x a1 a3, a5, rfl⟩, _,
      pu_m.2 ⟨y, r y a2 a4, a6, rfl⟩, fun z => a7 (i' x (r x a1 a3) y (r y a2 a4) z)⟩
  exact is_u hk e (fun i hi => ck i (Finset.mem_range.1 (u hi)))
    (fun a ha b hb h => sp_m (S a ha b hb h) (pu_pa u a) (pu_pa u b))
    (fun i hi => w i (Finset.mem_range.1 (u hi))) (cd z0) (cd z1)

theorem mn {d n k : ℕ} {T : List (List ℤ)} {C : List ℕ} {W : List Rw} {N : List Sr}
    {A : List Ar} {l B : List (ℕ × ℕ)} {M : List Se} {D : List ℕ} {x y x0 y0 x1 y1 : ℕ} (hk : 1 < k)
    (h1 : ij d n (tb d T) = true) (h2 : sb d n k (tb d T) (gc C) N = true)
    (h3 : wk d n k (tb d T) (gc C) W D = true)
    (h4 : (A.all fun a => ao d n k (tb d T) (gc C) a) = true)
    (h5 : cy n (gc C) D B x y l M = true) (h6 : B = ar A)
    (z0 : x0 < n ∧ y0 < n ∧ x0 ∉ D ∧ y0 ∉ D ∧ gc C x0 = 0 ∧ gc C y0 = 0 ∧ x0 ≠ y0)
    (z1 : x1 < n ∧ y1 < n ∧ x1 ∉ D ∧ y1 ∉ D ∧ gc C x1 = 1 ∧ gc C y1 = 1 ∧ x1 ≠ y1)
    (U : Finset ℕ) (u : U ⊆ Finset.range n) (e : ∀ a, a < k → ∃ i ∈ U, gc C i = a)
    (g : k < U.card) : Ri T C d k U ↔ ∀ i, i < n → i ∉ D → i ∈ U := by
  obtain ⟨ck, _⟩ := sb_s h2
  unfold Ri
  rw [pt_pu, xp_pt]
  constructor
  · intro I
    refine cy_s h5 u ck (fun f hf => ?_) g
    obtain ⟨a, ha, r⟩ := List.mem_map.1 (by rw [h6] at hf; exact hf)
    rw [← r]
    rintro ht ⟨s, hs, st, cs⟩
    exact ar_s (List.all_eq_true.1 h4 a ha) h2 h1 u e ht hs st cs I
  · intro r
    obtain ⟨P, p1, p2, _⟩ := md' hk h1 h2 h3 z0 z1 U u e r
    exact ⟨P, p1, p2⟩

end PG.Ap
