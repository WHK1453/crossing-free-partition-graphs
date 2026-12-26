import PartitionGraphs.Sv14
import PartitionGraphs.Lift

namespace PG.Sv

noncomputable section

variable {f h : ℕ → ℕ}

theorem pt' (l : ∀ p, f p < 6) (e : Pf f = Pf h) (p : Pe f) : Pe h := by
  have k : ∀ {i j}, i < 13 → j < 13 → f i = f j → h i = h j := fun hi hj r => kf l e hi hj r
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := p
  refine ⟨k (by omega) (by omega) p1, k (by omega) (by omega) p2, k (by omega) (by omega) p3,
    k (by omega) (by omega) p4, k (by omega) (by omega) p5, k (by omega) (by omega) p6, ?_⟩
  rcases p7 with p | p | p | p | p | p
  · exact Or.inl (k (by omega) (by omega) p)
  · exact Or.inr (Or.inl (k (by omega) (by omega) p))
  · exact Or.inr (Or.inr (Or.inl (k (by omega) (by omega) p)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (k (by omega) (by omega) p))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (k (by omega) (by omega) p)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (k (by omega) (by omega) p)))))

def A1 : Set (Vx S 6) := {P | ∃ f : ℕ → ℕ, (∀ p, f p < 6) ∧ Pe f ∧ Pf f = P.1}

def A2 : Set (Vx S 6) := {P | ∃ f : ℕ → ℕ, (∀ p, f p < 6) ∧ ¬Pe f ∧ Pf f = P.1}

theorem x1 : A1.ncard = 3 := by
  rw [nu Pe (fun l => Nat.land (vc l) (pe l))
    (fun l f y => by rw [t_l, c_b y, p_b y]) (fun f h l _ e p => pt' l e p) A1 fun P => Iff.rfl,
    ← L4]
  unfold L
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e he => (ck_s (wa e he)).2.1)

theorem x2 : A2.ncard = 3217256 := by
  rw [nu (fun f => ¬Pe f) (fun l => Nat.land (vc l) (nt (pe l)))
    (fun l f y => by rw [t_l, c_b y, t_n y, p_b y])
    (fun f h _ l' e p q => p (pt' l' e.symm q)) A2 fun P => Iff.rfl, ← L5]
  unfold L
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e he => (ck_s (wa e he)).2.2)

theorem x3 (P : Vx S 6) : P ∈ A1 ∨ P ∈ A2 := by
  obtain ⟨f, l, _, e⟩ := ef P.2
  by_cases p : Pe f
  · exact Or.inl ⟨f, l, p, e⟩
  · exact Or.inr ⟨f, l, p, e⟩

theorem x4 {P : Vx S 6} (a : P ∈ A1) (b : P ∈ A2) : False := by
  obtain ⟨f, l, p, e⟩ := a
  obtain ⟨h, _, p', e'⟩ := b
  exact p' (pt' l (e.trans e'.symm) p)

theorem x5 {P Q : Vx S 6} (a : P ∈ A1) (b : Q ∈ A1) : (G S 6).Reachable P Q := by
  obtain ⟨f, l, p, e⟩ := a
  obtain ⟨h, _, p', e'⟩ := b
  have c : Cf S 6 (Pf f) := by
    rw [e]
    exact P.2
  have c' : Cf S 6 (Pf h) := by
    rw [e']
    exact Q.2
  have r := q7 p p' (cf_u c) (cf_u c') l c c'
  rw [e, e'] at r
  obtain ⟨_, _, w⟩ := r
  exact w

theorem x6 {P Q : Vx S 6} (a : P ∈ A2) (b : Q ∈ A2) : (G S 6).Reachable P Q := by
  have k : ∀ P : Vx S 6, P ∈ A2 → ∃ X, Ni.Nt X ∧ Rb S 6 P.1 X := by
    intro P a
    obtain ⟨h, l', c, e'⟩ := ef P.2
    have p : ¬Pe h := fun p => x4 ⟨h, l', p, e'⟩ a
    have c' : Cf S 6 (Pf h) := by
      rw [e']
      exact P.2
    obtain ⟨X, u, v⟩ := gv l' c (cf_u c') (cf_b l' c') p
    rw [e'] at v
    exact ⟨X, u, v⟩
  obtain ⟨X, u, v⟩ := k P a
  obtain ⟨Y, u', v'⟩ := k Q b
  obtain ⟨_, _, w⟩ := (v.t (Ni.a5 (by omega) (Ni.rcf v) (Ni.rcf v') u u')).t v'.s
  exact w

theorem x7 (P Q : Vx S 6) (e : (G S 6).Adj P Q) (a : P ∈ A1) : Q ∈ A1 := by
  obtain ⟨f, l, p, r⟩ := a
  have c : Cf S 6 (Pf f) := by
    rw [r]
    exact P.2
  have m : Mv (Pf f) Q.1 := by
    rw [r]
    exact e.2
  exact q8 p l c Q.2 m

end

end PG.Sv

namespace PG

theorem p73 : P73 := by
  obtain ⟨P, hP⟩ : Sv.A1.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [Sv.x1]; omega)
  obtain ⟨Q, hQ⟩ : Sv.A2.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [Sv.x2]; omega)
  have k : ∀ X Y : Vx Sv.S 6, (G Sv.S 6).Reachable X Y → X ∈ Sv.A1 → Y ∈ Sv.A1 :=
    fun X Y r a => wk Sv.x7 r a
  have s1 : ((G Sv.S 6).connectedComponentMk P).supp = Sv.A1 := by
    ext X
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun r => k P X r.symm hP, fun a => Sv.x5 a hP⟩
  have s2 : ((G Sv.S 6).connectedComponentMk Q).supp = Sv.A2 := by
    ext X
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun r => (Sv.x3 X).resolve_left fun a => Sv.x4 (k X Q r a) hQ, fun a => Sv.x6 a hQ⟩
  refine ⟨Sv.S, Sv.S_c, Sv.gq, (G Sv.S 6).connectedComponentMk P,
    (G Sv.S 6).connectedComponentMk Q, fun e => ?_, fun c => ?_, ?_, ?_⟩
  · exact Sv.x4 (k P Q (SimpleGraph.ConnectedComponent.eq.1 e) hP) hQ
  · induction c using SimpleGraph.ConnectedComponent.ind with
    | _ X =>
      rcases Sv.x3 X with a | a
      · exact Or.inl (SimpleGraph.ConnectedComponent.eq.2 (Sv.x5 a hP))
      · exact Or.inr (SimpleGraph.ConnectedComponent.eq.2 (Sv.x6 a hQ))
  · rw [s1, Nat.card_coe_set_eq, Sv.x1]
  · rw [s2, Nat.card_coe_set_eq, Sv.x2]

end PG
