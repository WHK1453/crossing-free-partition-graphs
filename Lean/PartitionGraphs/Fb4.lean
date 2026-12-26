import PartitionGraphs.Fb3

namespace PG.Fb

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

theorem cr {S N T : Finset (E d)} {H : E d → ℝ} (hN : ∀ x ∈ N, H x < 0)
    (hT : ∀ x ∈ T, 0 < H x) (s : N ∪ T = S) : N.card + T.card = S.card := by
  rw [← s]
  exact (Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x u v =>
    lt_asymm (hN x u) (hT x v))).symm

theorem ngl {S N T : Finset (E d)} {m r : ℕ} {P0 R : Finset (Finset (E d))} {H : E d → ℝ}
    (h : Ae H) (hi : ∀ x ∈ S, ∀ y ∈ S, H x = H y → x = y) (hN : ∀ x ∈ N, H x < 0)
    (hT : ∀ x ∈ T, 0 < H x) (s : N ∪ T = S) (cN : Cf N (m + 1) P0) (cT : Cf T r R)
    (i : ∀ (S : Finset (E d)) (P : Finset (Finset (E d)))
      (p : E d), Cf S (m + 1) P → Ep S p → ∃ Q, Rl S (m + 1) (S.card - (m + 1)) P Q ∧ {p} ∈ Q) :
    ∃ Q p, Rl S (m + 1 + r) (N.card - (m + 1)) (P0 ∪ R) Q ∧ Ep S p ∧ {p} ∈ Q := by
  have c := cf_c cN
  obtain ⟨p, hp, mp⟩ := Finset.exists_min_image N H (Finset.card_pos.1 (by omega))
  have NS : N ⊆ S := by
    rw [← s]
    exact Finset.subset_union_left
  have e : Ep S p := by
    refine mn h (NS hp) (fun y hy => ?_) fun y hy q => hi p (NS hp) y hy q
    rw [← s] at hy
    rcases Finset.mem_union.1 hy with g | g
    · exact mp y g
    · linarith [hN p hp, hT y g]
  obtain ⟨N', n1, n2⟩ := i N P0 p cN (ep_m e NS hp)
  have t := jnl h hN hT cT n1
  rw [s] at t
  exact ⟨_, p, t, e, Finset.mem_union_left _ n2⟩

theorem e4l {S : Finset (E d)} {P : Finset (Finset (E d))} (c : Cf S 4 P) (h : Ed P) :
    ∃ Q p, Rl S 4 (S.card - 4) P Q ∧ Ep S p ∧ {p} ∈ Q := by
  obtain ⟨A, a, B, b, C, cc, ab, ac, bc, sp⟩ := h
  obtain ⟨D, dD⟩ : ∃ D, D ∈ ((P.erase A).erase B).erase C := by
    have b1 : B ∈ P.erase A := Finset.mem_erase.2 ⟨ab.symm, b⟩
    have c1 : C ∈ (P.erase A).erase B :=
      Finset.mem_erase.2 ⟨bc.symm, Finset.mem_erase.2 ⟨ac.symm, cc⟩⟩
    have u := Finset.card_erase_of_mem a
    have v := Finset.card_erase_of_mem b1
    have w := Finset.card_erase_of_mem c1
    have x := c.d
    exact Finset.card_pos.1 (by omega)
  have d1 := Finset.mem_erase.1 dD
  have d2 := Finset.mem_erase.1 d1.2
  have d3 := Finset.mem_erase.1 d2.2
  obtain ⟨R, r, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ds c d3.2 a d3.1
  have Rm : ∀ X, X ∈ R ↔ X = B ∨ X = C := by
    have sub : ({B, C} : Finset (Finset (E d))) ⊆ R := by
      intro X hX
      have hP : X ∈ P ∧ X ≠ D ∧ X ≠ A := by
        rcases Finset.mem_insert.1 hX with g | g
        · rw [g]
          exact ⟨b, fun e => d2.1 e.symm, ab.symm⟩
        · rw [Finset.mem_singleton.1 g]
          exact ⟨cc, fun e => d1.1 e.symm, ac.symm⟩
      have hP' := hP.1
      rw [r] at hP'
      rcases Finset.mem_insert.1 hP' with g | g
      · exact absurd g hP.2.1
      · rcases Finset.mem_insert.1 g with g | g
        · exact absurd g hP.2.2
        · exact g
    have q : ({B, C} : Finset (Finset (E d))) = R := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [Finset.card_pair bc]
      omega
    intro X
    rw [← q, Finset.mem_insert, Finset.mem_singleton]
  have Re : R = insert B {C} := by
    ext X
    rw [Rm, Finset.mem_insert, Finset.mem_singleton]
  have bU : R.biUnion id = B ∪ C := by
    rw [Re, Finset.biUnion_insert, Finset.singleton_biUnion] <;> rfl
  obtain ⟨F, f1, f2, f3⟩ := sp_o sp
  obtain ⟨H, h1, h2, h3, h4⟩ := ij S f1
  have aS : ∀ x ∈ A, x ∈ S := fun x hx => cf_s c a hx
  have dS : ∀ x ∈ D, x ∈ S := fun x hx => cf_s c d3.2 hx
  have uS : ∀ x ∈ B ∪ C, x ∈ S := fun x hx => by
    rcases Finset.mem_union.1 hx with g | g
    · exact cf_s c b g
    · exact cf_s c cc g
  have hA : ∀ x ∈ A, 0 < H x := fun x hx => (h2 x (aS x hx)).1 (f2 x hx)
  have hU : ∀ x ∈ B ∪ C, H x < 0 := fun x hx => (h2 x (uS x hx)).2 (f3 x hx)
  have RU : ∀ X ∈ R, X ⊆ B ∪ C := by
    intro X hX
    rcases (Rm X).1 hX with g | g
    · rw [g]
      exact Finset.subset_union_left
    · rw [g]
      exact Finset.subset_union_right
  have rn : Cf (B ∪ C) 2 R := by
    refine ⟨r4, fun X hX Y hY n => (r7 X hX Y hY n).dj, bU, by omega⟩
  by_cases g : ∃ x ∈ D, H x < 0
  · have t := swl (S := S) (R := R) (k := 4) (ae_n h1) r4 r7 (by omega) _ D A rfl (c.a A a)
      (fun x hx => by
        show -H x < 0
        linarith [hA x hx]) (fun x hx => neg_ne_zero.2 (h3 x (dS x hx)))
      (by
        obtain ⟨x, hx, l⟩ := g
        refine ⟨x, hx, ?_⟩
        show 0 < -H x
        linarith) (cf_p c d3.2 a d3.1) r5
      (fun X hX => by
        refine sp_i (fun x => -H x) (ae_n h1) (fun x hx => ?_) fun x hx => ?_
        · have := hU x (RU X hX hx)
          show 0 < -H x
          linarith
        · show -H x < 0
          rcases Finset.mem_union.1 hx with q | q
          · linarith [hA x q]
          · exact (Finset.mem_filter.1 q).2) r8
    obtain ⟨D1, eD⟩ : ∃ D1, D1 = D.filter fun x => 0 < -H x := ⟨_, rfl⟩
    obtain ⟨A1, eA⟩ : ∃ A1, A1 = A ∪ D.filter fun x => -H x < 0 := ⟨_, rfl⟩
    have k0 : A1.card = A.card + (D.filter fun x => -H x < 0).card := by
      rw [eA]
      exact Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x u v =>
        sp_d (cf_p c d3.2 a d3.1) (Finset.mem_filter.1 v).1 u)
    rw [← eD, ← eA, ← r] at t
    have mD : ∀ x, x ∈ D1 ↔ x ∈ D ∧ 0 < -H x := fun x => by rw [eD, Finset.mem_filter]
    have mA : ∀ x, x ∈ A1 ↔ x ∈ A ∨ x ∈ D ∧ -H x < 0 := fun x => by
      rw [eA, Finset.mem_union, Finset.mem_filter]
    have pA1 : ∀ x ∈ A1, 0 < H x := by
      intro x hx
      rcases (mA x).1 hx with q | q
      · exact hA x q
      · linarith [q.2]
    have cQ : Cf S 4 (insert D1 (insert A1 R)) := by
      obtain ⟨_, q, _⟩ := t
      exact q
    have nN : ∀ x ∈ D1 ∪ (B ∪ C), H x < 0 := by
      intro x hx
      rcases Finset.mem_union.1 hx with q | q
      · linarith [((mD x).1 q).2]
      · exact hU x q
    have D1R : D1 ∉ insert A1 R := by
      have u := cQ.d
      intro v
      rw [Finset.insert_eq_of_mem v] at u
      have w := Finset.card_insert_le A1 R
      omega
    have A1R : A1 ∉ R := by
      intro v
      obtain ⟨x, hx⟩ := r4 A1 v
      exact lt_asymm (pA1 x hx) (hU x (RU A1 v hx))
    have cN : Cf (D1 ∪ (B ∪ C)) (2 + 1) (insert D1 R) := by
      refine ⟨fun X hX => ?_, fun X hX Y hY n => ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.1 hX with q | q
        · rw [q]
          exact cQ.a D1 (Finset.mem_insert_self _ _)
        · exact r4 X q
      · have em : ∀ Z ∈ insert D1 R, Z ∈ insert D1 (insert A1 R) := by
          intro Z hZ
          rcases Finset.mem_insert.1 hZ with q | q
          · rw [q]
            exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem q)
        exact cQ.b X (em X hX) Y (em Y hY) n
      · rw [Finset.biUnion_insert, bU] <;> rfl
      · rw [Finset.card_insert_of_notMem fun v => D1R (Finset.mem_insert_of_mem v)]
        omega
    have cs : (D1 ∪ (B ∪ C)) ∪ A1 = S := by
      have u := cQ.c
      rw [Finset.biUnion_insert, Finset.biUnion_insert, bU] at u
      rw [← u, Finset.union_assoc, Finset.union_comm (B ∪ C) A1] <;> rfl
    have A1n : A1.Nonempty := cQ.a A1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨Q, p, q1, q2, q3⟩ := ngl h1 h4 nN pA1 cs cN (one A1 A1n) i3l
    have ee : insert D1 R ∪ {A1} = insert D1 (insert A1 R) := by
      rw [Finset.insert_union, Finset.union_comm R {A1}, ← Finset.insert_eq]
    rw [ee] at q1
    have k1 := cr nN pA1 cs
    have k2 : 0 < A.card := Finset.card_pos.2 (c.a A a)
    have k3 := cf_c cN
    exact ⟨Q, p, (t.t q1).w (by omega), q2, q3⟩
  · have hD : ∀ x ∈ D, 0 < H x := by
      intro x hx
      rcases lt_or_gt_of_ne (h3 x (dS x hx)) with l | l
      · exact absurd ⟨x, hx, l⟩ g
      · exact l
    have cT : Cf (D ∪ A) 2 (insert D {A}) := by
      refine ⟨fun X hX => ?_, fun X hX Y hY n => ?_, ?_, Finset.card_pair d3.1⟩
      · rcases Finset.mem_insert.1 hX with q | q
        · rw [q]
          exact c.a D d3.2
        · rw [Finset.mem_singleton.1 q]
          exact c.a A a
      · have em : ∀ Z ∈ (insert D {A} : Finset (Finset (E d))), Z ∈ P := by
          intro Z hZ
          rcases Finset.mem_insert.1 hZ with q | q
          · rw [q]
            exact d3.2
          · rw [Finset.mem_singleton.1 q]
            exact a
        exact c.b X (em X hX) Y (em Y hY) n
      · rw [Finset.biUnion_insert, Finset.singleton_biUnion] <;> rfl
    have hT : ∀ x ∈ D ∪ A, 0 < H x := by
      intro x hx
      rcases Finset.mem_union.1 hx with q | q
      · exact hD x q
      · exact hA x q
    have cs : (B ∪ C) ∪ (D ∪ A) = S := by
      rw [r8, bU, Finset.union_comm (B ∪ C), Finset.union_assoc]
    obtain ⟨Q, p, q1, q2, q3⟩ := ngl h1 h4 hU hT cs rn cT i2l
    have ee : R ∪ insert D {A} = P := by
      rw [r, Finset.union_comm, Finset.insert_union, ← Finset.insert_eq]
    rw [ee] at q1
    have k1 := cr hU hT cs
    have k2 := cf_c cT
    exact ⟨Q, p, q1.w (by omega), q2, q3⟩

theorem ab4 (h : P33q) {S : Finset (E 3)} {P : Finset (Finset (E 3))} (c : Cf S 4 P) :
    ∃ Q p, Rl S 4 (5 * (S.card - 4)) P Q ∧ Ep S p ∧ {p} ∈ Q := by
  obtain ⟨Q, u, v⟩ := h S P c
  have q : Cf S 4 Q := by
    obtain ⟨_, q, _⟩ := u
    exact q
  obtain ⟨Q', p, a, b, e⟩ := e4l q v
  exact ⟨Q', p, (u.t a).w (by omega), b, e⟩

theorem j1 {S : Finset (E d)} {P : Finset (Finset (E d))} {p q : E d} (c : Cf S 4 P)
    (e : Ep S p) (h : {p} ∈ P) (e' : Ep (S.erase p) q) :
    ∃ Q, Rl S 4 (S.card - 4) P Q ∧ {p} ∈ Q ∧ {q} ∈ Q := by
  obtain ⟨Q, u, v⟩ := i3l (S.erase p) (P.erase {p}) q (rm (k := 3) c h) e'
  have t := jpl e u
  rw [er_u h, Finset.card_erase_of_mem e.1] at t
  exact ⟨_, t.w (by omega), Finset.mem_union_right _ (Finset.mem_singleton_self _),
    Finset.mem_union_left _ v⟩

theorem j2 {S : Finset (E d)} {P Q : Finset (Finset (E d))} {p q : E d} (c : Cf S 4 P)
    (c' : Cf S 4 Q) (e : Ep S p) (e' : Ep (S.erase p) q) (a : {p} ∈ P) (a' : {p} ∈ Q)
    (b : {q} ∈ P) (b' : {q} ∈ Q) : Rl S 4 (S.card - 4) P Q := by
  have n : ({q} : Finset (E d)) ≠ {p} := fun h =>
    (Finset.mem_erase.1 e'.1).1 (Finset.singleton_injective h)
  have m := Finset.mem_erase.2 ⟨n, b⟩
  have m' := Finset.mem_erase.2 ⟨n, b'⟩
  have t := jpl e (jpl e' (q2 (rm (k := 2) (rm (k := 3) c a) m) (rm (k := 2) (rm (k := 3) c' a') m')))
  rw [er_u m, er_u m', er_u a, er_u a', Finset.card_erase_of_mem e'.1,
    Finset.card_erase_of_mem e.1] at t
  exact t.w (by omega)

theorem up (h : P33q) {S : Finset (E 3)} {P Q : Finset (Finset (E 3))} (a : Cf S 4 P)
    (b : Cf S 4 Q) : Rl S 4 (13 * (S.card - 4)) P Q := by
  have cq : ∀ {n : ℕ} {P Q : Finset (Finset (E 3))}, Rl S 4 n P Q → Cf S 4 Q := by
    intro n P Q u
    obtain ⟨_, q, _⟩ := u
    exact q
  obtain ⟨P1, p, u, ep, u'⟩ := ab4 h a
  obtain ⟨Q1, q, v, eq, v'⟩ := ab4 h b
  by_cases n : p = q
  · subst n
    have k := cf_c a
    obtain ⟨r, er⟩ := ex_p (S := S.erase p) (Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem ep.1]
      omega))
    obtain ⟨P2, w1, w2, w3⟩ := j1 (cq u) ep u' er
    obtain ⟨Q2, x1, x2, x3⟩ := j1 (cq v) ep v' er
    have y := j2 (cq w1) (cq x1) ep er w2 x2 w3 x3
    exact ((((u.t w1).t y).t x1.s).t v.s).w (by omega)
  · have e1 : Ep (S.erase p) q := ep_m eq (Finset.erase_subset _ _)
      (Finset.mem_erase.2 ⟨fun e => n e.symm, eq.1⟩)
    have e2 : Ep (S.erase q) p := ep_m ep (Finset.erase_subset _ _)
      (Finset.mem_erase.2 ⟨n, ep.1⟩)
    obtain ⟨P2, w1, w2, w3⟩ := j1 (cq u) ep u' e1
    obtain ⟨Q2, x1, x2, x3⟩ := j1 (cq v) eq v' e2
    have y := j2 (cq w1) (cq x1) ep e1 w2 x3 w3 x2
    exact ((((u.t w1).t y).t x1.s).t v.s).w (by omega)

end

end PG.Fb
