import PartitionGraphs.Sweep

namespace PG

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

abbrev E (d : ℕ) := Fin d → ℝ

theorem hb {A B : Finset (E d)} (h : Disjoint (hu A) (hu B)) : Sp A B := by
  have a : IsCompact (hu A) := A.finite_toSet.isCompact_convexHull ℝ
  have b : IsClosed (hu B) := (B.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, v, f1, f2, f3⟩ :=
    geometric_hahn_banach_compact_closed (hu_cv A) a (hu_cv B) b h
  exact ⟨f.toLinearMap, u, fun x hx => f1 x (hu_sub hx),
    fun x hx => f2.trans (f3 x (hu_sub hx))⟩

theorem cf_p {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf S k P)
    {A B : Finset (E d)} (a : A ∈ P) (b : B ∈ P) (n : A ≠ B) : Sp A B :=
  hb (c.b A a B b n)

theorem ds {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf S k P)
    {A B : Finset (E d)} (a : A ∈ P) (b : B ∈ P) (n : A ≠ B) :
    ∃ R : Finset (Finset (E d)), P = insert A (insert B R) ∧ A ∉ R ∧ B ∉ R ∧
      k = R.card + 2 ∧ (∀ C ∈ R, C.Nonempty) ∧ (∀ C ∈ R, Sp C A) ∧ (∀ C ∈ R, Sp C B) ∧
      (∀ C ∈ R, ∀ D ∈ R, C ≠ D → Sp C D) ∧ S = A ∪ (B ∪ R.biUnion id) := by
  have b' : B ∈ P.erase A := Finset.mem_erase.2 ⟨n.symm, b⟩
  have e : P = insert A (insert B ((P.erase A).erase B)) := by
    rw [Finset.insert_erase b', Finset.insert_erase a]
  have m : ∀ C ∈ (P.erase A).erase B, C ≠ B ∧ C ≠ A ∧ C ∈ P := by
    intro C h
    have h1 := Finset.mem_erase.1 h
    have h2 := Finset.mem_erase.1 h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  refine ⟨(P.erase A).erase B, e, fun h => (m A h).2.1 rfl, fun h => (m B h).1 rfl, ?_,
    fun C h => c.a C (m C h).2.2, fun C h => cf_p c (m C h).2.2 a (m C h).2.1,
    fun C h => cf_p c (m C h).2.2 b (m C h).1,
    fun C h D g q => cf_p c (m C h).2.2 (m D g).2.2 q, ?_⟩
  · have u := Finset.card_erase_of_mem b'
    have v := Finset.card_erase_of_mem a
    have w := c.d
    have z : 0 < (P.erase A).card := Finset.card_pos.2 ⟨B, b'⟩
    omega
  · have u := c.c
    rw [e, Finset.biUnion_insert, Finset.biUnion_insert] at u
    exact u.symm

def Cn (d k : ℕ) : Prop :=
  ∀ (S : Finset (E d)) (P Q : Finset (Finset (E d))), Cf S k P → Cf S k Q → Rb S k P Q

theorem cn1 : Cn d 1 := by
  intro S P Q p q
  have a : ∀ R : Finset (Finset (E d)), Cf S 1 R → R = {S} := by
    intro R r
    obtain ⟨A, e⟩ := Finset.card_eq_one.1 r.d
    have u := r.c
    rw [e, Finset.singleton_biUnion] at u
    have u' : A = S := u
    rw [e, u']
  have e : P = Q := (a P p).trans (a Q q).symm
  rw [← e]
  exact rb_r p

theorem ce1 {k : ℕ} (h : Cn d k) {S : Finset (E d)} {p : E d} (e : Ep S p)
    {P Q : Finset (Finset (E d))} (a : Cf S (k + 1) P) (b : Cf S (k + 1) Q) (a' : {p} ∈ P)
    (b' : {p} ∈ Q) : Rb S (k + 1) P Q := by
  have t := jp e (h (S.erase p) _ _ (rm a a') (rm b b'))
  rw [er_u a', er_u b'] at t
  exact t

theorem cs1 {k : ℕ} (h : Cn d k)
    (i : ∀ (S : Finset (E d)) (P : Finset (Finset (E d))) (p : E d), Cf S (k + 1) P →
      Ep S p → ∃ Q, Rb S (k + 1) P Q ∧ {p} ∈ Q) : Cn d (k + 1) := by
  intro S P Q a b
  have n : S.Nonempty := by
    have t := cf_c a
    exact Finset.card_pos.1 (by omega)
  obtain ⟨p, e⟩ := ex_p n
  obtain ⟨P', u, u'⟩ := i S P p a e
  obtain ⟨Q', v, v'⟩ := i S Q p b e
  have u2 : Cf S (k + 1) P' := by
    obtain ⟨_, q, _⟩ := u
    exact q
  have v2 : Cf S (k + 1) Q' := by
    obtain ⟨_, q, _⟩ := v
    exact q
  exact (u.t (ce1 h e u2 v2 u' v')).t v.s

theorem hv {S : Finset (E d)} {k : ℕ} {p : E d} (e : Ep S p) (a : 1 ≤ k)
    (b : k + 1 ≤ S.card) : ∃ N, Cf S (k + 1) N ∧ {p} ∈ N := by
  obtain ⟨hp, H, h1, h2, h3⟩ := e
  have t := Finset.card_erase_of_mem hp
  obtain ⟨⟨N, n⟩⟩ := ex (S.erase p) k a (by omega)
  have u := cf_j h1
    (fun x hx => h3 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
    (fun x hx => by
      rw [Finset.mem_singleton.1 hx]
      exact h2) n (one {p} (Finset.singleton_nonempty p))
  rw [er_u hp] at u
  exact ⟨_, u, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩

theorem cs2 {k : ℕ} (k2 : 2 ≤ k) (h : Cn d k)
    (i : ∀ (S : Finset (E d)) (P : Finset (Finset (E d))), Cf S (k + 1) P →
      ∃ Q p, Rb S (k + 1) P Q ∧ Ep S p ∧ {p} ∈ Q) : Cn d (k + 1) := by
  intro S P Q a b
  obtain ⟨P', p, u, up, u'⟩ := i S P a
  obtain ⟨Q', q, v, vq, v'⟩ := i S Q b
  have u2 : Cf S (k + 1) P' := by
    obtain ⟨_, q, _⟩ := u
    exact q
  have v2 : Cf S (k + 1) Q' := by
    obtain ⟨_, q, _⟩ := v
    exact q
  by_cases n : p = q
  · rw [← n] at v'
    exact (u.t (ce1 h up u2 v2 u' v')).t v.s
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have c := cf_c a
    have qS : q ∈ S.erase p := Finset.mem_erase.2 ⟨fun e => n e.symm, vq.1⟩
    have t := Finset.card_erase_of_mem up.1
    obtain ⟨N, w, w'⟩ := hv (k := m) (ep_m vq (Finset.erase_subset _ _) qS) (by omega)
      (by omega)
    obtain ⟨_, H, h1, h2, h3⟩ := up
    have z := cf_j h1
      (fun x hx => h3 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
      (fun x hx => by
        rw [Finset.mem_singleton.1 hx]
        exact h2) w (one {p} (Finset.singleton_nonempty p))
    have pS : p ∈ S := by
      obtain ⟨A, hA, hx⟩ : ∃ A ∈ P', p ∈ A := ⟨{p}, u', Finset.mem_singleton_self p⟩
      exact cf_s u2 hA hx
    rw [er_u pS] at z
    have z1 : {p} ∈ N ∪ {{p}} := Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have z2 : {q} ∈ N ∪ {{p}} := Finset.mem_union_left _ w'
    have r1 := ce1 h ⟨pS, H, h1, h2, h3⟩ u2 z u' z1
    have r2 := ce1 h vq z v2 z2 v'
    exact ((u.t r1).t r2).t v.s

theorem i2 (S : Finset (E d)) (P : Finset (Finset (E d))) (p : E d) (c : Cf S (1 + 1) P)
    (e : Ep S p) : ∃ Q, Rb S (1 + 1) P Q ∧ {p} ∈ Q := by
  obtain ⟨hp, H, h1, h2, h3⟩ := e
  obtain ⟨A, a, pA⟩ := cf_x c hp
  obtain ⟨B, b⟩ : ∃ B, B ∈ P.erase A := by
    have t := Finset.card_erase_of_mem a
    have u := c.d
    exact Finset.card_pos.1 (by omega)
  have b' := Finset.mem_erase.1 b
  obtain ⟨R, r, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ds c a b'.2 b'.1.symm
  have z : R = ∅ := Finset.card_eq_zero.1 (by omega)
  have ab := cf_p c a b'.2 b'.1.symm
  have t := pi h1 h2 pA (fun x hx n => h3 x (cf_s c a hx) n) (c.a B b'.2)
    (fun x hx => h3 x (cf_s c b'.2 hx) fun n => sp_d ab pA (by rw [← n]; exact hx)) ab r4 r7
    (fun C hC => by
      rw [z] at hC
      exact absurd hC (Finset.notMem_empty C)) r8 r3
  rw [← r] at t
  exact t

theorem c3 {S A B C : Finset (E d)} {p : E d} {H : E d → ℝ} (hH : Ae H)
    (hS : ∀ x ∈ S, H x ≠ 0) (hB : ∀ x ∈ B, 0 < H x) (hC : ∀ x ∈ C, H x < 0) (pA : p ∈ A)
    (hp : H p < 0) (e : Ep S p) (bn : B.Nonempty) (cn : C.Nonempty) (ab : Sp A B)
    (ac : Sp A C) (s : S = A ∪ (B ∪ C)) :
    ∃ Q, Rb S 3 (insert A (insert B {C})) Q ∧ {p} ∈ Q := by
  have aS : ∀ x ∈ A, x ∈ S := fun x hx => by
    rw [s]
    exact Finset.mem_union_left _ hx
  have cS : ∀ x ∈ C, x ∈ S := fun x hx => by
    rw [s]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have bi : ({C} : Finset (Finset (E d))).biUnion id = C := Finset.singleton_biUnion
  have bC : Sp C B := (sp_i H hH hB hC).symm
  have t := sw (S := S) (R := {C}) (k := 3) (ae_n hH)
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      exact cn)
    (fun D hD D' hD' n => absurd ((Finset.mem_singleton.1 hD).trans
      (Finset.mem_singleton.1 hD').symm) n) (by simp) _ A B rfl bn
    (fun x hx => by
      have := hB x hx
      show -H x < 0
      linarith)
    (fun x hx => neg_ne_zero.2 (hS x (aS x hx)))
    ⟨p, pA, by
      show 0 < -H p
      linarith⟩ ab
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      exact ac.symm)
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      refine sp_i (fun x => -H x) (ae_n hH) (fun x hx => ?_) fun x hx => ?_
      · have := hC x hx
        show 0 < -H x
        linarith
      · show -H x < 0
        rcases Finset.mem_union.1 hx with h | h
        · have := hB x h
          linarith
        · exact (Finset.mem_filter.1 h).2)
    (by rw [bi]; exact s)
  obtain ⟨A1, eA⟩ : ∃ A1, A1 = A.filter fun x => 0 < -H x := ⟨_, rfl⟩
  obtain ⟨B1, eB⟩ : ∃ B1, B1 = B ∪ A.filter fun x => -H x < 0 := ⟨_, rfl⟩
  rw [← eA, ← eB] at t
  have mA : ∀ x, x ∈ A1 ↔ x ∈ A ∧ 0 < -H x := fun x => by rw [eA, Finset.mem_filter]
  have mB : ∀ x, x ∈ B1 ↔ x ∈ B ∨ x ∈ A ∧ -H x < 0 := fun x => by
    rw [eB, Finset.mem_union, Finset.mem_filter]
  have B1p : ∀ x ∈ B1, 0 < H x := by
    intro x hx
    rcases (mB x).1 hx with h | h
    · exact hB x h
    · linarith [h.2]
  have pA1 : p ∈ A1 := (mA p).2 ⟨pA, by linarith⟩
  have s1 : S = A1 ∪ (C ∪ ({B1} : Finset (Finset (E d))).biUnion id) := by
    have bj : ({B1} : Finset (Finset (E d))).biUnion id = B1 := Finset.singleton_biUnion
    rw [bj]
    ext x
    rw [Finset.mem_union, Finset.mem_union, mA, mB]
    constructor
    · intro hx
      have hx' := hx
      rw [s, Finset.mem_union, Finset.mem_union] at hx'
      rcases hx' with h | h | h
      · rcases lt_or_gt_of_ne (hS x hx) with g | g
        · exact Or.inl ⟨h, by linarith⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · rw [s, Finset.mem_union, Finset.mem_union]
      rintro (h | h | h | h)
      · exact Or.inl h.1
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h.1
  obtain ⟨_, J, j1, j2, j3⟩ := e
  have ac1 : Sp A1 C := sp_m ac (fun x hx => ((mA x).1 hx).1) (Finset.Subset.refl _)
  have t2 := pi (S := S) (R := {B1}) (k := 3) j1 j2 pA1
    (fun x hx n => j3 x (aS x ((mA x).1 hx).1) n) cn
    (fun x hx => j3 x (cS x hx) fun n => sp_d ac pA (by rw [← n]; exact hx)) ac1
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      obtain ⟨x, hx⟩ := bn
      exact ⟨x, (mB x).2 (Or.inl hx)⟩)
    (fun D hD D' hD' n => absurd ((Finset.mem_singleton.1 hD).trans
      (Finset.mem_singleton.1 hD').symm) n)
    (fun D hD => by
      rw [Finset.mem_singleton.1 hD]
      refine sp_i H hH B1p fun x hx => ?_
      rcases Finset.mem_union.1 hx with h | h
      · exact hC x h
      · linarith [((mA x).1 h).2]) s1 (by simp)
  have sm : (insert C {B1} : Finset (Finset (E d))) = insert B1 {C} := Finset.pair_comm C B1
  rw [sm] at t2
  obtain ⟨Q, u, v⟩ := t2
  exact ⟨Q, t.t u, v⟩

theorem i3 (S : Finset (E d)) (P : Finset (Finset (E d))) (p : E d) (c : Cf S (2 + 1) P)
    (e : Ep S p) : ∃ Q, Rb S (2 + 1) P Q ∧ {p} ∈ Q := by
  obtain ⟨A, a, pA⟩ := cf_x c e.1
  obtain ⟨B, b⟩ : ∃ B, B ∈ P.erase A := by
    have t := Finset.card_erase_of_mem a
    have u := c.d
    exact Finset.card_pos.1 (by omega)
  have b' := Finset.mem_erase.1 b
  obtain ⟨R, r, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ds c a b'.2 b'.1.symm
  obtain ⟨C, z⟩ := Finset.card_eq_one.1 (show R.card = 1 by omega)
  have cR : C ∈ R := by
    rw [z]
    exact Finset.mem_singleton_self C
  have bi : ({C} : Finset (Finset (E d))).biUnion id = C := Finset.singleton_biUnion
  rw [z, bi] at r8
  rw [z] at r
  have ab := cf_p c a b'.2 b'.1.symm
  have ac := (r5 C cR).symm
  obtain ⟨F, f1, f2, f3⟩ := sp_o (r6 C cR).symm
  obtain ⟨H, h1, h2, h3, _⟩ := ij S f1
  have bS : ∀ x ∈ B, x ∈ S := fun x hx => cf_s c b'.2 hx
  have cS : ∀ x ∈ C, x ∈ S := fun x hx => by
    rw [r8]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have hB : ∀ x ∈ B, 0 < H x := fun x hx => (h2 x (bS x hx)).1 (f2 x hx)
  have hC : ∀ x ∈ C, H x < 0 := fun x hx => (h2 x (cS x hx)).2 (f3 x hx)
  rw [r]
  rcases lt_or_gt_of_ne (h3 p e.1) with l | l
  · exact c3 h1 h3 hB hC pA l e (c.a B b'.2) (r4 C cR) ab ac r8
  · have t := c3 (S := S) (B := C) (C := B) (ae_n h1) (fun x hx => neg_ne_zero.2 (h3 x hx))
      (fun x hx => by
        show 0 < -H x
        linarith [hC x hx])
      (fun x hx => by
        show -H x < 0
        linarith [hB x hx]) pA
      (by
        show -H p < 0
        linarith) e (r4 C cR) (c.a B b'.2) ac ab (by
        rw [Finset.union_comm C B]
        exact r8)
    have sm : (insert C {B} : Finset (Finset (E d))) = insert B {C} := Finset.pair_comm C B
    rw [sm] at t
    exact t

theorem cn2 : Cn d 2 := cs1 cn1 i2

theorem cn3 : Cn d 3 := cs1 cn2 i3

theorem cn_u {k : ℕ} (a : 1 ≤ k) (h : Cn d k) :
    ∀ S : Finset (E d), k < S.card → (G S k).Connected := by
  intro S s
  have n : Nonempty (Vx S k) := ex S k a s.le
  refine ⟨fun P Q => ?_⟩
  obtain ⟨_, _, r⟩ := h S P.1 Q.1 P.2 Q.2
  exact r

def Ed (P : Finset (Finset (E d))) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, ∃ C ∈ P, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Sp A (B ∪ C)

theorem ng {S N T : Finset (E d)} {m r : ℕ} {P0 R : Finset (Finset (E d))} {H : E d → ℝ}
    (h : Ae H) (hi : ∀ x ∈ S, ∀ y ∈ S, H x = H y → x = y) (hN : ∀ x ∈ N, H x < 0)
    (hT : ∀ x ∈ T, 0 < H x) (s : N ∪ T = S) (cN : Cf N (m + 1) P0) (cT : Cf T r R)
    (m1 : 1 ≤ m) (cn : Cn d (m + 1)) :
    ∃ Q p, Rb S (m + 1 + r) (P0 ∪ R) Q ∧ Ep S p ∧ {p} ∈ Q := by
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
  obtain ⟨N', n1, n2⟩ := hv (ep_m e NS hp) m1 c
  have t := jn h hN hT cT (cn N P0 N' cN n1)
  rw [s] at t
  exact ⟨_, p, t, e, Finset.mem_union_left _ n2⟩

theorem e4 {S : Finset (E d)} {P : Finset (Finset (E d))} (c : Cf S 4 P) (h : Ed P) :
    ∃ Q p, Rb S 4 P Q ∧ Ep S p ∧ {p} ∈ Q := by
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
  · have t := sw (S := S) (R := R) (k := 4) (ae_n h1) r4 r7 (by omega) _ D A rfl (c.a A a)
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
    obtain ⟨Q, p, q1, q2, q3⟩ := ng h1 h4 nN pA1 cs cN (one A1 A1n) (by norm_num) cn3
    have ee : insert D1 R ∪ {A1} = insert D1 (insert A1 R) := by
      rw [Finset.insert_union, Finset.union_comm R {A1}, ← Finset.insert_eq]
    rw [ee] at q1
    exact ⟨Q, p, t.t q1, q2, q3⟩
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
    obtain ⟨Q, p, q1, q2, q3⟩ := ng h1 h4 hU hT cs rn cT (le_refl 1) cn2
    have ee : R ∪ insert D {A} = P := by
      rw [r, Finset.union_comm, Finset.insert_union, ← Finset.insert_eq]
    rw [ee] at q1
    exact ⟨Q, p, q1, q2, q3⟩

theorem cn4 (h : ∀ (S : Finset (E d)) (P : Finset (Finset (E d))), Cf S 4 P →
    ∃ Q, Rb S 4 P Q ∧ Ed Q) : Cn d 4 := by
  refine cs2 (k := 3) (by norm_num) cn3 fun S P c => ?_
  obtain ⟨Q, u, v⟩ := h S P c
  have q : Cf S 4 Q := by
    obtain ⟨_, q, _⟩ := u
    exact q
  obtain ⟨Q', p, a, b, e⟩ := e4 q v
  exact ⟨Q', p, u.t a, b, e⟩

theorem cnk (h : ∀ (k : ℕ) (S : Finset (E d)) (P : Finset (Finset (E d))), 4 ≤ k → Cf S k P →
    ∃ Q p, Rb S k P Q ∧ Ep S p ∧ {p} ∈ Q) : ∀ k, 1 ≤ k → Cn d k := by
  intro k
  induction k with
  | zero =>
    intro a
    omega
  | succ n ih =>
    intro _
    rcases Nat.lt_or_ge n 3 with l | l
    · interval_cases n
      · exact cn1
      · exact cn2
      · exact cn3
    · exact cs2 (by omega) (ih (by omega)) fun S P c => h (n + 1) S P (by omega) c

end

end PG
