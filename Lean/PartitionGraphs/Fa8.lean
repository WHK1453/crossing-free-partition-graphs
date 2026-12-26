import PartitionGraphs.Fa7

namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℝ W]
variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {c : V → Fin 4}

theorem oks (s : Sj S c) {a : Fin 4 → W}
    (h : ∀ x ∈ S, ∀ j, j ≠ c x → e (a j) x < e (a (c x)) x) : Ok e S c := by
  refine ⟨s, fun i j => a i - a j, fun i j _ => (neg_sub (a i) (a j)).symm, fun x hx j hj => ?_⟩
  show 0 < e (a (c x) - a j) x
  rw [sub_eq_add_neg, adx, ngx]
  linarith [h x hx j hj]

theorem c3 (s : Sj S c) : 3 ≤ (S.filter fun x => c x ≠ 0).card := by
  have h : ({1, 2, 3} : Finset (Fin 4)) ⊆ (S.filter fun x => c x ≠ 0).image c := by
    intro t ht
    obtain ⟨x, hx, g⟩ := s t
    refine Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, ?_⟩, g⟩
    have : ∀ t ∈ ({1, 2, 3} : Finset (Fin 4)), t ≠ 0 := by decide
    rw [g]
    exact this t ht
  exact (Finset.card_le_card h).trans Finset.card_image_le

theorem ra {H o : W} (hH : ∀ x ∈ S, ∀ y ∈ S, e H x = e H y → x = y) (ho : ∀ x ∈ S, e o x = 1) :
    ∀ (n : ℕ) (c : V → Fin 4) (a : Fin 4 → W), Sj S c →
      (∀ x ∈ S, ∀ j, j ≠ c x → e (a j) x < e (a (c x)) x) →
      (S.filter fun x => c x ≠ 0).card = n → ∃ m c', Pt e S m c c' ∧ F1 S c' ∧ m + 3 ≤ n := by
  intro n
  induction n with
  | zero =>
    intro c a s _ hn
    have := c3 s
    omega
  | succ n ih =>
    intro c a s h hn
    have ok := oks s h
    by_cases f : F1 S c
    · have := c3 s
      exact ⟨0, c, Pt.z ok, f, by omega⟩
    obtain ⟨T, hT⟩ : ∃ T, T = S.filter fun x => c x ≠ 0 := ⟨_, rfl⟩
    have mT : ∀ x, x ∈ T ↔ x ∈ S ∧ c x ≠ 0 := fun x => by rw [hT, Finset.mem_filter]
    rw [← hT] at hn
    let g : V → ℝ := fun x => e (a (c x)) x - e (a 0) x
    obtain ⟨t, _, tz, tp⟩ := sm ((Finset.univ : Finset (Fin 4)) ×ˢ S |>.filter fun i =>
        i.1 ≠ 0 ∧ (c i.2 = 0 ∨ c i.2 = i.1))
      (fun i => if c i.2 = 0 then e (a 0) i.2 - e (a i.1) i.2 else g i.2)
      (fun i => if c i.2 = 0 then e H i.2 else -e H i.2) (fun i hi => by
        obtain ⟨u, v, w⟩ := Finset.mem_filter.1 hi
        have iS := (Finset.mem_product.1 u).2
        split_ifs with q
        · have := h i.2 iS i.1 (by rw [q]; exact v)
          rw [q] at this
          linarith
        · have := h i.2 iS 0 (fun z => q z.symm)
          show 0 < e (a (c i.2)) i.2 - e (a 0) i.2
          linarith)
      ((S ×ˢ S).image fun i => (g i.1 - g i.2) / (e H i.1 - e H i.2))
    have p0 : ∀ x ∈ S, c x = 0 → ∀ j, j ≠ 0 → e (a j) x < e (a 0) x + t * e H x := by
      intro x hx q j hj
      have := tp (j, x) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hx⟩,
        hj, Or.inl q⟩)
      simp only [q, ite_true] at this
      linarith
    have p1 : ∀ x ∈ T, 0 < g x - t * e H x := by
      intro x hx
      obtain ⟨xS, q⟩ := (mT x).1 hx
      have := tp (c x, x) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, xS⟩,
        q, Or.inr rfl⟩)
      simp only [q, ite_false] at this
      linarith
    obtain ⟨x, xT, mx⟩ := Finset.exists_min_image T (fun x => g x - t * e H x)
      (Finset.card_pos.1 (by omega))
    obtain ⟨xS, xc⟩ := (mT x).1 xT
    have mx' : ∀ y ∈ T.erase x, 0 < (g y - t * e H y) - (g x - t * e H x) := by
      intro y hy
      obtain ⟨yx, yT⟩ := Finset.mem_erase.1 hy
      have yS := ((mT y).1 yT).1
      refine lt_of_le_of_ne (by linarith [mx y yT]) fun q => tz ?_
      refine Finset.mem_image.2 ⟨(y, x), Finset.mem_product.2 ⟨yS, xS⟩, ?_⟩
      have d : e H y - e H x ≠ 0 := fun z => yx (hH y yS x xS (sub_eq_zero.1 z))
      show (g y - g x) / (e H y - e H x) = t
      rw [div_eq_iff d]
      linarith
    obtain ⟨u, u0, _, up⟩ := sm (T.erase x) _ (fun _ => -1) mx' ∅
    obtain ⟨A, hA⟩ : ∃ A : W, A = a 0 + t • H + (g x - t * e H x + u) • o := ⟨_, rfl⟩
    have eA : ∀ y ∈ S, e A y = e (a 0) y + t * e H y + (g x - t * e H x + u) := by
      intro y hy
      rw [hA, adx, adx, smx, smx, ho y hy, mul_one]
    have px := p1 x xT
    have r : ∀ y ∈ S, ∀ j, j ≠ Function.update c x 0 y → e (Function.update a 0 A j) y <
        e (Function.update a 0 A (Function.update c x 0 y)) y := by
      intro y yS j hj
      by_cases q : y = x
      · subst q
        rw [Function.update_self] at hj ⊢
        rw [Function.update_self, Function.update_of_ne hj, eA y yS]
        have g1 : g y = e (a (c y)) y - e (a 0) y := rfl
        by_cases k : j = c y
        · rw [k]
          linarith
        · have := h y yS j k
          linarith
      · rw [Function.update_of_ne q] at hj ⊢
        by_cases k : c y = 0
        · rw [k] at hj ⊢
          rw [Function.update_self, Function.update_of_ne hj, eA y yS]
          have := p0 y yS k j hj
          linarith
        · rw [Function.update_of_ne k]
          by_cases l : j = 0
          · rw [l, Function.update_self, eA y yS]
            have := up y (Finset.mem_erase.2 ⟨q, (mT y).2 ⟨yS, k⟩⟩)
            have g1 : g y = e (a (c y)) y - e (a 0) y := rfl
            linarith
          · rw [Function.update_of_ne l]
            exact h y yS j hj
    have s1 : Sj S (Function.update c x 0) := by
      have : ¬∀ y ∈ S, c y = c x → y = x := fun q => f ⟨x, xS, q⟩
      push Not at this
      obtain ⟨w, wS, wc, wx⟩ := this
      intro i
      by_cases q : i = c x
      · exact ⟨w, wS, by rw [Function.update_of_ne wx, wc, q]⟩
      · obtain ⟨y, yS, yc⟩ := s i
        refine ⟨y, yS, ?_⟩
        rw [Function.update_of_ne]
        · exact yc
        · intro z
          rw [z] at yc
          exact q yc.symm
    have n1 : (S.filter fun y => Function.update c x 0 y ≠ 0).card = n := by
      have q : (S.filter fun y => Function.update c x 0 y ≠ 0) = T.erase x := by
        ext y
        rw [Finset.mem_filter, Finset.mem_erase, mT]
        by_cases q : y = x
        · rw [q, Function.update_self]
          tauto
        · rw [Function.update_of_ne q]
          tauto
      rw [q, Finset.card_erase_of_mem xT, hn]
      rfl
    obtain ⟨m, c', P, F, l⟩ := ih _ _ s1 r n1
    exact ⟨m + 1, c', Pt.s ok xS P, F, by omega⟩

theorem rb {H o : W} (hH : ∀ x ∈ S, ∀ y ∈ S, e H x = e H y → x = y) (ho : ∀ x ∈ S, e o x = 1)
    (s : Sj S c) (h : F3 e S c) : ∃ m ≤ S.card - 4, ∃ c', Pt e S m c c' ∧ F1 S c' := by
  obtain ⟨a, h⟩ := h
  obtain ⟨m, c', P, f, l⟩ := ra hH ho _ c a s h rfl
  refine ⟨m, ?_, c', P, f⟩
  obtain ⟨x, hx, g⟩ := s 0
  have : (S.filter fun x => c x ≠ 0).card < S.card := by
    refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, fun q => q g⟩)
  omega

def cz (S : Finset V) (c : V → Fin 4) (i : Fin 4) : Finset V := S.filter fun x => c x = i

theorem mce {x : V} {i : Fin 4} : x ∈ cz S c i ↔ x ∈ S ∧ c x = i := Finset.mem_filter

def Fb (S : Finset V) (c : V → Fin 4) : Finset (Finset V) := Finset.univ.image (cz S c)

theorem mfb {A : Finset V} : A ∈ Fb S c ↔ ∃ i, cz S c i = A := by
  simp [Fb]

theorem mv {x : V} {j : Fin 4} (hx : x ∈ S) (n : j ≠ c x) :
    Mv (Fb S c) (Fb S (Function.update c x j)) := by
  have un : (Finset.univ : Finset (Fin 4)) =
      insert (c x) (insert j ((Finset.univ.erase (c x)).erase j)) := by
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨n, Finset.mem_univ _⟩),
      Finset.insert_erase (Finset.mem_univ _)]
  refine ⟨((Finset.univ.erase (c x)).erase j).image (cz S c), (cz S c (c x)).erase x, cz S c j, x,
    Finset.notMem_erase _ _, fun h => n (mce.1 h).2.symm, ?_, ?_⟩
  · rw [Finset.insert_erase (mce.2 ⟨hx, rfl⟩), ← Finset.image_insert, ← Finset.image_insert, ← un]
    rfl
  · have e1 : cz S (Function.update c x j) (c x) = (cz S c (c x)).erase x := by
      ext y
      rw [Finset.mem_erase, mce, mce]
      by_cases q : y = x
      · rw [q, Function.update_self]
        tauto
      · rw [Function.update_of_ne q]
        tauto
    have e2 : cz S (Function.update c x j) j = insert x (cz S c j) := by
      ext y
      rw [Finset.mem_insert, mce, mce]
      by_cases q : y = x
      · rw [q, Function.update_self]
        tauto
      · rw [Function.update_of_ne q]
        tauto
    have e3 : ((Finset.univ.erase (c x)).erase j).image (cz S c) =
        ((Finset.univ.erase (c x)).erase j).image (cz S (Function.update c x j)) := by
      apply Finset.image_congr
      intro i hi
      obtain ⟨i1, i2⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hi)
      have i3 := (Finset.mem_erase.1 i2).1
      ext y
      rw [mce, mce]
      by_cases q : y = x
      · rw [q, Function.update_self]
        constructor
        · rintro ⟨_, z⟩
          exact absurd z.symm i3
        · rintro ⟨_, z⟩
          exact absurd z.symm i1
      · rw [Function.update_of_ne q]
    rw [← e1, ← e2, e3, ← Finset.image_insert, ← Finset.image_insert, ← un]
    rfl

theorem okm (s : Sj S c) (h : ∀ i j : Fin 4, i ≠ j → ∃ F : W, (∀ x ∈ cz S c i, 0 < e F x) ∧
    ∀ x ∈ cz S c j, e F x < 0) : Ok e S c := by
  choose! F f1 f2 using h
  refine ⟨s, fun i j => if i < j then F i j else -F j i, fun i j n => ?_, fun x hx j hj => ?_⟩
  · show (if j < i then F j i else -F i j) = -(if i < j then F i j else -F j i)
    rcases lt_or_gt_of_ne n with g | g
    · rw [ite_eq_left g, ite_eq_right (lt_asymm g)]
    · rw [ite_eq_left g, ite_eq_right (lt_asymm g), neg_neg]
  · show 0 < e (if c x < j then F (c x) j else -F j (c x)) x
    split_ifs with g
    · exact f1 _ _ hj.symm x (mce.2 ⟨hx, rfl⟩)
    · rw [ngx]
      linarith [f2 _ _ hj x (mce.2 ⟨hx, rfl⟩)]

theorem cp {P : Finset (Finset V)} (h : P.card = 4)
    (d : ∀ A ∈ P, ∀ B ∈ P, ∀ x, x ∈ A → x ∈ B → A = B) (u : P.biUnion id = S)
    (z : ∀ A ∈ P, A.Nonempty) : ∃ c : V → Fin 4, Fb S c = P ∧ Sj S c := by
  classical
  let f : P ≃ Fin 4 := Finset.equivFinOfCardEq h
  let c : V → Fin 4 := fun x => if q : ∃ A : P, x ∈ (A : Finset V) then f q.choose else 0
  have k : ∀ (A : P) x, x ∈ (A : Finset V) → c x = f A := by
    intro A x hx
    have q : ∃ A : P, x ∈ (A : Finset V) := ⟨A, hx⟩
    have : c x = f q.choose := dite_eq_left q
    rw [this]
    congr 1
    exact Subtype.ext (d _ q.choose.2 _ A.2 x q.choose_spec hx)
  have m : ∀ (A : P), cz S c (f A) = A := by
    intro A
    ext x
    rw [mce]
    constructor
    · rintro ⟨hx, g⟩
      rw [← u] at hx
      obtain ⟨B, hB, xB⟩ := Finset.mem_biUnion.1 hx
      have := k ⟨B, hB⟩ x xB
      rw [this] at g
      rw [← f.injective g]
      exact xB
    · intro hx
      refine ⟨?_, k A x hx⟩
      rw [← u]
      exact Finset.mem_biUnion.2 ⟨A, A.2, hx⟩
  refine ⟨c, ?_, fun i => ?_⟩
  · ext A
    rw [mfb]
    constructor
    · rintro ⟨i, q⟩
      rw [← q, ← f.apply_symm_apply i, m]
      exact (f.symm i).2
    · intro hA
      exact ⟨f ⟨A, hA⟩, m ⟨A, hA⟩⟩
  · obtain ⟨x, hx⟩ := z _ (f.symm i).2
    have := m (f.symm i)
    rw [f.apply_symm_apply] at this
    rw [← this] at hx
    exact ⟨x, (mce.1 hx).1, (mce.1 hx).2⟩

theorem cz1 (s : Sj S c) {i j : Fin 4} (n : i ≠ j) : cz S c i ≠ cz S c j := by
  intro q
  obtain ⟨x, hx, g⟩ := s i
  have := mce.2 ⟨hx, g⟩
  rw [q] at this
  exact n (g.symm.trans (mce.1 this).2)

theorem cz2 (h : Re e S (M := M) c) (a : An M) {i j : Fin 4} (n : i ≠ j) :
    (∀ x ∈ cz S c i, 0 < e (M i j) x) ∧ ∀ x ∈ cz S c j, e (M i j) x < 0 := by
  constructor
  · intro x hx
    obtain ⟨xS, g⟩ := mce.1 hx
    have := h x xS j (by rw [g]; exact n.symm)
    rwa [g] at this
  · intro x hx
    obtain ⟨xS, g⟩ := mce.1 hx
    have := h.n a xS (j := i) (by rw [g]; exact n)
    rwa [g] at this

theorem fc (s : Sj S c) : (Fb S c).card = 4 ∧ (Fb S c).biUnion id = S ∧
    ∀ A ∈ Fb S c, A.Nonempty := by
  refine ⟨?_, ?_, fun A hA => ?_⟩
  · rw [Fb, Finset.card_image_of_injective]
    · rfl
    · intro i j q
      by_contra n
      exact cz1 s n q
  · ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨A, hA, hx⟩
      obtain ⟨i, rfl⟩ := mfb.1 hA
      exact (mce.1 hx).1
    · intro hx
      exact ⟨_, mfb.2 ⟨c x, rfl⟩, mce.2 ⟨hx, rfl⟩⟩
  · obtain ⟨i, rfl⟩ := mfb.1 hA
    obtain ⟨x, hx, g⟩ := s i
    exact ⟨x, mce.2 ⟨hx, g⟩⟩

end A

end

end PG.Fa
