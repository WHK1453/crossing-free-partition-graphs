import PartitionGraphs.Te2

namespace PG.Te

noncomputable section

variable {n m : ℕ}

def Sg (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

theorem Sg.s {a b : ℝ} (h : Sg a b) : Sg b a := ⟨h.1.symm, h.2.symm⟩

theorem Sg.z {a b : ℝ} (h : Sg a b) (n : a ≠ 0) : 0 < a * b := by
  rcases lt_or_gt_of_ne n with t | t
  · exact mul_pos_of_neg_of_neg t (h.2.1 t)
  · exact mul_pos t (h.1.1 t)

def Dm (c' c : Fin n → ℝ) : Prop := ∀ i, (0 < c' i → 0 < c i) ∧ (c' i < 0 → c i < 0)

def Md (X : Fin n → E m) (I : Fin m → Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i => X (I i)

theorem mi (X : Fin n → E m) : ∀ (N : ℕ) (c : Fin n → ℝ),
    (Finset.univ.filter fun i => c i ≠ 0).card = N → c ≠ 0 → ∑ i, c i • X i = 0 →
    ∃ c' : Fin n → ℝ, Dm c' c ∧ ∑ i, c' i • X i = 0 ∧ ∃ a, c' a ≠ 0 ∧
      ∀ e : Fin n → ℝ, (∀ i, c' i = 0 ∨ i = a → e i = 0) → ∑ i, e i • X i = 0 → e = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro c hN c0 cX
    obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
      by_contra h
      push Not at h
      exact c0 (funext h)
    by_cases h : ∀ e : Fin n → ℝ, (∀ i, c i = 0 ∨ i = a → e i = 0) → ∑ i, e i • X i = 0 → e = 0
    · exact ⟨c, fun i => ⟨id, id⟩, cX, a, ha, h⟩
    · push Not at h
      obtain ⟨e, e1, e2, e3⟩ := h
      obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
        by_contra h
        push Not at h
        exact e3 (funext h)
      obtain ⟨b, hb, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => e i ≠ 0)
        (fun i => |c i| / |e i|) ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
      have eb : e b ≠ 0 := (Finset.mem_filter.1 hb).2
      obtain ⟨t, ht⟩ : ∃ t, t = -c b / e b := ⟨_, rfl⟩
      have l : ∀ i, |t * e i| ≤ |c i| := by
        intro i
        by_cases z : e i = 0
        · rw [z, mul_zero, abs_zero]
          exact abs_nonneg _
        · have u := hm i (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
          have v : |t| = |c b| / |e b| := by rw [ht, abs_div, abs_neg]
          rw [abs_mul, v]
          exact (le_div_iff₀ (abs_pos.2 z)).1 u
      have d : Dm (fun i => c i + t * e i) c := by
        intro i
        have u := l i
        constructor
        · intro (p : 0 < c i + t * e i)
          by_contra q
          rw [abs_of_nonpos (not_lt.1 q)] at u
          linarith [le_abs_self (t * e i)]
        · intro (p : c i + t * e i < 0)
          by_contra q
          rw [abs_of_nonneg (not_lt.1 q)] at u
          linarith [neg_abs_le (t * e i)]
      have cb : c b ≠ 0 := fun z => eb (e1 b (Or.inl z))
      have sb : ∑ i, (c i + t * e i) • X i = 0 := by
        have : ∀ i, (c i + t * e i) • X i = c i • X i + t • (e i • X i) := fun i => by module
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.smul_sum,
          cX, e2, smul_zero, add_zero]
      have sl : (Finset.univ.filter fun i => c i + t * e i ≠ 0).card < N := by
        rw [← hN]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun q => ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z => ?_⟩
          apply (Finset.mem_filter.1 hi).2
          rw [z, e1 i (Or.inl z), mul_zero, add_zero]
        · have u : b ∈ Finset.univ.filter fun i => c i ≠ 0 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, cb⟩
          rw [← q] at u
          apply (Finset.mem_filter.1 u).2
          rw [ht, div_mul_cancel₀ _ eb, add_neg_cancel]
      obtain ⟨c', d', r⟩ := ih _ sl (fun i => c i + t * e i) rfl (fun z => ha (by
        have u : c a + t * e a = 0 := congrFun z a
        rw [e1 a (Or.inr rfl), mul_zero, add_zero] at u
        exact u)) sb
      exact ⟨c', fun i => ⟨fun p => (d i).1 ((d' i).1 p), fun p => (d i).2 ((d' i).2 p)⟩, r⟩

theorem dl {X : Fin n → E m} {I : Fin m → Fin n} :
    (Md X I).det ≠ 0 ↔ LinearIndependent ℝ fun i => X (I i) := by
  have t := Matrix.linearIndependent_row_iff_isUnit (A := Md X I)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at t
  exact t.symm

theorem bx {X : Fin n → E m} {J : Fin m → Fin n} (j : (Md X J).det ≠ 0) {T : Set (Fin n)}
    (h : LinearIndepOn ℝ X T) : ∃ I : Fin m → Fin n, (Md X I).det ≠ 0 ∧ T ⊆ Set.range I := by
  classical
  obtain ⟨b, _, b1, b2, b3⟩ := exists_linearIndepOn_extension h (Set.subset_univ T)
  have s : (⊤ : Submodule ℝ (E m)) ≤ Submodule.span ℝ (Set.range fun i : b => X i) := by
    have w := dl.1 j
    have u := w.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin, Module.finrank_fin_fun])
    rw [← u, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have v := b2 (Set.mem_image_of_mem X (Set.mem_univ (J i)))
    rwa [Set.image_eq_range] at v
  let B := Module.Basis.mk b3 s
  have : Fintype b := Fintype.ofFinite b
  have cr : Fintype.card b = m := by
    have u := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at u
    exact u.symm
  let e : Fin m ≃ b := (Fintype.equivFinOfCardEq cr).symm
  refine ⟨fun i => (e i).1, dl.2 ?_, fun x hx => ⟨e.symm ⟨x, b1 hx⟩, ?_⟩⟩
  · exact LinearIndependent.comp b3 e e.injective
  · show (e (e.symm ⟨x, b1 hx⟩)).1 = x
    rw [e.apply_symm_apply]

theorem cr (X : Fin n → E m) (I : Fin m → Fin n) (a : Fin n) :
    (Md X I).det • X a = ∑ i, (Md X (Function.update I i a)).det • X (I i) := by
  have t := Matrix.mulVec_cramer (Md X I).transpose (X a)
  rw [Matrix.det_transpose] at t
  rw [← t]
  ext j
  rw [Finset.sum_apply]
  show ∑ i : Fin m, _ = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.cramer_transpose_apply]
  have u : (Md X I).updateRow i (X a) = Md X (Function.update I i a) := by
    ext p q
    rw [Matrix.updateRow_apply]
    show _ = X (Function.update I i a p) q
    rw [Function.update_apply]
    split_ifs <;> rfl
  rw [u]
  show X (I i) j * _ = _ * X (I i) j
  exact mul_comm _ _

theorem dp {X Y : Fin n → E m} (h : ∀ I, Sg (Md X I).det (Md Y I).det) {J : Fin m → Fin n}
    (j : (Md X J).det ≠ 0) {c : Fin n → ℝ} (c0 : c ≠ 0) (cX : ∑ i, c i • X i = 0) :
    ∃ c' : Fin n → ℝ, c' ≠ 0 ∧ Dm c' c ∧ ∑ i, c' i • Y i = 0 := by
  obtain ⟨c1, d1, c1X, a, ha, r⟩ := mi X _ c rfl c0 cX
  let T : Finset (Fin n) := Finset.univ.filter fun i => c1 i ≠ 0 ∧ i ≠ a
  have mT : ∀ i, i ∈ T ↔ c1 i ≠ 0 ∧ i ≠ a := fun i => by simp [T]
  have li : LinearIndepOn ℝ X (T : Set (Fin n)) := by
    rw [linearIndepOn_finset_iff]
    intro g hg i hi
    have u := r (fun i => if i ∈ T then g i else 0) (fun i hi => by
      refine ite_eq_right fun q => ?_
      rcases hi with p | p
      · exact ((mT i).1 q).1 p
      · exact ((mT i).1 q).2 p) (by
      rw [← hg, ← Finset.sum_subset (Finset.subset_univ T)]
      · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
      · intro i _ hi
        rw [ite_eq_right hi, zero_smul])
    have v : (if i ∈ T then g i else 0) = 0 := congrFun u i
    rwa [ite_eq_left hi] at v
  obtain ⟨I, i1, i2⟩ := bx j li
  have gl := dl.1 i1
  have ij : Function.Injective I := fun p q e => gl.injective (by
    show X (I p) = X (I q)
    rw [e])
  have sr : ∀ f : Fin n → ℝ, (∀ i, i ∉ Set.range I → f i = 0) →
      ∑ i, f i • X i = ∑ i, f (I i) • X (I i) := fun f hf =>
    (Fintype.sum_of_injective I ij (fun i => f (I i) • X (I i)) (fun i => f i • X i)
      (fun i hi => by rw [hf i hi, zero_smul]) fun _ => rfl).symm
  have nr : ∀ i, i ∉ Set.range I → i ≠ a → c1 i = 0 := by
    intro i hi q
    by_contra z
    exact hi (i2 (Finset.mem_coe.2 ((mT i).2 ⟨z, q⟩)))
  have lz := Fintype.linearIndependent_iff.1 gl
  have aI : ∀ i, I i ≠ a := by
    intro p e
    have u := sr c1 fun i hi => nr i hi fun q => hi ⟨p, by rw [e, q]⟩
    rw [c1X] at u
    have v := lz (fun i => c1 (I i)) u.symm p
    exact ha (by rw [← e]; exact v)
  let D := (Md X I).det
  let D' := (Md Y I).det
  let s : Fin m → ℝ := fun i => (Md X (Function.update I i a)).det
  let s' : Fin m → ℝ := fun i => (Md Y (Function.update I i a)).det
  have hD : D ≠ 0 := i1
  have DD : 0 < D * D' := (h I).z i1
  have rl : ∀ i, c1 a * s i + D * c1 (I i) = 0 := by
    apply lz
    have u := sr (fun i => if i = a then 0 else c1 i) fun i hi => by
      by_cases q : i = a
      · exact ite_eq_left q
      · rw [ite_eq_right q]
        exact nr i hi q
    have v : ∑ i, (if i = a then 0 else c1 i) • X i = -(c1 a • X a) := by
      have w : ∀ i, (if i = a then (0 : ℝ) else c1 i) • X i =
          c1 i • X i - if i = a then c1 a • X a else 0 := by
        intro i
        split_ifs with q
        · rw [q, zero_smul, sub_self]
        · rw [sub_zero]
      rw [Finset.sum_congr rfl fun i _ => w i, Finset.sum_sub_distrib, c1X, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ a), zero_sub]
    have v' : ∑ i, (if I i = a then 0 else c1 (I i)) • X (I i) = ∑ i, c1 (I i) • X (I i) :=
      Finset.sum_congr rfl fun i _ => by rw [ite_eq_right (aI i)]
    have x := cr X I a
    have y : ∑ i, (c1 a * s i + D * c1 (I i)) • X (I i) =
        c1 a • ∑ i, s i • X (I i) + D • ∑ i, c1 (I i) • X (I i) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by module
    rw [y, ← x, ← v', ← u, v]
    module
  let c' : Fin n → ℝ := fun j =>
    c1 a * D * ((if j = a then D' else 0) - ∑ i, if j = I i then s' i else 0)
  have ca : c' a = c1 a * (D * D') := by
    show c1 a * D * ((if a = a then D' else 0) - ∑ i, if a = I i then s' i else 0) = _
    rw [ite_eq_left rfl, Finset.sum_eq_zero fun i _ => ite_eq_right fun q => aI i q.symm]
    ring
  have ci : ∀ p, c' (I p) = -(c1 a * D * s' p) := by
    intro p
    show c1 a * D * ((if I p = a then D' else 0) - ∑ i, if I p = I i then s' i else 0) = _
    rw [ite_eq_right (aI p), Finset.sum_eq_single p (fun i _ q => ite_eq_right fun e =>
      q (ij e).symm) fun q => absurd (Finset.mem_univ p) q, ite_eq_left rfl]
    ring
  have cz : ∀ i, i ∉ Set.range I → i ≠ a → c' i = 0 := by
    intro i hi q
    show c1 a * D * ((if i = a then D' else 0) - ∑ t, if i = I t then s' t else 0) = 0
    rw [ite_eq_right q, Finset.sum_eq_zero fun t _ => ite_eq_right fun q => hi ⟨t, q.symm⟩]
    ring
  refine ⟨c', fun z => ?_, fun i => ?_, ?_⟩
  · have u : c' a = 0 := congrFun z a
    rw [ca] at u
    exact mul_ne_zero ha DD.ne' u
  · have w : (0 < c' i → 0 < c1 i) ∧ (c' i < 0 → c1 i < 0) := by
      by_cases q : i = a
      · rw [q, ca]
        exact ⟨fun p => pos_of_mul_pos_left p DD.le, fun p => neg_of_mul_neg_left p DD.le⟩
      · by_cases q' : i ∈ Set.range I
        · obtain ⟨p, rfl⟩ := q'
          rw [ci]
          have ss := h (Function.update I p a)
          have e : D * D * c1 (I p) = -(c1 a * D * s p) := by linear_combination D * rl p
          by_cases z : s' p = 0
          · rw [z]
            simp
          · have w := ss.s.z z
            have w' : 0 < s' p * s p := w
            have g : D * D * (s' p * s' p) * c1 (I p) = -(c1 a * D * s' p) * (s' p * s p) := by
              linear_combination s' p * s' p * e
            have k : 0 < D * D * (s' p * s' p) :=
              mul_pos (mul_self_pos.2 hD) (mul_self_pos.2 z)
            constructor
            · intro x
              have := mul_pos x w'
              rw [← g] at this
              exact pos_of_mul_pos_right this k.le
            · intro x
              have := mul_neg_of_neg_of_pos x w'
              rw [← g] at this
              exact neg_of_mul_neg_right this k.le
        · rw [cz i q' q]
          exact ⟨fun p => absurd p (lt_irrefl _), fun p => absurd p (lt_irrefl _)⟩
    exact ⟨fun p => (d1 i).1 (w.1 p), fun p => (d1 i).2 (w.2 p)⟩
  · have x := cr Y I a
    have y : ∀ j, c' j • Y j = (c1 a * D) • ((if j = a then D' • Y a else 0) -
        ∑ i, if j = I i then s' i • Y (I i) else 0) := by
      intro j
      have w : (∑ i, if j = I i then s' i else 0) • Y j =
          ∑ i, if j = I i then s' i • Y (I i) else 0 := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with q
        · rw [q]
        · exact zero_smul _ _
      have w' : (if j = a then D' else 0) • Y j = if j = a then D' • Y a else 0 := by
        split_ifs with q
        · rw [q]
        · exact zero_smul _ _
      rw [← w, ← w', ← sub_smul, smul_smul]
    rw [Finset.sum_congr rfl fun j _ => y j, ← Finset.smul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a), Finset.sum_comm]
    have w : ∀ i, ∑ j, (if j = I i then s' i • Y (I i) else 0) = s' i • Y (I i) := fun i => by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl fun i _ => w i, ← x, sub_self, smul_zero]

end

end PG.Te
