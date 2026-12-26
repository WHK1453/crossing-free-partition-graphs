import PartitionGraphs.Fa5

namespace PG.Fa

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℝ W]
variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V}

theorem pg {I : Type*} [Fintype I] (M : I → Submodule ℝ W) (hM : ∀ i, M i ≠ ⊤) (w : W)
    (s : V → ℝ) (h : ∀ x ∈ S, s x ≠ 0 → 0 < s x * e w x) :
    ∃ w', (∀ x ∈ S, s x ≠ 0 → 0 < s x * e w' x) ∧ ∀ i, w' ∉ M i := by
  classical
  obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top M hM
  obtain ⟨t, _, tz, tp⟩ := sm (S.filter fun x => s x ≠ 0) (fun x => s x * e w x)
    (fun x => s x * e g x) (fun x hx => h x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)
    (Finset.univ.image fun i => if q : ∃ t : ℝ, w + t • g ∈ M i then q.choose else 0)
  refine ⟨w + t • g, fun x hx q => ?_, fun i hi => tz (Finset.mem_image.2
    ⟨i, Finset.mem_univ _, ?_⟩)⟩
  · have := tp x (Finset.mem_filter.2 ⟨hx, q⟩)
    rw [adx, smx]
    linarith
  · have q : ∃ t : ℝ, w + t • g ∈ M i := ⟨t, hi⟩
    rw [dite_eq_left q]
    by_contra n
    have a := (M i).sub_mem q.choose_spec hi
    have b : w + q.choose • g - (w + t • g) = (q.choose - t) • g := by module
    rw [b, (M i).smul_mem_iff (sub_ne_zero.2 n)] at a
    exact hg i a

theorem gv (d : Module.finrank ℝ W = 4) (v : ℕ → W) (s : ℕ → V → ℝ)
    (h : ∀ n, ∀ x ∈ S, s n x ≠ 0 → 0 < s n x * e (v n) x) : ∀ m : ℕ, ∃ v' : ℕ → W,
    (∀ n, ∀ x ∈ S, s n x ≠ 0 → 0 < s n x * e (v' n) x) ∧
    ∀ T : Finset ℕ, T ⊆ Finset.range m → T.card ≤ 4 → LinearIndepOn ℝ v' (T : Set ℕ) := by
  classical
  intro m
  induction m with
  | zero =>
    refine ⟨v, h, fun T hT _ => ?_⟩
    have : T = ∅ := by
      rw [Finset.range_zero] at hT
      exact Finset.subset_empty.1 hT
    rw [this, Finset.coe_empty]
    exact linearIndepOn_empty _ _
  | succ m ih =>
    obtain ⟨u, a, b⟩ := ih
    obtain ⟨w, w1, w2⟩ := pg (e := e) (S := S)
      (fun T : ((Finset.range m).powerset.filter fun T => T.card ≤ 3) =>
        Submodule.span ℝ (((T : Finset ℕ).image u : Finset W) : Set W)) (fun T q => by
        have c := finrank_span_finset_le_card (R := ℝ) ((T : Finset ℕ).image u)
        have c' : ((T : Finset ℕ).image u).card ≤ 3 :=
          Finset.card_image_le.trans (Finset.mem_filter.1 T.2).2
        rw [Set.finrank, q, finrank_top, d] at c
        omega) (u m) (s m) (a m)
    have eq : ∀ n, n ≠ m → Function.update u m w n = u n := fun n q =>
      Function.update_of_ne q _ _
    refine ⟨Function.update u m w, fun n x hx q => ?_, fun T hT c => ?_⟩
    · by_cases z : n = m
      · rw [z] at q ⊢
        rw [Function.update_self]
        exact w1 x hx q
      · rw [eq n z]
        exact a n x hx q
    · by_cases z : m ∈ T
      · have c' := Finset.card_erase_of_mem z
        have T' : T.erase m ⊆ Finset.range m := fun n hn => by
          obtain ⟨p, q⟩ := Finset.mem_erase.1 hn
          have := Finset.mem_range.1 (hT q)
          exact Finset.mem_range.2 (by omega)
        have E : Set.EqOn u (Function.update u m w) ((T.erase m : Finset ℕ) : Set ℕ) :=
          fun n hn => (eq n (Finset.mem_erase.1 (Finset.mem_coe.1 hn)).1).symm
        rw [← Finset.insert_erase z, Finset.coe_insert, linearIndepOn_insert
          (fun q => Finset.notMem_erase m T (Finset.mem_coe.1 q))]
        refine ⟨(b _ T' (by omega)).congr E, ?_⟩
        rw [Function.update_self, ← E.image_eq, ← Finset.coe_image]
        exact w2 ⟨T.erase m, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 T', by omega⟩⟩
      · have T' : T ⊆ Finset.range m := fun n hn => by
          have := Finset.mem_range.1 (hT hn)
          have : n ≠ m := fun q => z (by rw [← q]; exact hn)
          exact Finset.mem_range.2 (by omega)
        refine (b T T' c).congr fun n hn => (eq n fun q => z ?_).symm
        rw [← q]
        exact Finset.mem_coe.1 hn

def ed (i j : Fin 4) : ℕ :=
  match i, j with
  | 0, 1 => 0 | 1, 0 => 0 | 0, 2 => 1 | 2, 0 => 1 | 0, 3 => 2 | 3, 0 => 2
  | 1, 2 => 3 | 2, 1 => 3 | 1, 3 => 4 | 3, 1 => 4 | 2, 3 => 5 | 3, 2 => 5
  | _, _ => 0

def pp : ℕ → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)

theorem pp1 : ∀ i j : Fin 4, i ≠ j → (i < j ∧ pp (ed i j) = (i, j)) ∨
    (¬i < j ∧ pp (ed i j) = (j, i)) := by decide

theorem pp2 : ∀ i j : Fin 4, ed i j < 6 := by decide

theorem pp3 : ∀ i j : Fin 4, ed i j = ed j i := by decide

theorem nd : ∀ i j k l : Fin 4, Dq i j k l → ed i j ≠ ed k l ∧ ed i j ≠ ed i k ∧
    ed i j ≠ ed i l ∧ ed i j ≠ ed k j ∧ ed i j ≠ ed l j ∧ ed k l ≠ ed i k ∧ ed k l ≠ ed i l ∧
    ed k l ≠ ed k j ∧ ed k l ≠ ed l j ∧ ed i k ≠ ed i l ∧ ed i k ≠ ed k j ∧ ed i k ≠ ed l j ∧
    ed i l ≠ ed k j ∧ ed i l ≠ ed l j ∧ ed k j ≠ ed l j := by decide +kernel

def Gd (L : Fin 4 → Fin 4 → W) : Prop :=
  ∀ a b : Fin 4 → Fin 4, Function.Injective (fun t => ed (a t) (b t)) →
    LinearIndependent ℝ fun t => L (a t) (b t)

theorem ge (d : Module.finrank ℝ W = 4) {c : V → Fin 4} (o : Ok e S c) :
    ∃ L, Hs e S L c ∧ Gd L := by
  obtain ⟨sj, M, a, r⟩ := o
  let s : ℕ → V → ℝ := fun n x => if c x = (pp n).1 then 1 else if c x = (pp n).2 then -1 else 0
  have pn : ∀ n, (pp n).1 ≠ (pp n).2 := by
    intro n
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | (n + 5) => exact (by decide : (2 : Fin 4) ≠ 3)
  obtain ⟨v, v1, v2⟩ := gv (e := e) (S := S) d (fun n => M (pp n).1 (pp n).2) s
    (fun n x hx q => by
      simp only [s] at q ⊢
      split_ifs at q ⊢ with q1 q2
      · rw [one_mul, ← q1]
        exact r x hx _ (by rw [q1]; exact (pn n).symm)
      · have := r.n a hx (j := (pp n).1) (by rw [q2]; exact pn n)
        rw [q2] at this
        linarith
      · exact absurd rfl q) 6
  let g : Fin 4 → Fin 4 → ℝ := fun i j => if i < j then 1 else -1
  have g0 : ∀ i j, g i j ≠ 0 := by
    intro i j
    simp only [g]
    split_ifs <;> norm_num
  refine ⟨fun i j => g i j • v (ed i j), ⟨fun i j n => ?_, sj, LinearMap.id, fun x hx j hj => ?_⟩,
    fun a b q => ?_⟩
  · show g j i • v (ed j i) = -(g i j • v (ed i j))
    rw [pp3 j i, ← neg_smul]
    congr 1
    simp only [g]
    rcases lt_or_gt_of_ne n with h | h
    · rw [ite_eq_left h, ite_eq_right (lt_asymm h)]
    · rw [ite_eq_left h, ite_eq_right (lt_asymm h), neg_neg]
  · show 0 < e (g (c x) j • v (ed (c x) j)) x
    rw [smx]
    simp only [g]
    rcases pp1 (c x) j hj.symm with ⟨h, k⟩ | ⟨h, k⟩
    · have z := v1 (ed (c x) j) x hx
      have w : s (ed (c x) j) x = 1 := by simp only [s, k, ite_true]
      rw [w] at z
      rw [ite_eq_left h]
      exact z one_ne_zero
    · have z := v1 (ed (c x) j) x hx
      have w : s (ed (c x) j) x = -1 := by simp only [s, k, ite_true, hj.symm, ite_false]
      rw [w] at z
      rw [ite_eq_right h]
      exact z (by norm_num)
  · have i1 : LinearIndependent ℝ fun t => v (ed (a t) (b t)) := by
      have := v2 (Finset.univ.image fun t => ed (a t) (b t))
        (fun n hn => by
          obtain ⟨t, _, h⟩ := Finset.mem_image.1 hn
          rw [← h]
          exact Finset.mem_range.2 (pp2 _ _))
        (Finset.card_image_le.trans (by simp))
      refine LinearIndependent.comp this (fun t => ⟨ed (a t) (b t), Finset.mem_coe.2
        (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩) fun t u h => q (congrArg Subtype.val h)
    have := i1.units_smul fun t => Units.mk0 _ (g0 (a t) (b t))
    exact this

theorem f4 {L : Fin 4 → Fin 4 → W} (g : Gd L) {a1 b1 a2 b2 a3 b3 a4 b4 : Fin 4}
    (h : ed a1 b1 ≠ ed a2 b2 ∧ ed a1 b1 ≠ ed a3 b3 ∧ ed a1 b1 ≠ ed a4 b4 ∧ ed a2 b2 ≠ ed a3 b3 ∧
      ed a2 b2 ≠ ed a4 b4 ∧ ed a3 b3 ≠ ed a4 b4) :
    LinearIndependent ℝ ![L a1 b1, L a2 b2, L a3 b3, L a4 b4] := by
  have := g ![a1, a2, a3, a4] ![b1, b2, b3, b4] (by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    intro t u
    fin_cases t <;> fin_cases u <;> simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm,
      h4.symm, h5.symm, h6.symm])
  convert this using 1
  funext t
  fin_cases t <;> rfl

theorem f5 {v1 v2 v3 v4 : W} (h : LinearIndependent ℝ ![v1, v2, v3, v4]) {x y z w : ℝ}
    (k : x • v1 + y • v2 + z • v3 + w • v4 = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have := Fintype.linearIndependent_iff.1 h ![x, y, z, w] (by
    rw [Fin.sum_univ_four]
    exact k)
  exact ⟨this 0, this 1, this 2, this 3⟩

theorem f6 (d : Module.finrank ℝ W = 4) {v1 v2 v3 v4 : W}
    (h : LinearIndependent ℝ ![v1, v2, v3, v4]) (u : W) :
    ∃ x y z w : ℝ, u = x • v1 + y • v2 + z • v3 + w • v4 := by
  have := h.span_eq_top_of_card_eq_finrank (by rw [d]; rfl)
  have m : u ∈ Submodule.span ℝ (Set.range ![v1, v2, v3, v4]) := by
    rw [this]
    exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 m
  rw [Fin.sum_univ_four] at hg
  exact ⟨g 0, g 1, g 2, g 3, hg.symm⟩

end A

end

end PG.Fa
