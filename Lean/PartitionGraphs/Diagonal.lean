import PartitionGraphs.Pivot
namespace PG.Arith
open Filter
variable {ι R V : Type} [CommRing R] [DecidableEq ι] [Fintype ι]
variable [AddCommGroup V] [Module ℝ V]
def computeSig (order : List (ι × ι)) (sign : R → ℤ) (M : Tab ι R) : ℤ :=
  let T := diagonalize order sign (Fintype.card ι) Finset.univ M
  ∑ i, sign (T i i)

theorem sgzero (x : ℝ) : sgn x = 0 ↔ x = 0 := by
  unfold sgn
  split_ifs <;> norm_num <;> grind

omit [DecidableEq ι] in
theorem endSig (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ V)
    (h : ∀ i j, i ≠ j → B (b i) (b j) = 0) :
    signature B.toQuadraticMap = ∑ i, sgn (B (b i) (b i)) := by
  let _ : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
  have o : B.toQuadraticMap.associated.IsOrthoᵢ b := by
    intro i j e
    change QuadraticMap.associatedHom ℝ B.toQuadraticMap (b i) (b j) = 0
    rw [QuadraticMap.associated_toQuadraticMap, h i j e, h j i e.symm, add_zero, smul_zero]
  exact diagSig (w := fun i => B (b i) (b i)) ⟨QuadraticForm.isometryEquivWeightedSumSquares _ b o⟩

variable (order : List (ι × ι)) (sign : R → ℤ) (L : Filter (R →+* ℝ))
    (complete : ∀ p, p ∈ order) (correct : ∀ x, ∀ᶠ φ in L, sgn (φ x) = sign x)

include complete correct in
theorem pivotSound (n : ℕ) (s : Finset ι) (card : s.card ≤ n) (M : Tab ι R) :
    ∀ᶠ φ in L, ∀ (W : Type) [AddCommGroup W] [Module ℝ W], ∀ (B : LinearMap.BilinForm ℝ W), (∀ x y, B x y = B y x) → ∀ b : Module.Basis ι ℝ W, chart B b s M φ →
      signature B.toQuadraticMap = ∑ i, sign (diagonalize order sign n s M i i) := by
  induction n generalizing M s with
  | zero =>
    have e : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    filter_upwards [eventually_all.mpr (fun i => correct (M i i))] with φ h
    intro W _ _ B sym b a
    rw [endSig B b (fun i j t => a.2 i j (by simp) t)]
    simp only [a.1,h,diagonalize]
  | succ n ih =>
    rw [diagonalize]
    cases v : findPivot order sign s M with
    | some p =>
      obtain ⟨i,j⟩ := p
      have w : i ∈ s ∧ j ∈ s ∧ sign (pivot M i j) ≠ 0 := by
        apply of_decide_eq_true
        have q := List.find?_some v
        exact q
      have k : (s.erase i).card ≤ n := by rw [Finset.card_erase_of_mem w.1]; omega
      filter_upwards [ih _ k (move M i j), correct (pivot M i j)] with φ c a
      intro W _ _ B sym b h
      obtain ⟨b', hb⟩ := h.moveStep sym i j w.1 w.2.1 (fun t => w.2.2 (a.symm.trans ((sgzero _).mpr t)))
      exact c W B sym b' hb
    | none =>
      have u (i j : ι) (hi : i ∈ s) (hj : j ∈ s) : sign (pivot M i j) = 0 := by
        by_contra t
        exact (List.find?_eq_none.mp v (i,j) (complete _)) (decide_eq_true ⟨hi,hj,t⟩)
      filter_upwards [eventually_all.mpr (fun i => correct (M i i)),
        eventually_all.mpr (fun i => eventually_all.mpr (fun j => correct (pivot M i j)))] with φ d e
      intro W _ _ B sym b h
      have z (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
          B (b i) (b i) + B (b i) (b j) + B (b j) (b i) + B (b j) (b j) = 0 := by
        have a := (sgzero _).mp ((e i j).trans (u i j hi hj))
        simpa only [pivot, map_add, ← h.1] using a
      rw [endSig B b]
      · simp only [h.1, d]
      · intro i j ne
        by_cases hi : i ∈ s
        · by_cases hj : j ∈ s
          · linarith [z i i hi hi, z j j hj hj, z i j hi hj, sym (b i) (b j)]
          · exact (sym _ _).trans (h.2 _ _ hj ne.symm)
        · exact h.2 _ _ hi ne
end PG.Arith
