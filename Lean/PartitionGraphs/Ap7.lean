import PartitionGraphs.Ap6

set_option maxRecDepth 100000

namespace PG.Ap

theorem i1 : ij 4 30 (tb 4 T1) = true := by decide +kernel

theorem i2 : ij 3 40 (tb 3 T5) = true := by decide +kernel

theorem s1 : sb 4 30 4 (tb 4 T1) (gc C1) N1 = true := by decide +kernel

theorem s2 : sb 3 40 5 (tb 3 T5) (gc C5) N5 = true := by decide +kernel

theorem b1 : wk 4 30 4 (tb 4 T1) (gc C1) W1 [12, 17, 22, 27] = true := by decide +kernel

theorem b2 : wk 3 40 5 (tb 3 T5) (gc C5) W5 [] = true := by decide +kernel

theorem e1 : (A1.all fun a => ao 4 30 4 (tb 4 T1) (gc C1) a) = true := by decide +kernel

theorem e2 : (A2.all fun a => ao 3 40 5 (tb 3 T5) (gc C5) a) = true := by decide +kernel

theorem y1 : cy 30 (gc C1) [12, 17, 22, 27] B1 0 1 L1 M1 = true := by decide +kernel

theorem y2 : cy 40 (gc C5) [] B2 0 1 L2 M2 = true := by decide +kernel

theorem t1 (U : Finset ℕ) (u : U ⊆ Finset.range 30) (e : ∀ a, a < 4 → ∃ i ∈ U, C1.getD i 0 = a)
    (g : 4 < U.card) : Ri T1 C1 4 4 U ↔ Finset.range 30 \ U ⊆ {12, 17, 22, 27} := by
  rw [mn (x0 := 0) (y0 := 1) (x1 := 2) (y1 := 3) (by omega) i1 s1 b1 e1 y1 rfl
    (by decide +kernel) (by decide +kernel) U u e g]
  constructor
  · intro h i hi
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hi
    by_contra n
    exact b (h i (Finset.mem_range.1 a) fun z => n (by simpa using z))
  · intro h i hi n
    by_contra b
    have z := h (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hi, b⟩)
    exact n (by simpa using z)

theorem t2 (U : Finset ℕ) (u : U ⊆ Finset.range 40) (e : ∀ a, a < 5 → ∃ i ∈ U, C5.getD i 0 = a)
    (g : 5 < U.card) : Ri T5 C5 3 5 U ↔ U = Finset.range 40 := by
  rw [mn (x0 := 0) (y0 := 1) (x1 := 8) (y1 := 9) (by omega) i2 s2 b2 e2 y2 rfl
    (by decide +kernel) (by decide +kernel) U u e g]
  constructor
  · intro h
    exact Finset.Subset.antisymm u fun i hi => h i (Finset.mem_range.1 hi) (by simp)
  · intro h i hi _
    rw [h]
    exact Finset.mem_range.2 hi

theorem q1 : ∀ D ∈ ({12, 17, 22, 27} : Finset ℕ).powerset, 4 < (Finset.range 30 \ D).card ∧
    ∀ a, a < 4 → ∃ i ∈ Finset.range 30 \ D, C1.getD i 0 = a := by decide +kernel

theorem q2 : (({12, 17, 22, 27} : Finset ℕ).powerset.image fun D => Finset.range 30 \ D).card =
    16 := by decide +kernel

theorem t3 : ∃ P : Vx ((Finset.range 30 \ {12, 17, 22, 27}).image (Xp T1 4)) 4,
    P.1 = (Finset.range 4).image (Pt T1 C1 4 (Finset.range 30 \ {12, 17, 22, 27})) ∧
      (G ((Finset.range 30 \ {12, 17, 22, 27}).image (Xp T1 4)) 4).IsIsolated P ∧
      ∃ Q, P ≠ Q := by
  rw [pt_pu, xp_pt]
  exact md' (x0 := 0) (y0 := 1) (x1 := 2) (y1 := 3) (by omega) i1 s1 b1 (by decide +kernel)
    (by decide +kernel) _ Finset.sdiff_subset (q1 _ (Finset.mem_powerset_self _)).2
    fun i hi n => Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hi, by simpa using n⟩

end PG.Ap

namespace PG

open Ap

theorem a1 :
    (∀ U : Finset ℕ, U ⊆ Finset.range 30 → (∀ a, a < 4 → ∃ i ∈ U, C1.getD i 0 = a) →
      4 < U.card → (Ri T1 C1 4 4 U ↔ Finset.range 30 \ U ⊆ {12, 17, 22, 27})) ∧
    ∀ U : Finset ℕ, U ⊆ Finset.range 40 → (∀ a, a < 5 → ∃ i ∈ U, C5.getD i 0 = a) →
      5 < U.card → (Ri T5 C5 3 5 U ↔ U = Finset.range 40) := ⟨t1, t2⟩

theorem a1n : Set.ncard {U : Finset ℕ | U ⊆ Finset.range 30 ∧
    (∀ a, a < 4 → ∃ i ∈ U, C1.getD i 0 = a) ∧ 4 < U.card ∧ Ri T1 C1 4 4 U} = 16 := by
  have h : {U : Finset ℕ | U ⊆ Finset.range 30 ∧
      (∀ a, a < 4 → ∃ i ∈ U, C1.getD i 0 = a) ∧ 4 < U.card ∧ Ri T1 C1 4 4 U} =
      ((({12, 17, 22, 27} : Finset ℕ).powerset.image fun D => Finset.range 30 \ D :
        Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    ext U
    rw [Finset.mem_coe, Finset.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, e, g, r⟩
      exact ⟨_, Finset.mem_powerset.2 ((t1 U u e g).1 r), Finset.sdiff_sdiff_eq_self u⟩
    · rintro ⟨D, hD, rfl⟩
      obtain ⟨g, e⟩ := q1 D hD
      refine ⟨Finset.sdiff_subset, e, g, (t1 _ Finset.sdiff_subset e g).2 fun i hi => ?_⟩
      obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hi
      by_contra n
      exact b (Finset.mem_sdiff.2 ⟨a, fun z => n (Finset.mem_powerset.1 hD z)⟩)
  rw [h, Set.ncard_coe_finset, q2]

end PG
