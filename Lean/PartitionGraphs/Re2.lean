import PartitionGraphs.Com

namespace PG.Re

noncomputable section

open Finset

def v4 (a b c d : ℝ) : E 4 := ![a, b, c, d]

def l4 (a b c d : ℝ) : E 4 →ₗ[ℝ] ℝ :=
  a • LinearMap.proj 0 + b • LinearMap.proj 1 + c • LinearMap.proj 2 + d • LinearMap.proj 3

theorem l4v (a b c d x y z w : ℝ) : l4 a b c d (v4 x y z w) = a * x + b * y + c * z + d * w := by
  simp [l4, v4]

def aa : E 4 := v4 1 1 0 0

def b1 : E 4 := v4 1 0 0 0

def b2 : E 4 := v4 0 1 0 0

def b3 : E 4 := v4 0 0 1 0

def b4 : E 4 := v4 0 0 0 1

theorem v4n {a b c d a' b' c' d' : ℝ} (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c' ∨ d ≠ d') :
    v4 a b c d ≠ v4 a' b' c' d' := by
  intro e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have e3 := congrFun e 3
  simp [v4] at e0 e1 e2 e3
  tauto

theorem ai5 : AffineIndependent ℝ ![aa, b1, b2, b3, b4] := by
  rw [affineIndependent_iff_of_fintype]
  intro w h0 h1 i
  rw [Finset.weightedVSub_eq_linear_combination _ h0] at h1
  have e0 := congrFun h1 0
  have e1 := congrFun h1 1
  have e2 := congrFun h1 2
  have e3 := congrFun h1 3
  simp [Fin.sum_univ_succ, aa, b1, b2, b3, b4, v4] at h0 e0 e1 e2 e3
  fin_cases i <;> simp <;> linarith

def Sa : Finset (E 4) := {aa, b1, b2, b3, b4}

theorem cfm {d k : ℕ} {B : Fin k → Finset (E d)} (h : ∀ i, (B i).Nonempty)
    (s : ∀ i j, i < j → Sp (B i) (B j)) :
    Function.Injective B ∧ Cf (univ.biUnion B) k (univ.image B) := by
  have s' : ∀ i j, i ≠ j → Sp (B i) (B j) := by
    intro i j n
    rcases lt_or_gt_of_ne n with g | g
    · exact s i j g
    · exact (s j i g).symm
  have ij : Function.Injective B := by
    intro i j e
    by_contra n
    exact sp_n (s' i j n) (h i) e
  refine ⟨ij, ?_, ?_, image_biUnion, ?_⟩
  · intro A a
    obtain ⟨i, _, rfl⟩ := mem_image.1 a
    exact h i
  · intro A a C c n
    obtain ⟨i, _, rfl⟩ := mem_image.1 a
    obtain ⟨j, _, rfl⟩ := mem_image.1 c
    exact (s' i j fun e => n (by rw [e])).dj
  · rw [card_image_of_injective _ ij, card_univ, Fintype.card_fin]

theorem rd2 {d : ℕ} {A B : Finset (E d)} (f : E d →ₗ[ℝ] ℝ) (a : ∀ x ∈ A, 0 < f x)
    (b : ∀ x ∈ B, f x < 0) : Rd 0 {A, B} := by
  intro X hX Y hY n
  simp only [mem_insert, mem_singleton] at hX hY
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  · exact absurd rfl n
  · exact ⟨f, fun x h => by simpa using a x h, fun x h => by simpa using b x h⟩
  · exact ⟨-f, fun x h => by simpa using b x h, fun x h => by simpa using a x h⟩
  · exact absurd rfl n

theorem cf2 {d : ℕ} {A B : Finset (E d)} (hA : A.Nonempty) (hB : B.Nonempty)
    (f : E d →ₗ[ℝ] ℝ) (a : ∀ x ∈ A, 0 < f x) (b : ∀ x ∈ B, f x < 0) :
    Cf (A ∪ B) 2 {A, B} := by
  have s : Sp A B := sp_i f ⟨f, 0, fun x => (sub_zero _).symm⟩ a b
  have n : A ≠ B := sp_n s hA
  refine ⟨?_, ?_, by simp, card_pair n⟩
  · intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact hA
    · exact hB
  · intro X hX Y hY m
    simp only [mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact absurd rfl m
    · exact s.dj
    · exact s.symm.dj
    · exact absurd rfl m

theorem gna : Gn Sa 0 := by
  intro x hx y hy n h
  obtain ⟨t, e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  rw [AffineMap.lineMap_apply_module] at e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have e3 := congrFun e 3
  simp only [Sa, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact n rfl
    | (simp [aa, b1, b2, b3, b4, v4] at e0 e1 e2 e3 <;> linarith)

theorem fs1 : (∀ x ∈ ({aa, b1} : Finset (E 4)), 0 < l4 2 (-1) (-1) (-1) x) ∧
    ∀ x ∈ ({b2, b3, b4} : Finset (E 4)), l4 2 (-1) (-1) (-1) x < 0 := by
  constructor
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp only [aa, b1, l4v] <;> norm_num
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [b2, b3, b4, l4v] <;> norm_num

theorem e3 : AffineIndependent ℝ ![aa, b1, b2, b3, b4] ∧ Gn Sa 0 ∧
    Cf Sa 2 {{aa, b1}, {b2, b3, b4}} ∧ Rd 0 {{aa, b1}, {b2, b3, b4}} ∧
    (∃ f : E 4 →ₗ[ℝ] ℝ, ∀ y ∈ Sa, y ≠ aa → f aa < f y) ∧
    ¬Rd 0 {{aa}, {b1, b2, b3, b4}} := by
  refine ⟨ai5, gna, ?_, rd2 _ fs1.1 fs1.2, ⟨l4 (-1) (-1) 0 0, ?_⟩, ?_⟩
  · have t := cf2 (insert_nonempty _ _) (insert_nonempty _ _) _ fs1.1 fs1.2
    have e : ({aa, b1} ∪ {b2, b3, b4} : Finset (E 4)) = Sa := by
      ext x
      simp only [Sa, mem_union, mem_insert, mem_singleton]
      tauto
    rwa [e] at t
  · intro y hy n
    simp only [Sa, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl n
    all_goals simp only [aa, b1, b2, b3, b4, l4v]; norm_num
  · intro h
    obtain ⟨f, f1, f2⟩ := h {aa} (by simp) {b1, b2, b3, b4} (by simp) (by
      intro e
      have m : b3 ∈ ({aa} : Finset (E 4)) := by
        rw [e]
        simp
      exact v4n (by norm_num) (mem_singleton.1 m))
    have a := f1 aa (by simp)
    have b := f2 b1 (by simp)
    have c := f2 b2 (by simp)
    have e : aa = b1 + b2 := by
      ext i
      fin_cases i <;> simp [aa, b1, b2, v4]
    rw [sub_zero] at a b c
    rw [e, map_add] at a
    linarith

end

end PG.Re
