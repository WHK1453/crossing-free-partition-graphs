import PartitionGraphs.Re2

namespace PG.Re

noncomputable section

open Finset

def a8 : Fin 4 → E 3 := ![![0, 0, 0], ![0, 0, 1], ![1, 1, 0], ![2, 3, 5]]

def u8 : Fin 4 → E 3 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]

def B8 (i : Fin 4) : Finset (E 3) := {a8 i + (20 : ℝ) • u8 i, a8 i - (20 : ℝ) • u8 i}

def l3 (a b c : ℝ) : E 3 →ₗ[ℝ] ℝ :=
  a • LinearMap.proj 0 + b • LinearMap.proj 1 + c • LinearMap.proj 2

theorem l3v (a b c : ℝ) (x : E 3) : l3 a b c x = a * x 0 + b * x 1 + c * x 2 := by
  simp [l3]

theorem s8 : ∀ i j, i < j → Sp (B8 i) (B8 j) := by
  have k : ∀ (i j : Fin 4) (a b c r : ℝ), l3 a b c (u8 i) = 0 → l3 a b c (u8 j) = 0 →
      l3 a b c (a8 i) < r → r < l3 a b c (a8 j) → Sp (B8 i) (B8 j) := by
    intro i j a b c r h1 h2 h3 h4
    refine ⟨l3 a b c, r, ?_, ?_⟩ <;> intro x hx <;>
      simp only [B8, mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
    · rw [map_add, map_smul, h1, smul_zero, add_zero]
      exact h3
    · rw [map_sub, map_smul, h1, smul_zero, sub_zero]
      exact h3
    · rw [map_add, map_smul, h2, smul_zero, add_zero]
      exact h4
    · rw [map_sub, map_smul, h2, smul_zero, sub_zero]
      exact h4
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | skip
  · exact k _ _ 0 0 1 (1 / 2) (by simp [l3v, u8]) (by simp [l3v, u8]) (by simp [l3v, a8])
      (by simp [l3v, a8]; norm_num)
  · exact k _ _ 0 1 0 (1 / 2) (by simp [l3v, u8]) (by simp [l3v, u8]) (by simp [l3v, a8])
      (by simp [l3v, a8]; norm_num)
  · exact k _ _ 0 (-1) 1 1 (by simp [l3v, u8]) (by simp [l3v, u8]) (by simp [l3v, a8])
      (by simp [l3v, a8]; norm_num)
  · exact k _ _ 1 0 0 (1 / 2) (by simp [l3v, u8]) (by simp [l3v, u8]) (by simp [l3v, a8])
      (by simp [l3v, a8]; norm_num)
  · exact k _ _ (-1) 0 1 2 (by simp [l3v, u8]) (by simp [l3v, u8]) (by simp [l3v, a8])
      (by simp [l3v, a8]; norm_num)
  · exact k _ _ (-1) 1 0 (1 / 2) (by simp [l3v, u8]) (by simp [l3v, u8]) (by simp [l3v, a8])
      (by simp [l3v, a8]; norm_num)

theorem m8 (i : Fin 4) (s : ℝ) (h : |s| ≤ 6) : a8 i + s • u8 i ∈ hu (B8 i) := by
  have g := abs_le.1 h
  have t := hu_cv (B8 i) (hu_sub (mem_insert_self _ _))
    (hu_sub (mem_insert_of_mem (mem_singleton_self _)))
    (show 0 ≤ (20 + s) / 40 by linarith) (show 0 ≤ (20 - s) / 40 by linarith) (by ring)
  convert t using 1
  module

theorem c8 (i j k : Fin 4) (s t w : ℝ) (h1 : |s| ≤ 6) (h2 : |t| ≤ 6) (h3 : |w| ≤ 6)
    (e0 : 2 * (a8 i 0 + s * u8 i 0) = a8 j 0 + t * u8 j 0 + (a8 k 0 + w * u8 k 0))
    (e1 : 2 * (a8 i 1 + s * u8 i 1) = a8 j 1 + t * u8 j 1 + (a8 k 1 + w * u8 k 1))
    (e2 : 2 * (a8 i 2 + s * u8 i 2) = a8 j 2 + t * u8 j 2 + (a8 k 2 + w * u8 k 2)) :
    ∃ s t w : ℝ, |s| ≤ 6 ∧ |t| ≤ 6 ∧ |w| ≤ 6 ∧
      (2 : ℝ) • (a8 i + s • u8 i) = (a8 j + t • u8 j) + (a8 k + w • u8 k) := by
  refine ⟨s, t, w, h1, h2, h3, ?_⟩
  ext x
  fin_cases x
  · exact e0
  · exact e1
  · exact e2

theorem w8 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j < k → ∃ s t w : ℝ, |s| ≤ 6 ∧ |t| ≤ 6 ∧ |w| ≤ 6 ∧
    (2 : ℝ) • (a8 i + s • u8 i) = (a8 j + t • u8 j) + (a8 k + w • u8 k) := by
  intro i j k h1 h2 h3
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd h3 (by decide)
    | exact absurd rfl h1
    | exact absurd rfl h2
    | skip
  · exact c8 _ _ _ (1/2) (-1) (-1) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (-2) (3) (-6) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (-(1/2)) (-1) (-4) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (1/2) (-1) (2) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (0) (1) (-3) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (1/2) (0) (-3) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (1/2) (2) (2) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (2) (1) (-1) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (3) (-1) (0) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (-(9/2)) (-5) (-3) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (-(5/2)) (-2) (5) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])
  · exact c8 _ _ _ (-(3/2)) (2) (6) (by norm_num [abs_le]) (by norm_num [abs_le])
      (by norm_num [abs_le]) (by norm_num [a8, u8]) (by norm_num [a8, u8])
      (by norm_num [a8, u8])

theorem f8 (i j k : Fin 4) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    ¬Disjoint (hu (B8 i)) (hu (B8 j ∪ B8 k)) := by
  have m : ∀ j k : Fin 4, i ≠ j → i ≠ k → j < k →
      ¬Disjoint (hu (B8 i)) (hu (B8 j ∪ B8 k)) := by
    intro j k h1 h2 h3 D
    obtain ⟨s, t, w, a, b, c, e⟩ := w8 i j k h1 h2 h3
    have x1 := hu_mono (subset_union_left (s₁ := B8 j) (s₂ := B8 k)) (m8 j t b)
    have x2 := hu_mono (subset_union_right (s₁ := B8 j) (s₂ := B8 k)) (m8 k w c)
    have x := hu_cv _ x1 x2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rw [← smul_add, ← e, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at x
    exact Set.disjoint_left.1 D (m8 i s a) x
  rcases lt_or_gt_of_ne h3 with g | g
  · exact m j k h1 h2 g
  · rw [union_comm]
    exact m k j h2 h1 g

theorem e8 : Cf (univ.biUnion B8) 4 (univ.image B8) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬Disjoint (hu (B8 i)) (hu (B8 j ∪ B8 k))) ∧
    ¬Ed (univ.image B8) := by
  refine ⟨(cfm (fun i => insert_nonempty _ _) s8).2, f8, ?_⟩
  rintro ⟨A, a, B, b, C, c, n1, n2, n3, s⟩
  obtain ⟨i, _, rfl⟩ := mem_image.1 a
  obtain ⟨j, _, rfl⟩ := mem_image.1 b
  obtain ⟨k, _, rfl⟩ := mem_image.1 c
  exact f8 i j k (fun e => n1 (by rw [e])) (fun e => n2 (by rw [e])) (fun e => n3 (by rw [e]))
    s.dj

end

end PG.Re
