import PartitionGraphs.Mb

namespace PG

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem r1 (a b c e : V) (A B C H s : ℝ) (h : s * s = 1) :
    (A - H) • a = (-(s * H)) • (s • (a + b + c + e)) + (H - B) • b + (C - H) • (-c) +
      (-1 : ℝ) • (-(A • a + B • b + C • c + H • e)) := by
  rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> module

theorem r2 (a b c e : V) (A B C H s : ℝ) (h : s * s = 1) :
    (B - C) • b = (-(s * C)) • (s • (a + b + c + e)) + (C - A) • a + (H - C) • (-e) +
      (A • a + B • b + C • c + H • e) := by
  rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> module

theorem r3 (a b c e : V) (A B C H s : ℝ) (h : s * s = 1) :
    (C - B) • c = (-(s * B)) • (s • (a + b + c + e)) + (A - B) • (-a) + (B - H) • e +
      (A • a + B • b + C • c + H • e) := by
  rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> module

theorem r4 (a b c e : V) (A B C H s : ℝ) (h : s * s = 1) :
    (H - A) • e = (-(s * A)) • (s • (a + b + c + e)) + (B - A) • (-b) + (A - C) • c +
      (-1 : ℝ) • (-(A • a + B • b + C • c + H • e)) := by
  rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> module

end A

theorem sg (u w g : Fin 4 → ℝ) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, u i = 0 ∨ w i = 0) (a : 0 < g 0) (b : 0 < g 1)
    (U : u 0 * g 0 + u 1 * g 1 + u 2 * g 2 + u 3 * g 3 < 0)
    (W : w 0 * g 0 + w 1 * g 1 + w 2 * g 2 + w 3 * g 3 < 0) : g 2 < 0 ∧ g 3 < 0 := by
  have p0 := mul_nonneg (hu 0) a.le
  have p1 := mul_nonneg (hu 1) b.le
  have q0 := mul_nonneg (hw 0) a.le
  have q1 := mul_nonneg (hw 1) b.le
  constructor
  · by_contra n
    have n' := not_lt.1 n
    have p := mul_nonneg (hu 2) n'
    have q := mul_nonneg (hw 2) n'
    rcases h 3 with r | r
    · rw [r, zero_mul] at U
      linarith
    · rw [r, zero_mul] at W
      linarith
  · by_contra n
    have n' := not_lt.1 n
    have p := mul_nonneg (hu 3) n'
    have q := mul_nonneg (hw 3) n'
    rcases h 2 with r | r
    · rw [r, zero_mul] at U
      linarith
    · rw [r, zero_mul] at W
      linarith

end PG
