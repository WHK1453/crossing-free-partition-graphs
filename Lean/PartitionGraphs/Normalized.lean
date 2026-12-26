import PartitionGraphs.Weights
namespace PG.Lines
noncomputable section
set_option maxHeartbeats 2000000
def den (a b c d e : ℕ) := co a b c d e 0 + co a b c d e 1 + co a b c d e 2
def point (i j : ℕ) : ℝ := q i j
def solves (a b c d e : ℕ) (u : ℕ → ℝ) : Prop :=
  u 0 + u 1 + u 2 = 1 ∧ u 3 + u 4 = -1 ∧
  ∀ j < 3, u 0 * point a j + u 1 * point b j + u 2 * point c j +
    u 3 * point d j + u 4 * point e j = 0
def normRow (a b c d e i : ℕ) : ℝ := (co a b c d e i : ℝ) / (den a b c d e : ℝ)

theorem normalized (a b c d e : ℕ) (nz : den a b c d e ≠ 0) :
    solves a b c d e (normRow a b c d e) := by
  have h : (den a b c d e : ℝ) ≠ 0 := by exact_mod_cast nz
  refine ⟨?_,?_,fun j hj => ?_⟩
  · unfold normRow
    rw [← add_div,← add_div,← Int.cast_add,← Int.cast_add]
    exact div_self h
  · unfold normRow
    rw [← add_div,div_eq_iff h]
    simp only [den,co,dd]
    push_cast
    ring
  · unfold normRow point
    field_simp
    interval_cases j <;> simp only [co,dd] <;> push_cast <;> ring

theorem uniqueRow (a b c d e : ℕ) (nz : den a b c d e ≠ 0)
    (u v : ℕ → ℝ) (x : solves a b c d e u) (y : solves a b c d e v) :
    ∀ i < 5, u i = v i := by
  have h : (den a b c d e : ℝ) ≠ 0 := by exact_mod_cast nz
  simp only [den,co,dd] at h
  push_cast at h
  have eqn (j : ℕ) (hj : j < 3) :
      (u 0 - v 0) * ((q a j : ℝ) - q c j) + (u 1 - v 1) * ((q b j : ℝ) - q c j) +
      (u 3 - v 3) * ((q d j : ℝ) - q e j) = 0 := by
    have i := x.2.2 j hj
    have k := y.2.2 j hj
    unfold point at i k
    linear_combination i - k - (q c j : ℝ) * (x.1 - y.1) - (q e j : ℝ) * (x.2.1 - y.2.1)
  have r0 : u 0 = v 0 := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp ?_).resolve_left h
    linear_combination
      (((q b 1 : ℝ) - q c 1) * ((q d 2 : ℝ) - q e 2) - ((q b 2 : ℝ) - q c 2) * ((q d 1 : ℝ) - q e 1)) * (eqn 0 (by decide)) +
      (((q b 2 : ℝ) - q c 2) * ((q d 0 : ℝ) - q e 0) - ((q b 0 : ℝ) - q c 0) * ((q d 2 : ℝ) - q e 2)) * (eqn 1 (by decide)) +
      (((q b 0 : ℝ) - q c 0) * ((q d 1 : ℝ) - q e 1) - ((q b 1 : ℝ) - q c 1) * ((q d 0 : ℝ) - q e 0)) * (eqn 2 (by decide))
  have r1 : u 1 = v 1 := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp ?_).resolve_left h
    linear_combination
      (((q d 1 : ℝ) - q e 1) * ((q a 2 : ℝ) - q c 2) - ((q d 2 : ℝ) - q e 2) * ((q a 1 : ℝ) - q c 1)) * (eqn 0 (by decide)) +
      (((q d 2 : ℝ) - q e 2) * ((q a 0 : ℝ) - q c 0) - ((q d 0 : ℝ) - q e 0) * ((q a 2 : ℝ) - q c 2)) * (eqn 1 (by decide)) +
      (((q d 0 : ℝ) - q e 0) * ((q a 1 : ℝ) - q c 1) - ((q d 1 : ℝ) - q e 1) * ((q a 0 : ℝ) - q c 0)) * (eqn 2 (by decide))
  have r3 : u 3 = v 3 := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp ?_).resolve_left h
    linear_combination
      (((q a 1 : ℝ) - q c 1) * ((q b 2 : ℝ) - q c 2) - ((q a 2 : ℝ) - q c 2) * ((q b 1 : ℝ) - q c 1)) * (eqn 0 (by decide)) +
      (((q a 2 : ℝ) - q c 2) * ((q b 0 : ℝ) - q c 0) - ((q a 0 : ℝ) - q c 0) * ((q b 2 : ℝ) - q c 2)) * (eqn 1 (by decide)) +
      (((q a 0 : ℝ) - q c 0) * ((q b 1 : ℝ) - q c 1) - ((q a 1 : ℝ) - q c 1) * ((q b 0 : ℝ) - q c 0)) * (eqn 2 (by decide))

  intro i hi
  interval_cases i <;> linarith [x.1,y.1,x.2.1,y.2.1]

theorem transverse (m : ℕ × ℕ) (hm : m ∈ moves) (b : ℕ) (hb : b ∈ others m) :
    let a := m.1
    let j := 2*m.2
    let k := 2*b
    solves a j (j+1) k (k+1) (normRow a j (j+1) k (k+1)) ∧
    ∀ u, solves a j (j+1) k (k+1) u → ∀ i < 5, u i = normRow a j (j+1) k (k+1) i := by
  have t := List.all_eq_true.1 (List.all_eq_true.1 totals.2.2.1 m hm) b hb
  have n : den m.1 (2*m.2) (2*m.2+1) (2*b) (2*b+1) ≠ 0 := of_decide_eq_true t
  exact ⟨normalized _ _ _ _ _ n, fun u s => uniqueRow _ _ _ _ _ n u _ s (normalized _ _ _ _ _ n)⟩
end
end PG.Lines
