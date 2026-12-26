import PartitionGraphs.Pl2

namespace PG.Pl

noncomputable section

variable {n : ℤ} {u : ℤ → E 2}

theorem Go.q (h : Go n u) (j q : ℤ) : u (j + q * (2 * n)) = u j := by
  have e : ∀ s, u (s + 2 * n) = u s := by
    intro s
    rw [show s + 2 * n = s + n + n by ring, h.o, h.o, neg_neg]
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [show j + ((q : ℤ) + 1) * (2 * n) = j + q * (2 * n) + 2 * n by ring, e, ih]
  | pred q ih =>
    rw [← ih, show j + -(q : ℤ) * (2 * n) = j + (-(q : ℤ) - 1) * (2 * n) + 2 * n by ring, e]

theorem sh (n1 : 1 ≤ n) (t m : ℤ) : ∃ q : ℤ, m < t + q * (2 * n) ∧ t + q * (2 * n) ≤ m + 2 * n := by
  have r0 := Int.emod_nonneg (t - m - 1) (show 2 * n ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos (t - m - 1) (show 0 < 2 * n by omega)
  have r2 := Int.emod_add_mul_ediv (t - m - 1) (2 * n)
  exact ⟨-((t - m - 1) / (2 * n)), by linarith, by linarith⟩

def fo (u : ℤ → E 2) (m : ℤ) : E 2 →ₗ[ℝ] ℝ := dt (u m + u (m + 1))

theorem dt_a (v w x : E 2) : dt (v + w) x = dt v x + dt w x := by
  simp only [dt_e, Pi.add_apply]
  ring

theorem dt_n (v w : E 2) : dt v (-w) = -dt v w := map_neg _ _

theorem dt_z (v : E 2) : dt v v = 0 := by
  rw [dt_e]
  ring

theorem dt_s (v w : E 2) : dt v w = -dt w v := by
  rw [dt_e, dt_e]
  ring

theorem Go.f (h : Go n u) (n2 : 2 ≤ n) {m j : ℤ} (a : m < j) (b : j ≤ m + n) :
    0 < fo u m (u j) := by
  rw [fo, dt_a]
  have k := h.d m (m + 1) (by omega) (by omega)
  rcases eq_or_lt_of_le b with e | e
  · rw [e, h.o, dt_n, dt_n, dt_z, dt_s (u (m + 1))]
    linarith
  · have k1 := h.d m j a e
    rcases eq_or_lt_of_le (show m + 1 ≤ j by omega) with e | e
    · rw [← e, dt_z]
      linarith
    · have k2 := h.d (m + 1) j e (by omega)
      linarith

theorem Go.g (h : Go n u) (n2 : 2 ≤ n) {m j : ℤ} (a : m - n < j) (b : j ≤ m) :
    fo u m (u j) < 0 := by
  have := h.f n2 (show m < j + n by omega) (by omega)
  rw [h.o, map_neg] at this
  linarith

theorem Go.c (h : Go n u) {i j l : ℤ} (a : i < j) (b : j < l) (c : l < i + n) (f : E 2 →ₗ[ℝ] ℝ)
    (x : 0 < f (u i)) (y : 0 < f (u l)) : 0 < f (u j) := by
  have d1 := h.d i j a (by omega)
  have d2 := h.d j l b (by omega)
  have d3 := h.d i l (by omega) c
  have e : dt (u i) (u l) • u j = dt (u j) (u l) • u i + dt (u i) (u j) • u l := by
    funext t
    simp only [dt_e, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    fin_cases t
    · simp only [Fin.zero_eta]
      ring
    · simp only [Fin.mk_one]
      ring
  have e' := congrArg f e
  rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e'
  refine pos_of_mul_pos_right (a := dt (u i) (u l)) ?_ d3.le
  rw [e']
  positivity

def sg (q : ℤ) : ℝ := if Even q then 1 else -1

theorem sg_a (q : ℤ) : sg (q + 1) = -sg q := by
  unfold sg
  by_cases h : Even q
  · have : ¬Even (q + 1) := by
      rw [Int.even_add_one]
      exact not_not.2 h
    simp [h, this]
  · have : Even (q + 1) := Int.even_add_one.2 h
    simp [h, this]

theorem sg_m (q : ℤ) : sg q * sg q = 1 := by
  unfold sg
  split_ifs <;> norm_num

theorem ed (n1 : 1 ≤ n) (j : ℤ) : (j + n) / n = j / n + 1 := by
  rw [Int.add_ediv_of_dvd_right (dvd_refl n), Int.ediv_self (by omega)]

theorem gb (n1 : 1 ≤ n) (w : ℤ → E 2)
    (d : ∀ r s, 0 ≤ r → r < s → s < n → 0 < dt (w r) (w s)) :
    Go n fun j => sg (j / n) • w (j % n) := by
  have dd : ∀ (a b : ℝ) (v w : E 2), dt (a • v) (b • w) = a * b * dt v w := by
    intro a b v w
    simp only [dt_e, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro j
    show sg ((j + n) / n) • w ((j + n) % n) = -(sg (j / n) • w (j % n))
    rw [ed n1, sg_a, Int.add_emod_right, neg_smul]
  · intro i j a b
    show 0 < dt (sg (i / n) • w (i % n)) (sg (j / n) • w (j % n))
    have i0 := Int.emod_nonneg i (show n ≠ 0 by omega)
    have i1 := Int.emod_lt_of_pos i (show 0 < n by omega)
    have i2 := Int.emod_add_mul_ediv i n
    have j0 := Int.emod_nonneg j (show n ≠ 0 by omega)
    have j1 := Int.emod_lt_of_pos j (show 0 < n by omega)
    have j2 := Int.emod_add_mul_ediv j n
    have c : j / n = i / n ∨ j / n = i / n + 1 := by
      have a1 : i / n ≤ j / n := Int.ediv_le_ediv (by omega) a.le
      have a2 : j / n ≤ (i + n) / n := Int.ediv_le_ediv (by omega) b.le
      rw [ed n1] at a2
      omega
    rw [dd]
    rcases c with c | c
    · rw [c] at j2 ⊢
      rw [sg_m, one_mul]
      exact d _ _ i0 (by omega) j1
    · rw [c] at j2 ⊢
      rw [sg_a, dt_s, mul_neg, mul_neg, neg_mul, neg_neg, sg_m]
      have : 0 < dt (w (j % n)) (w (i % n)) := by
        refine d _ _ j0 ?_ i1
        have : n * (i / n + 1) = n * (i / n) + n := by ring
        omega
      linarith

end

end PG.Pl
