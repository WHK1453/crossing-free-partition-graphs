import PartitionGraphs.Ga1

namespace PG.Ga

open scoped Topology Matrix

noncomputable section

def mc (d N : ℕ) (s : Fin N) : E d := fun i => ((s : ℕ) : ℝ) ^ ((i : ℕ) + 1)

def hv {d m : ℕ} (p : E d) (i : Fin m) : ℝ :=
  if h : 0 < (i : ℕ) ∧ (i : ℕ) - 1 < d then p ⟨(i : ℕ) - 1, h.2⟩ else 1

theorem hv_a {d m : ℕ} (_ : m ≤ d + 1) (i : Fin m) (a b : ℝ) (h : a + b = 1) (p q : E d) :
    hv (a • p + b • q) i = a * hv p i + b * hv q i := by
  have hi := i.2
  by_cases h0 : 0 < (i : ℕ) ∧ (i : ℕ) - 1 < d
  · simp [hv, h0]
  · simp only [hv, dite_eq_right h0]
    linarith

def dm {d N m : ℕ} (y : Fin N → E d) (I : Fin m → Fin N) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a i => hv (y (I a)) i

theorem dm_v {d N m : ℕ} (l : m ≤ d + 1) (I : Fin m → Fin N) (h : Function.Injective I) :
    (dm (mc d N) I).det ≠ 0 := by
  have e : dm (mc d N) I = Matrix.vandermonde fun a => ((I a : ℕ) : ℝ) := by
    ext a i
    have hi := i.2
    show hv (mc d N (I a)) i = ((I a : ℕ) : ℝ) ^ (i : ℕ)
    by_cases h0 : (i : ℕ) = 0
    · simp [hv, h0]
    · have h1 : 0 < (i : ℕ) ∧ (i : ℕ) - 1 < d := ⟨by omega, by omega⟩
      simp only [hv, dite_eq_left h1, mc]
      congr 1
      omega
  rw [e, Matrix.det_vandermonde_ne_zero_iff]
  intro a b q
  exact h (Fin.ext (Nat.cast_injective q))

theorem dm_a {d N m : ℕ} (_ : m ≤ d + 1) (I : Fin m → Fin N) (y : Fin N → E d)
    (h : (dm y I).det ≠ 0) : AffineIndependent ℝ (y ∘ I) := by
  rw [affineIndependent_iff_of_fintype]
  intro w w0 w1
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w (y ∘ I) w0 0,
    Finset.weightedVSubOfPoint_apply] at w1
  have z : w ᵥ* dm y I = 0 := by
    funext i
    show ∑ a, w a * hv (y (I a)) i = 0
    by_cases h0 : 0 < (i : ℕ) ∧ (i : ℕ) - 1 < d
    · simp only [hv, dite_eq_left h0]
      have r := congrFun w1 ⟨(i : ℕ) - 1, h0.2⟩
      simpa using r
    · simp only [hv, dite_eq_right h0, mul_one]
      exact w0
  have t := Matrix.eq_zero_of_vecMul_eq_zero h z
  exact fun i => congrFun t i

def ps {d N : ℕ} (y : Fin N → E d) (e : ℝ) : Fin N → E d := (1 - e) • y + e • mc d N

theorem fin_z {d N m : ℕ} (l : m ≤ d + 1) (I : Fin m → Fin N) (h : Function.Injective I)
    (y : Fin N → E d) : {e : ℝ | (dm (ps y e) I).det = 0}.Finite := by
  let M : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
    Matrix.of fun a i => (1 - Polynomial.X) * Polynomial.C (dm y I a i) +
      Polynomial.X * Polynomial.C (dm (mc d N) I a i)
  have ev : ∀ e : ℝ, M.det.eval e = (dm (ps y e) I).det := by
    intro e
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    exact (hv_a l i (1 - e) e (by ring) (y (I a)) (mc d N (I a))).symm
  have n0 : M.det ≠ 0 := by
    intro q
    have r := ev 1
    rw [q, Polynomial.eval_zero] at r
    have s : ps y 1 = mc d N := by simp [ps]
    rw [s] at r
    exact dm_v l I h r.symm
  refine (Polynomial.finite_setOfPred_isRoot n0).subset fun e he => ?_
  show M.det.eval e = 0
  rw [ev]
  exact he

theorem dn (d N : ℕ) (x : Fin N → E d) (O : (Fin N → E d) → Prop) (hO : ∀ᶠ y in 𝓝 x, O y) :
    ∃ (l : ℝ) (q : Fin N → E d), 0 < l ∧ (∀ s i, ∃ z : ℤ, q s i = (z : ℝ)) ∧ O (l • q) ∧
      ∀ m ≤ d + 1, ∀ I : Fin m → Fin N, Function.Injective I → AffineIndependent ℝ (q ∘ I) := by
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 hO
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / r)
  have K0 : (0 : ℝ) < K := (one_div_pos.2 r0).trans hK
  let z : Fin N → Fin d → ℤ := fun s i => ⌊(K : ℝ) * x s i⌋
  let y : Fin N → E d := fun s i => (z s i : ℝ) / K
  have yr : dist y x < r := by
    rw [dist_pi_lt_iff r0]
    intro s
    rw [dist_pi_lt_iff r0]
    intro i
    have a := Int.floor_le ((K : ℝ) * x s i)
    have b := Int.lt_floor_add_one ((K : ℝ) * x s i)
    rw [Real.dist_eq]
    show |(z s i : ℝ) / K - x s i| < r
    have e : (z s i : ℝ) / K - x s i = ((z s i : ℝ) - K * x s i) / K := by
      field_simp
    rw [e, abs_div, abs_of_pos K0, div_lt_iff₀ K0]
    have g : 1 < r * K := by
      rw [div_lt_iff₀ r0] at hK
      linarith
    refine lt_of_le_of_lt ?_ g
    rw [abs_le]
    constructor <;> simp only [z] <;> linarith
  have y1 : ∀ᶠ w in 𝓝 y, O w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show y ∈ Metric.ball x r from yr)] with w hw
    exact hr hw
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have e1 : Filter.Tendsto (fun n => ps y (e n)) Filter.atTop (𝓝 y) := by
    have t : Continuous fun a : ℝ => ps y a := by
      unfold ps
      fun_prop
    have t' := (t.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have t2 : ps y 0 = y := by simp [ps]
    rw [t2] at t'
    exact t'
  have e2 : ∀ᶠ n in Filter.atTop, ∀ (m : Fin (d + 2)) (I : Fin m → Fin N),
      Function.Injective I → (dm (ps y (e n)) I).det ≠ 0 := by
    rw [Filter.eventually_all]
    intro m
    rw [Filter.eventually_all]
    intro I
    by_cases h : Function.Injective I
    · have f := fin_z (by have := m.2; omega) I h y
      have ei : Function.Injective e := by
        intro a b q
        have q' : (a : ℝ) + 1 = (b : ℝ) + 1 := by simpa [e] using q
        exact_mod_cast add_right_cancel q'
      have g := (f.preimage ei.injOn).eventually_cofinite_notMem
      rw [Nat.cofinite_eq_atTop] at g
      exact g.mono fun n p _ => p
    · exact Filter.Eventually.of_forall fun n q => absurd q h
  obtain ⟨n, a1, a2⟩ := ((e1.eventually y1).and e2).exists
  have L0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let q : Fin N → E d := fun s i => (n : ℝ) * z s i + K * mc d N s i
  have eq : (1 / (((n : ℝ) + 1) * K)) • q = ps y (e n) := by
    funext s i
    simp only [ps, Pi.smul_apply, Pi.add_apply, smul_eq_mul, q, y, e]
    field_simp
    ring
  refine ⟨1 / (((n : ℝ) + 1) * K), q, by positivity, ?_, by rw [eq]; exact a1, ?_⟩
  · intro s i
    refine ⟨n * z s i + K * (s : ℕ) ^ ((i : ℕ) + 1), ?_⟩
    simp [q, mc]
  · intro m l I h
    have t := dm_a l I _ (a2 ⟨m, by omega⟩ I h)
    rw [← eq] at t
    have t' : AffineIndependent ℝ
        ((LinearMap.lsmul ℝ (E d) (1 / (((n : ℝ) + 1) * K))).toAffineMap ∘ (q ∘ I)) := t
    exact t'.of_comp _

end

end PG.Ga
