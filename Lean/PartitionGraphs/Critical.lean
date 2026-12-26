import PartitionGraphs.ArithImports
import PartitionGraphs.Mb

namespace PG.Arith
open Filter Topology
noncomputable section
variable {m : ℕ} {ι : Type} [Fintype ι]
abbrev Space (m : ℕ) := Fin m → ℝ

def energy (L : ℕ) (x : Space m) : ℝ := ∑ i, x i ^ L
def deform (P : Space m → ℝ) (L : ℕ) (t : ℝ) (x : Space m) := P x / t + energy L x
def chamber (D : ι → Space m → ℝ) := {x | ∀ i, 0 ≤ D i x}
def strict (D : ι → Space m → ℝ) (x : Space m) := ∀ i, 0 < D i x

structure Setup (P : Space m → ℝ) (D : ι → Space m → ℝ) (L : ℕ) : Prop where
  cp : Continuous P
  cd : ∀ i, Continuous (D i)
  nn : ∀ x, 0 ≤ P x
  wall : ∀ x i, D i x = 0 → 1 ≤ P x
  ev : Even L
  pos : L ≠ 0

variable {P : Space m → ℝ} {D : ι → Space m → ℝ} {L : ℕ}

theorem small (C : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ C * t < b := by
  have h : Continuous (fun t : ℝ => C * t) := continuous_const.mul continuous_id
  exact (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    ((h.continuousAt.eventually (eventually_lt_nhds (show C * 0 < b by simpa))).filter_mono
      nhdsWithin_le_nhds)

namespace Setup
variable (a : Setup P D L)
include a

omit [Fintype ι] in
theorem coeBound (x : Space m) {C : ℝ} (h : energy L x ≤ C) :
    x ∈ Metric.closedBall (0 : Space m) (max 1 C) := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  rcases le_total |x i| 1 with u | u
  · exact le_max_of_le_left u
  apply le_max_of_le_right
  have q := le_self_pow₀ u a.pos
  rw [a.ev.pow_abs] at q
  exact q.trans ((Finset.single_le_sum (f := fun j => x j ^ L)
    (fun j _ => a.ev.pow_nonneg (x j)) (Finset.mem_univ i)).trans h)

omit [Fintype ι] in
theorem compact (C : ℝ) : IsCompact (chamber D ∩ {x | energy L x ≤ C}) := by
  have c : IsClosed (chamber D) := by
    unfold chamber
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (a.cd i)
  have h : Continuous (energy (m := m) L) := by unfold energy; fun_prop
  exact (isCompact_closedBall (0 : Space m) (max 1 C)).of_isClosed_subset
    (c.inter (isClosed_le h continuous_const)) fun x hx => a.coeBound x hx.2

omit [Fintype ι] in
theorem lower {t : ℝ} (ht : 0 < t) (x : Space m) :
    energy L x ≤ deform P L t x ∧ P x ≤ deform P L t x * t := by
  have e : 0 ≤ energy L x := Finset.sum_nonneg fun i _ => a.ev.pow_nonneg (x i)
  exact ⟨le_add_of_nonneg_left (div_nonneg (a.nn x) ht.le),
    (div_le_iff₀ ht).mp (le_add_of_nonneg_right e)⟩

omit [Fintype ι] in
theorem inside {x : Space m} (hx : x ∈ chamber D) (p : P x < 1) : strict D x :=
  fun i => (hx i).lt_of_ne (fun h => p.not_ge (a.wall x i h.symm))

def Hit (P : Space m → ℝ) (D : ι → Space m → ℝ) (L : ℕ) (C t : ℝ) : Prop :=
  ∃ x, strict D x ∧ deform P L t x < C ∧ fderiv ℝ (deform P L t) x = 0

theorem forward {w : Space m} (hw : strict D w) (pw : P w = 0)
    {C : ℝ} (hc : energy L w < C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Hit P D L C t := by
  filter_upwards [small C zero_lt_one] with t ht
  have h : Continuous (deform P L t) := by
    unfold deform energy
    exact (a.cp.div_const t).add (by fun_prop)
  have ww : w ∈ chamber D ∩ {x | energy L x ≤ C} := ⟨fun i => (hw i).le, hc.le⟩
  obtain ⟨x, hx, u⟩ := (a.compact C).exists_isMinOn ⟨w, ww⟩ h.continuousOn
  have b : deform P L t x < C := (u ww).trans_lt (by simpa [deform, pw])
  obtain ⟨q, r⟩ := a.lower ht.1 x
  have s := a.inside hx.1 (r.trans_lt ((mul_lt_mul_of_pos_right b ht.1).trans ht.2))
  refine ⟨x, s, b, (u.isLocalMin ?_).fderiv_eq_zero⟩
  have j : ∀ᶠ y in 𝓝 x, ∀ i, 0 < D i y :=
    eventually_all.mpr fun i => (a.cd i).continuousAt.eventually (lt_mem_nhds (s i))
  have e : Continuous (energy (m := m) L) := by unfold energy; fun_prop
  filter_upwards [j, e.continuousAt.eventually (eventually_lt_nhds (q.trans_lt b))] with y y1 y2
  exact ⟨fun i => (y1 i).le, y2.le⟩

omit [Fintype ι] in
theorem backward {C : ℝ} (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), Hit P D L C t) :
    ∃ x, strict D x ∧ P x = 0 := by
  obtain ⟨t, ⟨x, hx, bx, _⟩, ht⟩ := (h.and_eventually (small C zero_lt_one)).exists
  have xx : x ∈ chamber D ∩ {z | energy L z ≤ C} :=
    ⟨fun i => (hx i).le, (a.lower ht.1 x).1.trans bx.le⟩
  obtain ⟨w, hw, u⟩ := (a.compact C).exists_isMinOn ⟨x, xx⟩ a.cp.continuousOn
  have p : P w = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) (a.nn w)
    obtain ⟨v, ⟨y, hy, by', _⟩, hv⟩ := (h.and_eventually (small C hp)).exists
    obtain ⟨l, r⟩ := a.lower hv.1 y
    exact (u (show y ∈ chamber D ∩ {z | energy L z ≤ C} from
      ⟨fun i => (hy i).le, l.trans by'.le⟩)).not_gt
      (r.trans_lt ((mul_lt_mul_of_pos_right by' hv.1).trans hv.2))
  exact ⟨w, a.inside hw.1 (p.trans_lt zero_lt_one), p⟩

theorem critical :
    (∃ x, strict D x ∧ P x = 0) ↔
      ∀ᶠ C in atTop, ∀ᶠ t in 𝓝[>] (0 : ℝ), Hit P D L C t := by
  constructor
  · rintro ⟨w, hw, pw⟩
    exact (eventually_gt_atTop (energy L w)).mono fun _ h => a.forward hw pw h
  · intro h
    obtain ⟨C, c⟩ := h.exists
    exact a.backward c.frequently
end Setup
end
end PG.Arith
