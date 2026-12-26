import PartitionGraphs.Hermite
namespace PG.Arith
noncomputable section
open scoped Classical
open Finset
variable {A ι : Type} [CommRing A] [Algebra ℝ A]

theorem evBij : Function.Bijective (ev (A := A)) := by
  constructor
  · intro i j e
    apply Subtype.ext
    apply MaximalSpectrum.ext
    ext x
    have t (k : Pt A) : ev k x = 0 ↔ x ∈ k.val.asIdeal :=
      (ev_zero k x).trans Ideal.Quotient.eq_zero_iff_mem
    rw [← t i, ← t j, e]
  · intro f
    have s : Function.Surjective f := fun r => ⟨algebraMap ℝ A r, f.commutes r⟩
    let i : Pt A := ⟨⟨RingHom.ker f.toRingHom, RingHom.ker_isMaximal_of_surjective _ s⟩,
      ⟨Ideal.quotientKerAlgEquivOfSurjective s⟩⟩
    refine ⟨i, ?_⟩
    ext x
    have z : ev i (x - algebraMap ℝ A (f x)) = 0 := by
      apply (ev_zero _ _).mpr
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change f (x - algebraMap ℝ A (f x)) = 0
      rw [map_sub, f.commutes]
      exact sub_self _
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at z
    exact z

theorem sm (x y : ℝ) : sgn (x*y) = sgn x * sgn y := by
  rcases lt_trichotomy x 0 with a|a|a <;> rcases lt_trichotomy y 0 with b|b|b
    <;> simp [sgn, *, mul_pos_iff, mul_neg_iff]
  split_ifs <;> first | norm_num; done | linarith

theorem sp (s : Finset ι) (f : ι → ℝ) :
    sgn (∏ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [sgn]
  | @insert i s h ih => rw [prod_insert h, prod_insert h, sm, ih]

variable [Fintype ι]

def numerator (D : ι → A) (F H : A) : ℤ :=
  ∑ s ∈ (univ : Finset ι).powerset,
    (signature (hermite (F * ∏ i ∈ s, D i)) + signature (hermite (H * ∏ i ∈ s, D i)))

def good (D : ι → A) (H : A) (p : Pt A) :=
  0 < ev p H ∧ ∀ i, 0 < ev p (D i)

theorem mask (d : ι → ℝ) (a b : ℝ)
    (ha : sgn a = if b = 0 then 0 else 1) (hd : 0 < b → ∀ i, d i ≠ 0) :
    (sgn a + sgn b) * ∏ i, (1 + sgn (d i)) =
    if 0 < b ∧ ∀ i, 0 < d i then (2 : ℤ) ^ (Fintype.card ι + 1) else 0 := by
  classical
  rw [ha]
  rcases lt_trichotomy b 0 with h|rfl|h
  · simp [sgn, ne_of_lt h, h, not_lt_of_ge h.le]
  · simp [sgn]
  by_cases q : ∀ i, 0 < d i
  · simp [sgn, h, ne_of_gt h, q, pow_succ, mul_comm]
  · obtain ⟨i, hi⟩ := not_forall.mp q
    have n := lt_of_le_of_ne (not_lt.mp hi) (hd h i)
    have z : 1 + sgn (d i) = 0 := by simp [sgn, hi, n]
    rw [prod_eq_zero (mem_univ i) z, mul_zero]
    simp [q]

variable [FiniteDimensional ℝ A] [Fintype (Pt A)]

theorem count (D : ι → A) (F H : A)
    (ha : ∀ p, sgn (ev p F) = if ev p H = 0 then 0 else 1)
    (hd : ∀ p, 0 < ev p H → ∀ i, ev p (D i) ≠ 0) :
    numerator D F H = 2 ^ (Fintype.card ι + 1) * ((univ.filter (good D H)).card : ℤ) := by
  classical
  unfold numerator
  simp only [hermiteSignature, ← sum_add_distrib, map_mul, map_prod, sm, sp, ← add_mul]
  rw [sum_comm, ← sum_boole, Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← Finset.mul_sum, ← Finset.prod_one_add, mask _ _ _ (ha p) (hd p)]
  rw [mul_ite, mul_one, mul_zero]
  congr

theorem original (D : ι → A) (H : A)
    (hn : ∀ p, ev p H ≠ 0) (hd : ∀ p, 0 < ev p H → ∀ i, ev p (D i) ≠ 0) :
    numerator D 1 H = 2 ^ (Fintype.card ι + 1) * ((univ.filter (good D H)).card : ℤ) := by
  exact count D 1 H (fun p => by simp [sgn, hn p]) hd

theorem corrected (D : ι → A) (H : A) (hd : ∀ p, 0 < ev p H → ∀ i, ev p (D i) ≠ 0) :
    0 < numerator D (H^2) H ↔ ∃ p, good D H p := by
  classical
  rw [count D (H^2) H (fun p => by
    rw [map_pow]
    by_cases z : ev p H = 0
    · simp [z, sgn]
    · simp [sgn, z, sq_pos_of_ne_zero z]) hd]
  rw [mul_pos_iff_of_pos_left (by positivity), Int.natCast_pos, card_pos]
  simp [Finset.Nonempty]
end
end PG.Arith
