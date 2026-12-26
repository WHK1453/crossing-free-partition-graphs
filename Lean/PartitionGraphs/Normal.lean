import PartitionGraphs.ArithImports
import PartitionGraphs.Mb
namespace PG.Arith
noncomputable section
open MvPolynomial
variable {m N : ℕ} {K : Type} [CommRing K]
abbrev Exp (m : ℕ) := Fin m →₀ ℕ
abbrev Poly (m : ℕ) (K : Type) [CommSemiring K] := MvPolynomial (Fin m) K
def mon (d : Exp m) : Poly m K := monomial d 1
def unitExp (N : ℕ) (i : Fin m) : Exp m := Finsupp.single i N
def box (m N : ℕ) := {d : Exp m // ∀ i, d i < N}
def boxEquiv (m N : ℕ) : box m N ≃ (Fin m → Fin N) where
  toFun d i := ⟨d.val i,d.property i⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val), by simp⟩
  left_inv d := by apply Subtype.ext; ext i; simp
  right_inv f := by ext i; simp

abbrev boxEnum (m N : ℕ) := Fintype.ofEquiv _ (boxEquiv m N).symm
instance : Finite (box m N) := (boxEquiv m N).finite_iff.mpr inferInstance
instance : DecidableEq (box m N) := fun a b => decidable_of_iff (a.val = b.val) Subtype.val_inj

def first {d : Exp m} (h : ∃ i, N ≤ d i) : Fin m :=
  (Finset.univ.filter fun i => N ≤ d i).min' (by simpa [Finset.Nonempty] using h)
theorem first_ok {d : Exp m} (h : ∃ i, N ≤ d i) : N ≤ d (first h) :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun i => N ≤ d i) (by simpa [Finset.Nonempty] using h))).2

structure Rule (m N : ℕ) (K : Type) [CommRing K] where
  r : Fin m → Poly m K
  lt : ∀ i, (r i).totalDegree < N

theorem monMul (d e : Exp m) : mon (K := K) (d+e) = mon d * mon e := by
  simp [mon]

theorem monoExpand (p : Poly m K) :
    p = ∑ d ∈ p.support, p.coeff d • mon d := by
  conv => lhs; rw [p.as_sum]
  simp [mon, smul_monomial]

theorem degMono (d : Exp m) : (mon (K := K) d).totalDegree ≤ Finsupp.degree d :=
  totalDegree_monomial_le _ _

theorem degSupp {p : Poly m K} {d : Exp m} (h : d ∈ p.support) :
    Finsupp.degree d ≤ p.totalDegree := le_totalDegree h

namespace Rule
variable (R : Rule m N K)
def cut (d : Exp m) (i : Fin m) := mon (d - unitExp N i) * R.r i
theorem smaller (d : Exp m) (i : Fin m) (h : N ≤ d i) :
    (R.cut d i).totalDegree < Finsupp.degree d := by
  have a : d - unitExp N i + unitExp N i = d := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)
  have q := congrArg Finsupp.degree a
  rw [map_add, unitExp, Finsupp.degree_single] at q
  exact (totalDegree_mul _ _).trans_lt ((Nat.add_lt_add_of_le_of_lt (degMono _) (R.lt i)).trans_eq q)

def reduce (d : Exp m) : Poly m K :=
  if h : ∃ i, N ≤ d i then
    let p := R.cut d (first h)
    ∑ a ∈ p.support.attach, p.coeff a.val • reduce a.val
  else mon d
termination_by Finsupp.degree d
decreasing_by
  exact (degSupp a.property).trans_lt (R.smaller d _ (first_ok h))

def nf : Poly m K →ₗ[K] Poly m K :=
  (basisMonomials (Fin m) K).constr K R.reduce

theorem onMon (d : Exp m) : R.nf (mon d) = R.reduce d :=
  Module.Basis.constr_basis _ _ _ _

theorem done (d : Exp m) (h : ∀ i, d i < N) : R.nf (mon d) = mon d := by
  rw [onMon, reduce, dite_eq_right (by simpa using h : ¬ ∃ i, N ≤ d i)]

theorem step (d : Exp m) (h : ∃ i, N ≤ d i) :
    R.nf (mon d) = R.nf (R.cut d (first h)) := by
  rw [onMon, reduce, dite_eq_left h]
  let p := R.cut d (first h)
  change (∑ a ∈ p.support.attach, p.coeff a.val • R.reduce a.val) = R.nf p
  conv => rhs; rw [monoExpand p, map_sum]
  simp only [map_smul, onMon]
  exact Finset.sum_attach _ (fun d => p.coeff d • R.reduce d)

theorem confluence (d : Exp m) (i : Fin m) (h : N ≤ d i) :
    R.nf (mon d) = R.nf (R.cut d i) := by
  induction d using (measure (Finsupp.degree (σ := Fin m) (R := ℕ))).wf.induction generalizing i with
  | h d ih =>
    have a : ∃ j, N ≤ d j := ⟨i,h⟩
    rw [R.step d a]
    let j := (first a)
    have b : N ≤ d j := (first_ok a)
    by_cases e : j = i
    · rw [show (first a) = i from e]
    let u := d - (unitExp N i + unitExp N j)
    have de : u + (unitExp N i + unitExp N j) = d := by
      apply tsub_add_cancel_of_le
      intro k
      by_cases ki : k = i
      · subst k; simp [unitExp, Ne.symm e, h]
      by_cases kj : k = j
      · subst k; simp [unitExp, e, b]
      simp [unitExp, ki, kj]
    have f (v w : Fin m) (dv : u + (unitExp N v + unitExp N w) = d) :
        R.nf (R.cut d v) = R.nf (mon u * R.r v * R.r w) := by
      have dc : d - unitExp N v = u + unitExp N w := by
        rw [← dv, add_comm (unitExp N v), ← add_assoc, add_tsub_cancel_right]
      rw [cut, dc, monMul, mul_right_comm]
      have sm : (mon u * R.r v).totalDegree + N < Finsupp.degree d := by
        rw [← dv, map_add, map_add, unitExp, unitExp, Finsupp.degree_single, Finsupp.degree_single,
          ← add_assoc]
        exact Nat.add_lt_add_right ((totalDegree_mul _ _).trans_lt
          (Nat.add_lt_add_of_le_of_lt (degMono _) (R.lt v))) _
      rw [monoExpand (mon u * R.r v), Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, ← monMul]
      have lt : Finsupp.degree (l + unitExp N w) < Finsupp.degree d := by
        rw [map_add, unitExp, Finsupp.degree_single]
        exact (Nat.add_le_add_right (degSupp hl) _).trans_lt sm
      have hw : N ≤ (l + unitExp N w) w := by simp [unitExp]
      rw [ih _ lt w hw, cut, add_tsub_cancel_right]
    rw [f i j de, f j i (by rw [add_comm (unitExp N j), de]), mul_right_comm]
end Rule
end
end PG.Arith
