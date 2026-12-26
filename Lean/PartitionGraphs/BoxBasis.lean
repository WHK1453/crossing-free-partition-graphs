import PartitionGraphs.Normal
namespace PG.Arith.Rule
noncomputable section
open MvPolynomial
variable {m N : ℕ} {K : Type} [CommRing K] (R : Rule m N K)
def rel (i : Fin m) : Poly m K := mon (unitExp N i) - R.r i
def relations := Ideal.span (Set.range R.rel)
abbrev Alg := Poly m K ⧸ R.relations
def proj := Ideal.Quotient.mkₐ K R.relations
def vec (i : box m N) : R.Alg := R.proj (mon i.val)

theorem van (p : Poly m K) (hp : p ∈ R.relations) : ∀ q, R.nf (q*p) = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro q
    rw [monoExpand q, Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro d _
    have h : N ≤ (d + unitExp N i) i := by simp [unitExp]
    rw [smul_mul_assoc, map_smul, rel, mul_sub, map_sub, ← monMul,
      R.confluence _ i h, cut, add_tsub_cancel_right, sub_self, smul_zero]
  | zero => simp
  | add x y hx hy a b => intro q; rw [mul_add, map_add, a, b, add_zero]
  | smul s x hx a => intro q; rw [smul_eq_mul, ← mul_assoc, a]

theorem same (p q : Poly m K) (h : R.proj p = R.proj q) : R.nf p = R.nf q := by
  have e : p - q ∈ R.relations := Ideal.Quotient.eq_zero_iff_mem.mp
    (show R.proj (p-q) = 0 by rw [map_sub, h, sub_self])
  simpa [sub_eq_zero] using R.van _ e 1

theorem li : LinearIndependent K R.vec := by
  rw [linearIndependent_iff']
  intro s f h
  have e := R.same (∑ i ∈ s, f i • mon i.val) 0 (by
    rw [map_sum, map_zero]
    simp only [map_smul]
    exact h)
  rw [map_sum, map_zero] at e
  have g (i : box m N) : R.nf (f i • mon i.val) = f i • mon i.val := by
    rw [map_smul, R.done _ i.property]
  simp only [g] at e
  exact linearIndependent_iff'.mp ((basisMonomials (Fin m) K).linearIndependent.comp
    (fun i : box m N => i.val) (fun _ _ h => Subtype.ext h)) s f e

theorem eqCut (d : Exp m) (i : Fin m) (h : N ≤ d i) :
    R.proj (mon d) = R.proj (R.cut d i) := by
  have t : R.proj (R.rel i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
  rw [rel, map_sub, sub_eq_zero] at t
  rw [cut, map_mul, ← t, ← map_mul, ← monMul, unitExp, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)]

theorem spanMon (d : Exp m) : R.proj (mon d) ∈ Submodule.span K (Set.range R.vec) := by
  induction d using (measure (Finsupp.degree (σ := Fin m) (R := ℕ))).wf.induction with
  | h d ih =>
    by_cases h : ∃ i, N ≤ d i
    · obtain ⟨i,u⟩ := h
      rw [R.eqCut d i u, monoExpand (R.cut d i), map_sum]
      apply Submodule.sum_mem
      intro a b
      rw [map_smul]
      exact Submodule.smul_mem _ _ (ih a ((degSupp b).trans_lt (R.smaller d i u)))
    · exact Submodule.subset_span ⟨⟨d, by simpa using h⟩, rfl⟩

theorem spn : ⊤ ≤ Submodule.span K (Set.range R.vec) := by
  intro x _
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K R.relations x
  change R.proj p ∈ _
  rw [monoExpand p, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (R.spanMon i)

def basis : Module.Basis (box m N) K R.Alg := Module.Basis.mk R.li R.spn
instance fin : Module.Finite K R.Alg := Module.Finite.of_basis R.basis

theorem coords (p : Poly m K) (i : box m N) :
    R.basis.repr (R.proj p) i = (R.nf p).coeff i.val := by
  classical
  let _ := Fintype.ofFinite (box m N)
  let f := R.basis.repr (R.proj p)
  have h : R.proj (∑ j, f j • mon j.val) = R.proj p := by
    rw [map_sum]
    simp only [map_smul]
    simpa [basis, vec, f] using R.basis.sum_repr (R.proj p)
  rw [← R.same _ _ h, map_sum, coeff_sum, Finset.sum_eq_single i]
  · rw [map_smul, R.done _ i.property, mon, smul_monomial, coeff_monomial]
    simp [f]
  · intro j _ n
    rw [map_smul, R.done _ j.property, mon, smul_monomial, coeff_monomial]
    simp [show i.val ≠ j.val from fun e => n (Subtype.ext e.symm)]
  · simp
end
end PG.Arith.Rule
