import PartitionGraphs.Tables
namespace PG.Arith
noncomputable section
open MvPolynomial Filter Topology
variable {m L : ℕ}
def toReal (p : Poly m ℚ) : Poly m ℝ := MvPolynomial.map (Rat.castHom ℝ) p
def liftBi : ℚ →+* Bi := Polynomial.C.comp Polynomial.C
def up (p : Poly m ℚ) : Poly m Bi := MvPolynomial.map liftBi p

theorem upVal (c t : ℝ) (p : Poly m ℚ) :
    MvPolynomial.map (specialize c t) (up p) = toReal p := by
  unfold up toReal
  rw [MvPolynomial.map_map]
  rw [show (specialize c t).comp liftBi = Rat.castHom ℝ from Subsingleton.elim _ _]

theorem realDeg (p : Poly m ℚ) : (toReal p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset (Rat.castHom ℝ) p)

def symRule (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) : Rule m (L-1) Bi where
  r i := C (liftBi (-1 / L) * Polynomial.X) * up (pderiv i p)
  lt i := (totalDegree_mul _ _).trans_lt (by
    rw [totalDegree_C,zero_add]
    exact (show (up (pderiv i p)).totalDegree ≤ (pderiv i p).totalDegree from Finset.sup_mono (support_map_subset liftBi _)).trans_lt
      (deriv_degree p i h l))

theorem symMap (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) (c t : ℝ) (i : Fin m) :
    MvPolynomial.map (specialize c t) ((symRule p h l).r i) =
      (systemOf (toReal p) ((realDeg p).trans_lt h) l t⁻¹).r i := by
  simp only [symRule, systemOf, map_mul, map_C, upVal, toReal, pderiv_map]
  congr 2
  simp [liftBi, specialize]
  rw [← map_mul]
  congr 1
  ring

def cutoff (p : Poly m ℚ) (L : ℕ) : Poly m Bi :=
  C (Polynomial.C (Polynomial.X : Polynomial ℚ)) - (C (Polynomial.X : Bi) * up p + ∑ i, X i ^ L)

theorem cutoffVal (p : Poly m ℚ) (L : ℕ) (c t : ℝ) :
    MvPolynomial.map (specialize c t) (cutoff p L) = C c - polynomial (toReal p) L t := by
  simp only [cutoff, polynomial, map_sub, map_add, map_mul, map_C, upVal,
    map_sum, map_pow, map_X]
  simp [specialize]

def arSig (U : Rule m L Bi) (p : Poly m Bi) : ℤ :=
  let _ := boxEnum m L
  computeSig Finset.univ.toList lexSign (U.table p)

theorem arSig_sound (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) (f : Poly m Bi) :
    ∀ᶠ c in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
    signature (hermite ((systemOf (toReal p) ((realDeg p).trans_lt h) l t⁻¹).proj
      (MvPolynomial.map (specialize c t) f))) = arSig (symRule p h l) f := by
  let _ := boxEnum m (L-1)
  have a := Rule.traceSound (symRule p h l) f Finset.univ.toList (by simp)
  rw [asymp, eventually_map, eventually_curry_iff] at a
  exact a.mono fun c hc => hc.mono fun t ht => ht _ (symMap p h l c t)

def tally (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) : ℤ :=
  let U := symRule p h l
  arSig U ((cutoff p L)^2) + arSig U (cutoff p L)

theorem feasible (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L)
    (e : Even L) (nn : ∀ x, 0 ≤ val (toReal p) x) :
    (∃ x, val (toReal p) x = 0) ↔ 0 < tally p h l := by
  let D : Empty → Poly m ℝ := Empty.elim
  have b : Setup (val (toReal p)) (fun i => val (D i)) L :=
    ⟨val_cont _,fun i => i.elim,nn,fun _ i => i.elim,e,by omega⟩
  have a := realTest (toReal p) D ((realDeg p).trans_lt h) l b
  simp only [IsEmpty.forall_iff,true_and] at a
  refine a.trans ?_
  have v : ∀ᶠ c in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      tests (toReal p) D ((realDeg p).trans_lt h) l c t = tally p h l := by
    filter_upwards [arSig_sound p h l ((cutoff p L)^2), arSig_sound p h l (cutoff p L)] with c a₁ a₂
    filter_upwards [a₁,a₂] with t u v
    rw [map_pow, cutoffVal, map_pow] at u
    rw [cutoffVal] at v
    simp [tests, numerator, tally, ← u, ← v]
  constructor
  · intro r
    obtain ⟨c,j,k⟩ := (r.and v).exists
    obtain ⟨t,t₁,t₂⟩ := (j.and k).exists
    exact t₂ ▸ t₁
  · intro r
    exact v.mono fun _ h' => h'.mono fun _ q => q.symm ▸ r
end
end PG.Arith
