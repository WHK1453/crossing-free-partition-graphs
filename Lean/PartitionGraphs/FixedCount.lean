import PartitionGraphs.Spectrum
namespace PG.Arith
noncomputable section
open MvPolynomial Filter Topology
variable {m L : ℕ} {ι : Type} [Fintype ι]
def fixedCut (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) : Poly m Bi :=
  C (liftBi (bound p h l)) - (C (Polynomial.X : Bi) * up p + ∑ i, X i ^ L)

theorem fixedVal (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) (c t : ℝ) :
    MvPolynomial.map (specialize c t) (fixedCut p h l) =
    C (bound p h l : ℝ) - polynomial (toReal p) L t := by
  simp only [fixedCut, polynomial, map_sub, map_add, map_mul, map_C, upVal,
    map_sum, map_pow, map_X]
  simp [specialize,liftBi]

theorem clear (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a, ev a (gap p h l (bound p h l) t) ≠ 0 := by
  filter_upwards [away _ (elim_ne p h l) (bound p h l)] with t u
  intro a z
  have e := eval_root p h l t a
  simp [gap,sub_eq_zero] at z
  rw [← z] at e
  exact u _ le_rfl le_rfl e

def fixedSum (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) : ℤ :=
  ∑ s ∈ (Finset.univ : Finset ι).powerset,
    let q := ∏ i ∈ s, up (D i)
    arSig (symRule p h l) q + arSig (symRule p h l) ((fixedCut p h l) * q)

def fixedCount (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) : ℚ :=
  (fixedSum p D h l : ℚ) / (2 ^ (Fintype.card ι + 1))

theorem fixedEvent (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), fixedSum p D h l =
      numerator (fun i => (sys p h l t).proj (toReal (D i))) 1 (gap p h l (bound p h l) t) := by
  classical
  let q (s : Finset ι) := ∏ i ∈ s, up (D i)
  obtain ⟨c,a,b⟩ := ((eventually_all.mpr (fun s => arSig_sound p h l (q s))).and
    (eventually_all.mpr (fun s => arSig_sound p h l (fixedCut p h l * q s)))).exists
  filter_upwards [eventually_all.mpr a,eventually_all.mpr b] with t u v
  apply Finset.sum_congr rfl
  intro s _
  have e := u s
  have f := v s
  rw [map_mul, fixedVal, map_mul] at f
  have z : MvPolynomial.map (specialize c t) (q s) = ∏ i ∈ s, toReal (D i) := by
    simp only [q,map_prod,upVal]
  rw [z,map_prod] at e f
  rw [one_mul]
  exact congrArg₂ (· + ·) e.symm f.symm

theorem fixedExact (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L)
    (b : Setup (val (toReal p)) (fun i => val (toReal (D i))) L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      fixedSum p D h l = tests (toReal p) (fun i => toReal (D i)) ((realDeg p).trans_lt h) l (bound p h l) t ∧
      ∃ n : ℕ, fixedCount p D h l = (n : ℚ) := by
  classical
  filter_upwards [fixedEvent p D h l,clear p h l,small (bound p h l) zero_lt_one] with t e w ht
  let c : ℝ := bound p h l
  let R := sys p h l t
  let _ := IsArtinianRing.of_finite ℝ R.Alg
  let _ := Fintype.ofFinite (Pt R.Alg)
  let d (i : ι) := R.proj (toReal (D i))
  let H := gap p h l c t
  have hd (a : Pt R.Alg) (g : 0 < ev a H) (i : ι) : ev a (d i) ≠ 0 := by
    obtain ⟨x,f⟩ := R.point a
    change 0 < ev a (R.proj (C c - polynomial (toReal p) L t)) at g
    rw [f] at g
    have z : deform (val (toReal p)) L t x < c := by
      rw [← poly_val]; simpa [val] using g
    intro k
    have q := (b.lower ht.1 x).2.trans_lt ((mul_lt_mul_of_pos_right z ht.1).trans ht.2)
    exact q.not_ge (b.wall x i ((f _).symm.trans k))
  have j := e.trans (original d H w hd)
  constructor
  · exact j.trans (count d (H^2) H (fun a => by
      rw [map_pow]
      have e : ev a H ≠ 0 := w a
      simp [sgn,e,sq_pos_of_ne_zero e]) hd).symm
  · refine ⟨(Finset.univ.filter (good d H)).card, ?_⟩
    unfold fixedCount
    rw [j, div_eq_iff (by positivity)]
    push_cast
    ring


theorem fixedCorrect (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L)
    (b : Setup (val (toReal p)) (fun i => val (toReal (D i))) L) :
    0 < fixedCount p D h l ↔ ∃ x, (∀ i, 0 < val (toReal (D i)) x) ∧ val (toReal p) x = 0 := by
  rw [boundedTest p h l D b, fixedCount, div_pos_iff_of_pos_right (by positivity), Int.cast_pos]
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < fixedSum p D h l ↔
      Setup.Hit (val (toReal p)) (fun i => val (toReal (D i))) L (bound p h l) t := by
    let c : ℝ := bound p h l
    filter_upwards [fixedExact p D h l b,small c zero_lt_one] with t e ht
    rw [e.1]
    let R := systemOf (toReal p) ((realDeg p).trans_lt h) l t⁻¹
    have v (x : Space m) : 0 < val (C c - polynomial (toReal p) L t) x ↔ deform (val (toReal p)) L t x < c := by
      rw [← poly_val]
      simp [val]
    have d (x : Space m) (u : 0 < val (C c - polynomial (toReal p) L t) x) (i : ι) :
        val (toReal (D i)) x ≠ 0 := by
      intro z
      exact ((b.lower ht.1 x).2.trans_lt
        ((mul_lt_mul_of_pos_right ((v x).mp u) ht.1).trans ht.2)).not_ge (b.wall x i z)
    unfold tests
    rw [R.signed (fun i => toReal (D i)) _ d]
    simp only [Setup.Hit, strict, v, system_zero (toReal p) ((realDeg p).trans_lt h) l, R]
    rfl
  exact ⟨fun z => u.mono fun _ a => a.mp z,fun z => by
    obtain ⟨_,e,v⟩ := (u.and z).exists
    exact e.mpr v⟩
end
end PG.Arith
