import PartitionGraphs.RegularCut
namespace PG.Arith
noncomputable section
open MvPolynomial Filter Topology
variable {m L : ℕ} {ι : Type} [Fintype ι]
def wordSum (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) : ℤ :=
  ∑ s ∈ (Finset.univ : Finset ι).powerset,
    let q := ∏ i ∈ s, up (D i)
    arSig (symRule p h l) q + arSig (symRule p h l) (cutoff p L * q)

def wordCount (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) : ℚ :=
  (wordSum p D h l : ℚ) / (2 ^ (Fintype.card ι + 1))

theorem wordEvent (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) :
    ∀ᶠ c in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), wordSum p D h l =
      numerator (fun i => (sys p h l t).proj (toReal (D i))) 1 (gap p h l c t) := by
  classical
  let q (s : Finset ι) := ∏ i ∈ s, up (D i)
  filter_upwards [eventually_all.mpr (fun s => arSig_sound p h l (q s)),
    eventually_all.mpr (fun s => arSig_sound p h l (cutoff p L * q s))] with c a b
  filter_upwards [eventually_all.mpr a,eventually_all.mpr b] with t u v
  apply Finset.sum_congr rfl
  intro s _
  have e := u s
  have f := v s
  rw [map_mul, cutoffVal, map_mul] at f
  have z : MvPolynomial.map (specialize c t) (q s) = ∏ i ∈ s, toReal (D i) := by
    simp only [q,map_prod,upVal]
  rw [z,map_prod] at e f
  rw [one_mul]
  exact congrArg₂ (· + ·) e.symm f.symm

theorem wordExact (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L)
    (b : Setup (val (toReal p)) (fun i => val (toReal (D i))) L) :
    ∀ᶠ c in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      wordSum p D h l = tests (toReal p) (fun i => toReal (D i)) ((realDeg p).trans_lt h) l c t ∧
      ∃ n : ℕ, wordCount p D h l = (n : ℚ) := by
  classical
  filter_upwards [wordEvent p D h l,noBoundary p h l] with c a u
  filter_upwards [a,u,small c zero_lt_one] with t e w ht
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
    unfold wordCount
    rw [j, div_eq_iff (by positivity)]
    push_cast
    ring

theorem wordCorrect (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L)
    (b : Setup (val (toReal p)) (fun i => val (toReal (D i))) L) :
    0 < wordCount p D h l ↔ ∃ x, (∀ i, 0 < val (toReal (D i)) x) ∧ val (toReal p) x = 0 := by
  rw [realTest _ _ ((realDeg p).trans_lt h) l b,wordCount,div_pos_iff_of_pos_right (by positivity),
    Int.cast_pos]
  have v := wordExact p D h l b
  constructor
  · intro q
    exact v.mono fun _ u => u.mono fun _ r => r.1 ▸ q
  · intro z
    obtain ⟨_,i,j⟩ := (v.and z).exists
    obtain ⟨_,⟨e,_⟩,g⟩ := (i.and j).exists
    exact e.symm ▸ g
end
end PG.Arith
