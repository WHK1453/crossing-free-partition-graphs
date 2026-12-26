import PartitionGraphs.SignCount
import PartitionGraphs.Gradient
namespace PG.Arith
open MvPolynomial Filter Topology
noncomputable section
variable {m N L : ℕ} {ι : Type} [Fintype ι]

namespace Rule
variable (R : Rule m N ℝ)
theorem root (x : Space m) :
    (∀ i, val (R.rel i) x = 0) ↔ ∃ a : Pt R.Alg, ∀ p, ev a (R.proj p) = val p x := by
  constructor
  · intro h
    have j : R.relations ≤ RingHom.ker (aeval x : Poly m ℝ →ₐ[ℝ] ℝ).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h i
    let f := Ideal.Quotient.liftₐ R.relations (aeval x : Poly m ℝ →ₐ[ℝ] ℝ)
      (fun _ b => j b)
    obtain ⟨a,ha⟩ := evBij.surjective f
    exact ⟨a, fun p => by rw [ha]; rfl⟩
  · rintro ⟨a,h⟩ i
    have z : R.proj (R.rel i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
    rw [← h, z, map_zero]

theorem point (a : Pt R.Alg) : ∃ x : Space m, ∀ p, ev a (R.proj p) = val p x :=
  ⟨_, fun p => DFunLike.congr_fun (aeval_unique ((ev a).comp R.proj)) p⟩

theorem signed (D : ι → Poly m ℝ) (H : Poly m ℝ)
    (hd : ∀ x, 0 < val H x → ∀ i, val (D i) x ≠ 0) :
    0 < numerator (fun i => R.proj (D i)) ((R.proj H)^2) (R.proj H) ↔
    ∃ x, (∀ i, 0 < val (D i) x) ∧ 0 < val H x ∧ ∀ i, val (R.rel i) x = 0 := by
  let _ : IsArtinianRing R.Alg := IsArtinianRing.of_finite ℝ _
  let _ := Fintype.ofFinite (Pt R.Alg)
  rw [corrected]
  · constructor
    · rintro ⟨a,h,b⟩
      obtain ⟨x,e⟩ := R.point a
      exact ⟨x,fun i => by rw [← e]; exact b i, by rw [← e]; exact h,
        (R.root x).mpr ⟨a,e⟩⟩
    · rintro ⟨x,u,v,w⟩
      obtain ⟨a,e⟩ := (R.root x).mp w
      exact ⟨a, by rw [e]; exact v, fun i => by rw [e]; exact u i⟩
  · intro a
    obtain ⟨x,e⟩ := R.point a
    simp only [e]
    exact hd x
end Rule

def tests (p : Poly m ℝ) (D : ι → Poly m ℝ) (h : p.totalDegree < L) (hL : 1 < L)
    (C₀ t : ℝ) : ℤ :=
  let R := systemOf p h hL t⁻¹
  let H := R.proj (C C₀ - polynomial p L t)
  numerator (fun i => R.proj (D i)) (H^2) H

theorem realTest (p : Poly m ℝ) (D : ι → Poly m ℝ) (h : p.totalDegree < L) (hL : 1 < L)
    (b : Setup (val p) (fun i => val (D i)) L) :
    (∃ x, (∀ i, 0 < val (D i) x) ∧ val p x = 0) ↔
    ∀ᶠ C₀ in atTop, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < tests p D h hL C₀ t := by
  refine b.critical.trans ?_
  apply eventually_congr
  refine Eventually.of_forall fun c => eventually_congr ?_
  filter_upwards [small c zero_lt_one] with t ht
  let R := systemOf p h hL t⁻¹
  have v (x : Space m) : 0 < val (C c - polynomial p L t) x ↔ deform (val p) L t x < c := by
    rw [← poly_val]
    simp [val]
  have d (x : Space m) (u : 0 < val (C c - polynomial p L t) x) (i : ι) :
      val (D i) x ≠ 0 := by
    intro z
    exact ((b.lower ht.1 x).2.trans_lt
      ((mul_lt_mul_of_pos_right ((v x).mp u) ht.1).trans ht.2)).not_ge (b.wall x i z)
  unfold tests
  rw [R.signed D _ d]
  simp only [Setup.Hit, strict, v, system_zero p h hL, R]
end
end PG.Arith
