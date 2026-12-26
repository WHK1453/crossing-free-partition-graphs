import PartitionGraphs.RationalCut
namespace PG.Arith
noncomputable section
open Filter Topology
variable {m L : ℕ} (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L)
def eliminant : Bi :=
  let _ := boxEnum m (L-1)
  (Algebra.leftMulMatrix (symRule p h l).basis ((symRule p h l).proj (cutoff p L))).det

def spectrum (t : ℝ) :=
  let _ := boxEnum m (L-1)
  (Algebra.leftMulMatrix (sys p h l t).basis
    ((sys p h l t).proj (polynomial (toReal p) L t))).charpoly

theorem spec (v t : ℝ) :
    specialize v t (eliminant p h l) = (spectrum p h l t).eval v := by
  let _ := boxEnum m (L-1)
  let R := symRule p h l
  let S := sys p h l t
  unfold eliminant spectrum
  dsimp only
  rw [RingHom.map_det, Matrix.eval_charpoly]
  have a : Matrix.scalar (box m (L-1)) v =
      Algebra.leftMulMatrix S.basis (S.proj (MvPolynomial.C v)) := by
    change _ = Algebra.leftMulMatrix S.basis (S.proj (algebraMap ℝ _ v))
    rw [AlgHom.commutes,AlgHom.commutes]
    rfl
  rw [a, ← map_sub, ← map_sub, ← cutoffVal p L v t]
  congr 1
  ext i j
  change specialize v t (Algebra.leftMulMatrix R.basis (R.proj _) i j) = _
  have e (k) : R.basis k = R.proj (mon k.val) := Module.Basis.mk_apply _ _ _
  have f (k) : S.basis k = S.proj (mon k.val) := Module.Basis.mk_apply _ _ _
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, e, f,
    ← map_mul, ← map_mul, R.coords,S.coords, ← MvPolynomial.coeff_map,
    R.nfMap S _ (symMap p h l v t)]
  simp [mon]

theorem elim_ne : eliminant p h l ≠ 0 := by
  intro z
  have a : spectrum p h l 1 = 0 := Polynomial.funext fun v => by
    rw [← spec,z,map_zero,Polynomial.eval_zero]
  let _ := boxEnum m (L-1)
  exact (Matrix.charpoly_monic _).ne_zero a

def bound := cap (eliminant p h l).leadingCoeff

theorem eval_root (t : ℝ) (a : Pt (sys p h l t).Alg) :
    specialize (ev a ((sys p h l t).proj (polynomial (toReal p) L t))) t
      (eliminant p h l) = 0 := by
  let _ := boxEnum m (L-1)
  rw [spec, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply]
  unfold spectrum
  rw [Algebra.aeval_charpoly_leftMulMatrix, map_zero]

theorem boundedTest {ι : Type} [Fintype ι] (D : ι → Poly m ℚ)
    (b : Setup (val (toReal p)) (fun i => val (toReal (D i))) L) :
    (∃ x, (∀ i, 0 < val (toReal (D i)) x) ∧ val (toReal p) x = 0) ↔
    ∀ᶠ t in 𝓝[>] (0:ℝ), Setup.Hit (val (toReal p)) (fun i => val (toReal (D i))) L
      (bound p h l) t := by
  refine ⟨?_, fun u => b.backward u.frequently⟩
  rintro ⟨x,hx,hp⟩
  filter_upwards [b.forward hx hp (lt_add_one _),away _ (elim_ne p h l) (energy L x + 1)]
    with t w u
  obtain ⟨y,hy,by',dy⟩ := w
  refine ⟨y,hy,?_,dy⟩
  obtain ⟨a,e⟩ := ((sys p h l t).root y).mp ((system_zero _ _ l t y).mp dy)
  have z := eval_root p h l t a
  rw [e,poly_val] at z
  exact lt_of_not_ge fun k => u _ k by'.le z
end
end PG.Arith
