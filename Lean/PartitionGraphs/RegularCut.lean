import PartitionGraphs.Arithmetic
namespace PG.Arith
noncomputable section
open MvPolynomial Filter Topology
variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

theorem regular (H : A) :
    signature (hermite (H^2)) = signature (hermite (1:A)) ↔ ∀ a, ev a H ≠ 0 := by
  let _ := IsArtinianRing.of_finite ℝ A
  let _ := Fintype.ofFinite (Pt A)
  have u (a : Pt A) : sgn (ev a (H^2)) = if ev a H = 0 then 0 else 1 := by
    rw [map_pow]
    by_cases z : ev a H = 0
    · simp [z,sgn]
    · simp [sgn,z,sq_pos_of_ne_zero z]
  have g (a : Pt A) : sgn (ev a 1) = 1 := by simp [sgn]
  rw [hermiteSignature,hermiteSignature,Finset.sum_eq_sum_iff_of_le
    (fun i _ => by rw [u,g]; split <;> norm_num)]
  simp only [u,g,Finset.mem_univ,forall_const]
  apply forall_congr'; intro i; split <;> simp_all only [ne_eq,not_true_eq_false,zero_ne_one,not_false_eq_true]

theorem evalBound {ι : Type} [Fintype ι] (w : ι → Pt A) (j : Function.Injective w) :
    Fintype.card ι ≤ Module.finrank ℝ A := by
  classical
  choose e _ one off using (liftPoint (A := A))
  suffices LinearIndependent ℝ (fun i => e (w i)) from this.fintype_card_le_finrank
  rw [linearIndependent_iff']
  intro s f h i hi
  have t := congrArg (ev (w i)) h
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem _ hi] at t
  · rw [map_smul] at t
    have g : ev (w i) (e (w i)) = 1 := by
      change (w i).property.some (red _ _) = 1
      rw [one,map_one]
    simpa [g] using t
  · intro k _ n
    rw [map_smul, (ev_zero _ _).mpr (off _ _ (fun q => n (j (Subtype.ext q.symm)))),smul_zero]

variable {m L : ℕ} (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L)
abbrev sys (t : ℝ) := systemOf (toReal p) ((realDeg p).trans_lt h) l t⁻¹
def gap (c t : ℝ) := (sys p h l t).proj (C c - polynomial (toReal p) L t)

theorem noBoundary :
    ∀ᶠ c in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a, ev a (gap p h l c t) ≠ 0 := by
  have event : ∀ᶠ c in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∀ a, ev a (gap p h l c t) ≠ 0) ↔
      arSig (symRule p h l) (cutoff p L ^ 2) = arSig (symRule p h l) 1 := by
    filter_upwards [arSig_sound p h l (cutoff p L ^ 2),arSig_sound p h l 1] with c u v
    filter_upwards [u,v] with t a b
    rw [map_pow, cutoffVal, map_pow] at a
    rw [map_one,map_one] at b
    rw [← a,← b]
    exact (regular _).symm
  obtain ⟨c,hc⟩ := eventually_atTop.1 event
  let _ := Fintype.ofFinite (box m (L-1))
  let n := Fintype.card (box m (L-1))
  let r (i : Fin (n+1)) := c + (i.val : ℝ)
  have g : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      (∀ a, ev a (gap p h l (r i) t) ≠ 0) ↔
      arSig (symRule p h l) (cutoff p L ^ 2) = arSig (symRule p h l) 1 :=
    eventually_all.mpr fun i => hc _ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  obtain ⟨t,ht⟩ := g.exists
  suffices b : arSig (symRule p h l) (cutoff p L ^ 2) = arSig (symRule p h l) 1 from
    event.mono fun _ u => u.mono fun _ e => e.mpr b
  by_contra z
  have u (i : Fin (n+1)) : ∃ a, ev a (gap p h l (r i) t) = 0 := by
    by_contra! q
    exact z ((ht i).mp q)
  choose w hw using u
  have j : Function.Injective w := by
    intro i j e
    have y := hw i
    rw [e] at y
    have k := hw j
    simp [gap,sub_eq_zero] at y k
    have v : r i = r j := y.trans k.symm
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_left_cancel v))
  have a := evalBound w j
  rw [Fintype.card_fin,Module.finrank_eq_card_basis (sys p h l t).basis] at a
  exact Nat.not_succ_le_self n a
end
end PG.Arith
