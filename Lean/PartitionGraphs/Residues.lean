import PartitionGraphs.Inertia
namespace PG.Arith
noncomputable section
variable (A : Type) [CommRing A] [Algebra ℝ A]
abbrev Res (p : MaximalSpectrum A) := A ⧸ p.asIdeal
abbrev Pt := {p : MaximalSpectrum A // Nonempty (Res A p ≃ₐ[ℝ] ℝ)}
variable {A}
def red (p : MaximalSpectrum A) := Ideal.Quotient.mkₐ ℝ p.asIdeal
def ev (p : Pt A) : A →ₐ[ℝ] ℝ := p.2.some.toAlgHom.comp (red p.val)
theorem ev_zero (p : Pt A) (x : A) : ev p x = 0 ↔ red p.val x = 0 :=
  map_eq_zero_iff _ p.2.some.injective

variable [FiniteDimensional ℝ A]
local instance art : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
def residues (A : Type) [CommRing A] [Algebra ℝ A] : A →+* ∀ p : MaximalSpectrum A, Res A p :=
  RingHom.pi fun p => Ideal.Quotient.mk p.asIdeal

theorem onto : Function.Surjective (residues A) := by
  intro z
  obtain ⟨y, rfl⟩ := (IsArtinianRing.quotNilradicalEquivPi A).surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, rfl⟩

theorem nil {x : A} (h : ∀ p, red p x = 0) : IsNilpotent x := by
  rw [← mem_nilradical, IsArtinianRing.nilradical_eq_iInf, Ideal.mem_iInf]
  exact fun p => Ideal.Quotient.eq_zero_iff_mem.mp (h p)

theorem traceEq {x y : A} (h : ∀ p, red p x = red p y) :
    Algebra.trace ℝ A x = Algebra.trace ℝ A y := by
  have t := nil (x := x-y) fun p => by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub, Algebra.trace_apply]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (t.map (Algebra.lmul ℝ A))).eq_zero

theorem liftPoint (i : Pt A) : ∃ e : A, IsIdempotentElem e ∧
    red i.val e = 1 ∧ ∀ p, p ≠ i.val → red p e = 0 := by
  classical
  let d : ∀ p : MaximalSpectrum A, Res A p := fun p => if p = i.val then 1 else 0
  have e : IsIdempotentElem d := by
    change d * d = d
    ext p
    simp only [Pi.mul_apply, d]
    split <;> simp
  obtain ⟨z, hz, q⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (residues A)
    (fun x hx => nil fun p => congrFun (show residues A x = 0 from hx) p) d (onto d) e
  refine ⟨z, hz, ?_, ?_⟩
  · change residues A z i.val = 1
    simp [q, d]
  · intro p hp
    change residues A z p = 0
    simp [q, d, hp]

theorem trace_pos {e : A} (h : IsIdempotentElem e) (ne : e ≠ 0) :
    0 < Algebra.trace ℝ A e := by
  have t : IsIdempotentElem (Algebra.lmul ℝ A e : A →ₗ[ℝ] A) := h.map (Algebra.lmul ℝ A)
  rw [Algebra.trace_apply]
  refine lt_of_le_of_ne ?_ fun u => ne ?_
  · rw [(LinearMap.IsIdempotentElem.isProj_range _ t).trace]
    positivity
  · have v := (LinearMap.IsIdempotentElem.trace_eq_zero_iff t).mp u.symm
    simpa using DFunLike.congr_fun v (1 : A)

theorem rotate : ∃ j : A, IsUnit j ∧ ∀ x : A, (∀ i : Pt A, ev i x = 0) →
    ∀ p, red p ((j*j)*x) = red p (-x) := by
  classical
  have u (p : MaximalSpectrum A) : ∃ z : Res A p, z ≠ 0 ∧
      (Nonempty (Res A p ≃ₐ[ℝ] ℝ) ∨ z*z = -1) := by
    let _ := Ideal.Quotient.field p.asIdeal
    rcases Real.nonempty_algEquiv_or (Res A p) with h | he
    · exact ⟨1, one_ne_zero, Or.inl h⟩
    · obtain ⟨e⟩ := he
      exact ⟨e.symm Complex.I, (map_ne_zero_iff _ e.symm.injective).mpr Complex.I_ne_zero,
        Or.inr (by rw [← map_mul, Complex.I_mul_I, map_neg, map_one])⟩
  choose z hz he using u
  obtain ⟨j, hj⟩ := onto z
  have eq (p : MaximalSpectrum A) : red p j = z p := congrFun hj p
  refine ⟨j, ?_, ?_⟩
  · by_contra h
    obtain ⟨I, hi, b⟩ := exists_max_ideal_of_mem_nonunits (show j ∈ nonunits A from h)
    exact hz ⟨I, hi⟩ ((eq ⟨I, hi⟩).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr b))
  · intro x hx p
    rw [map_mul, map_mul, eq, map_neg]
    rcases he p with g | g
    · have t : red p x = 0 := (ev_zero ⟨p,g⟩ x).mp (hx ⟨p,g⟩)
      rw [t, mul_zero, neg_zero]
    · rw [g, neg_one_mul]
end
end PG.Arith
