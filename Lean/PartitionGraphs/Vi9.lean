import PartitionGraphs.Vi8

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [AddCommGroup I] [Module ℝ I] [DecidableEq I] {v : I → E 3}

theorem co {S A : Finset I} {k : ℕ} {h : E 3 →ₗ[ℝ] ℝ} {P : Finset (Finset I)} (o : Ok v S k P)
    (AP : A ∈ P) (hA : ∀ x ∈ A, 0 < h (v x)) (h0 : ∀ x ∈ S, h (v x) ≠ 0)
    (np : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ c : ℝ, v x ≠ c • v y)
    (e : ∃ B ∈ P, B ≠ A ∧ 1 < B.card ∧ ∃ x ∈ B, 0 < h (v x)) :
    ∃ (Q : Finset (Finset I)) (y : I), Rg v S k P Q ∧ y ∉ A ∧ 0 < h (v y) ∧ insert y A ∈ Q ∧
      ∀ C ∈ P, (∀ x ∈ C, h (v x) < 0) → C ∈ Q := by
  classical
  have sS : ∀ C ∈ P, ∀ y ∈ C, y ∈ S := fun C hC y hy => by
    rw [← o.c]
    exact Finset.mem_biUnion.2 ⟨C, hC, hy⟩
  have m : ∀ D, D ∈ (P.filter fun D => D ≠ A ∧ 1 < D.card) ↔ D ∈ P ∧ D ≠ A ∧ 1 < D.card :=
    fun D => Finset.mem_filter
  obtain ⟨B, hB, b1, b2, z, hz, hz'⟩ := e
  obtain ⟨U, hU, x, hx, p, c⟩ := key (v := v) (h := h) (D := P.filter fun D => D ≠ A ∧ 1 < D.card)
    (o.a A AP) hA (fun U hU => o.b A AP U ((m U).1 hU).1 ((m U).1 hU).2.1.symm)
    (fun U hU U' hU' n => o.b U ((m U).1 hU).1 U' ((m U').1 hU').1 n)
    (fun U hU x hx y hy => np x (sS U ((m U).1 hU).1 x hx) y (sS U ((m U).1 hU).1 y hy))
    (fun U hU x hx => h0 x (sS U ((m U).1 hU).1 x hx)) ⟨B, (m B).2 ⟨hB, b1, b2⟩, z, hz, hz'⟩
  obtain ⟨U1, U2, U3⟩ := (m U).1 hU
  refine ch (o.a A AP) hA h0 np S.card P U x o AP U1 U2 hx U3 p
    (fun D h1 h2 h3 => c D ((m D).2 ⟨h1, h2, h3⟩)) fun Z hZ => Finset.card_le_card fun z hz => ?_
  exact sS _ (hZ z hz).1 z (Finset.mem_singleton_self z)

theorem ro {S : Finset I} {k : ℕ} {P Q : Finset (Finset I)} (o : Ok v S k P)
    (r : Rg v S k P Q) : Ok v S k Q := by
  rcases Relation.ReflTransGen.cases_tail r with e | ⟨_, _, e⟩
  · rw [e]
    exact o
  · exact e.2.1

section

variable {p : E 3} {S : Finset (E 3)} {k : ℕ} {P Q : Finset (Finset (E 3))}

theorem o1 (c : Cf S k P) (r : Rd p P) : Ok (fun x => x - p) S k P := ⟨c.a, r, c.c, c.d⟩

theorem o2 (o : Ok (fun x => x - p) S k P) : Cf S k P ∧ Rd p P := by
  refine ⟨⟨o.a, fun A a B b n => ?_, o.c, o.d⟩, o.b⟩
  obtain ⟨f, u, w⟩ := o.b A a B b n
  refine Sp.dj ⟨-f, -f p, fun x hx => ?_, fun x hx => ?_⟩
  · have := u x hx
    rw [map_sub] at this
    rw [LinearMap.neg_apply]
    linarith
  · have := w x hx
    rw [map_sub] at this
    rw [LinearMap.neg_apply]
    linarith

theorem o3 (o : Ok (fun x => x - p) S k P) (r : Rg (fun x => x - p) S k P Q) :
    Rp S k p P Q := by
  unfold Rg at r
  induction r with
  | refl => exact rp_r (o2 o).1 (o2 o).2
  | tail _ e ih =>
    exact ih.t (rp_m (o2 e.1).1 (o2 e.2.1).1 (o2 e.1).2 (o2 e.2.1).2 e.2.2)

end

theorem gp {S : Finset (E 3)} {p : E 3} (g : Gn S p) : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∀ c : ℝ, x - p ≠ c • (y - p) := by
  intro x hx y hy n c e
  by_cases h : c = 1
  · rw [h, one_smul] at e
    exact n (sub_left_injective e)
  · have k : 1 - c ≠ 0 := fun z => h (by linarith)
    apply g x hx y hy n
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨-c / (1 - c), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    have : x = p + c • (y - p) := by rw [← e]; abel
    have q : 1 - -c / (1 - c) = (1 - c)⁻¹ := by
      field_simp
      ring
    apply smul_right_injective _ k
    show (1 - c) • ((1 - -c / (1 - c)) • x + (-c / (1 - c)) • y) = (1 - c) • p
    rw [q, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ k, mul_div_cancel₀ _ k, one_smul]
    nth_rewrite 1 [this]
    module

end

end PG.Vi

namespace PG

theorem p82 : P82 := by
  intro S k p h P A c r g h0 AP hA e
  have o := Vi.o1 c r
  obtain ⟨Q, y, a1, a2⟩ := Vi.co o AP hA h0 (Vi.gp g) e
  exact ⟨Q, y, Vi.o3 o a1, a2⟩

end PG
