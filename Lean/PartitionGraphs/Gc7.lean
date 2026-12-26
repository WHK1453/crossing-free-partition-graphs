import PartitionGraphs.Gc6

namespace PG.Gc

noncomputable section

theorem fc {K : Type*} [Fintype K] {Λ : K → Type} [∀ i, Fintype (Λ i)] {n k : ℕ}
    (E : (Σ i, Λ i) ≃ Fin n) (F : K ≃ Fin k) (i : Fin k) :
    (Finset.univ.filter fun t => F (E.symm t).1 = i).card = Fintype.card (Λ (F.symm i)) := by
  classical
  rw [Finset.card_filter, Equiv.sum_comp E.symm fun s : Σ i, Λ i => if F s.1 = i then 1 else 0,
    Fintype.sum_sigma, Finset.sum_eq_single (F.symm i)]
  · simp
  · intro j _ h
    refine Finset.sum_eq_zero fun l _ => ?_
    have : F j ≠ i := fun e => h (by rw [← e]; simp)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ho {m : ℕ} (z : Fin m → ℝ) :
    ∃ y : Fin m → ℝ, ∑ l, y l • (Pi.single l 1 : Fin m → ℝ) = z := by
  refine ⟨z, ?_⟩
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

def le (d m : ℕ) (h : d = 3 + m) : (V3 × (Fin m → ℝ)) ≃ₗ[ℝ] PG.E d :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod]
    simp [h])

theorem cr (n m : ℕ) (i : Fin 3 × Bool) :
    Fintype.card (L7 n (Fin m) (Sum.inl i)) = 3 + m :=
  (Fintype.card_congr (Equiv.refl (Bool ⊕ Option (Fin m)))).trans (by simp; omega)

theorem cr' (n m : ℕ) (l : Fin n) : Fintype.card (L7 n (Fin m) (Sum.inr l)) = 1 :=
  Fintype.card_unit

end

end PG.Gc

theorem PG.pc7 : PG.Pc7 := by
  classical
  intro d k hd hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨n, hn⟩ : ∃ n, k = 6 + n := Nat.exists_eq_add_of_le (by omega)
  obtain ⟨x, h, _⟩ := Gc.as (Λ := Gc.L7 n (Fin m))
    (Gc.x7 n fun l : Fin m => (Pi.single l 1 : Fin m → ℝ))
    (Gc.y7 n (fun l : Fin m => (Pi.single l 1 : Fin m → ℝ)) Gc.ho)
  have cE : Fintype.card (Σ i, Gc.L7 n (Fin m) i) = k + 6 * (3 + m - 1) := by
    rw [Fintype.card_sigma, Fintype.sum_sum_type]
    simp only [Gc.cr, Gc.cr']
    simp
    omega
  have cF : Fintype.card (Gc.K7 n) = k := by
    simp [hn]
  let E := Fintype.equivFinOfCardEq cE
  let F := Fintype.equivFinOfCardEq cF
  refine ⟨_, _, Gc.tr h E F (Gc.le _ m rfl), ?_⟩
  have e : ∀ i, (Finset.univ.filter fun t => F (E.symm t).1 = i).card = 1 ↔
      (F.symm i).isRight = true := by
    intro i
    rw [Gc.fc E F i]
    rcases F.symm i with j | l
    · rw [Gc.cr]
      simp
      omega
    · rw [Gc.cr']
      simp
  have q : (Finset.univ.filter fun i : Fin k => (F.symm i).isRight = true).card = k - 6 := by
    rw [Finset.card_filter,
      Equiv.sum_comp F.symm fun s : Gc.K7 n => if s.isRight = true then 1 else 0,
      Fintype.sum_sum_type]
    simp [hn]
  rw [← q]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact e i
