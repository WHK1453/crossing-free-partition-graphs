import PartitionGraphs.Pl1

namespace PG.Pl

noncomputable section

def dt (v : E 2) : E 2 →ₗ[ℝ] ℝ :=
  v 0 • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 -
    v 1 • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0

theorem dt_e (v w : E 2) : dt v w = v 0 * w 1 - v 1 * w 0 := rfl

structure Go (n : ℤ) (u : ℤ → E 2) : Prop where
  o : ∀ j, u (j + n) = -u j
  d : ∀ i j, i < j → j < i + n → 0 < dt (u i) (u j)

structure Ge (S : Finset (E 2)) (p : E 2) (n : ℤ) (u : ℤ → E 2) : Prop extends Go n u where
  x : ∀ x ∈ S, ∃ t, u t = x - p
  t : ∀ t, u (t + n) + p ∈ S ↔ ¬u t + p ∈ S
  g : Ga (fun t => u t + p ∈ S) n ∨ ∀ t, 0 ≤ t → t < n → u t + p ∈ S

theorem dz {S : Finset (E 2)} {p : E 2} (g : Gn S p) {x y : E 2} (hx : x ∈ S) (hy : y ∈ S)
    (n : x ≠ y) : dt (x - p) (y - p) ≠ 0 := by
  intro z
  rw [dt_e] at z
  simp only [Pi.sub_apply] at z
  refine g x hx y hy n (mem_affineSpan_pair_iff_exists_lineMap_eq.2 ?_)
  by_cases c : y 0 - x 0 = 0
  · have c' : y 1 - x 1 ≠ 0 := by
      intro q
      apply n
      funext i
      fin_cases i
      · exact (sub_eq_zero.1 c).symm
      · exact (sub_eq_zero.1 q).symm
    refine ⟨(p 1 - x 1) / (y 1 - x 1), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      linear_combination z
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
  · refine ⟨(p 0 - x 0) / (y 0 - x 0), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      linear_combination -z

theorem en {V : Type*} [DecidableEq V] {S : Finset V} (n : S.Nonempty) (K : V → ℝ)
    (i : ∀ x ∈ S, ∀ y ∈ S, K x = K y → x = y) : ∃ e : ℤ → V,
      (∀ r : ℤ, 0 ≤ r → r < S.card → e r ∈ S) ∧
      (∀ r s : ℤ, 0 ≤ r → r < s → s < S.card → K (e r) < K (e s)) ∧
      ∀ x ∈ S, ∃ r : ℤ, 0 ≤ r ∧ r < S.card ∧ e r = x := by
  obtain ⟨v, _⟩ := n
  have c : (S.image K).card = S.card :=
    Finset.card_image_of_injOn fun x hx y hy => i x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy)
  let f := (S.image K).orderEmbOfFin c
  have a : ∀ r, ∃ x ∈ S, K x = f r := fun r =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem (S.image K) c r)
  choose q q1 q2 using a
  have w : ∀ (r : ℤ), 0 ≤ r → ∀ h : r < S.card, r.toNat < S.card := by
    intro r _ _
    omega
  refine ⟨fun r => if h : r.toNat < S.card then q ⟨r.toNat, h⟩ else v, ?_, ?_, ?_⟩
  · intro r a b
    simp only [dite_eq_left (w r a b)]
    exact q1 _
  · intro r s a b d
    simp only [dite_eq_left (w r a (b.trans d)), dite_eq_left (w s (by omega) d), q2]
    refine f.strictMono ?_
    show r.toNat < s.toNat
    omega
  · intro x hx
    have m : K x ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem K hx)
    obtain ⟨r, hr⟩ := m
    refine ⟨(r.1 : ℤ), by omega, by have := r.2; omega, ?_⟩
    have h : ((r.1 : ℤ)).toNat < S.card := by have := r.2; omega
    simp only [dite_eq_left h]
    exact i _ (q1 _) _ hx ((q2 _).trans hr)

def la (a : E 2) (v : E 2) : ℝ := a 0 * v 0 + a 1 * v 1

def lb (a : E 2) (v : E 2) : ℝ := a 0 * v 1 - a 1 * v 0

theorem dk {a v w : E 2} (hv : 0 < la a v) (hw : 0 < la a w)
    (h : lb a v / la a v < lb a w / la a w) : 0 < dt v w := by
  rw [div_lt_div_iff₀ hv hw] at h
  have e : (a 0 ^ 2 + a 1 ^ 2) * dt v w = la a v * lb a w - lb a v * la a w := by
    rw [dt_e, la, la, lb, lb]
    ring
  refine pos_of_mul_pos_right (a := a 0 ^ 2 + a 1 ^ 2) ?_ (by positivity)
  rw [e]
  linarith

theorem lf (f : E 2 →ₗ[ℝ] ℝ) : ∃ a : E 2, ∀ v, f v = la a v := by
  refine ⟨fun i => f (Pi.single i 1), fun v => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ f v, Fin.sum_univ_two, la, smul_eq_mul, smul_eq_mul]
  have e : ∀ i : Fin 2, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    intro i
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [e, e]
  ring

theorem ha {S : Finset (E 2)} {p : E 2} (h : ∀ x ∈ S, x ≠ p) : ∃ a : E 2,
    (∀ x ∈ S, la a (x - p) ≠ 0) ∧
      ((∀ x ∈ S, 0 < la a (x - p)) ∨ ¬∃ f : E 2 →ₗ[ℝ] ℝ, ∀ x ∈ S, 0 < f (x - p)) := by
  by_cases c : ∃ f : E 2 →ₗ[ℝ] ℝ, ∀ x ∈ S, 0 < f (x - p)
  · obtain ⟨f, hf⟩ := c
    obtain ⟨a, e⟩ := lf f
    have z : ∀ x ∈ S, 0 < la a (x - p) := fun x hx => by
      rw [← e]
      exact hf x hx
    exact ⟨a, fun x hx => (z x hx).ne', Or.inl z⟩
  · obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
      (fun i : S => (i : E 2) - p) (fun i => sub_ne_zero.2 (h i.1 i.2))
    obtain ⟨a, e⟩ := lf f
    exact ⟨a, fun x hx => by rw [← e]; exact hf ⟨x, hx⟩, Or.inr c⟩

theorem gp {S : Finset (E 2)} {p : E 2} (g : Gn S p) (c : 2 ≤ S.card) : ∀ x ∈ S, x ≠ p := by
  intro x hx e
  obtain ⟨y, hy, n⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x
  refine g x hx y hy n.symm ?_
  rw [← e]
  exact left_mem_affineSpan_pair ℝ x y

end

end PG.Pl
