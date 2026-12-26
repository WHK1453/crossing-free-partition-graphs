import PartitionGraphs.Ra5

namespace PG.Ra

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

theorem up {S : Finset (E d)} {p : E d} {A : Fin 4 → Finset (E d)} (hA : ∀ i, A i ⊆ S)
    {b : Fin 4 → E d →ₗ[ℝ] ℝ} (w : ∀ i j, i ≠ j → ∀ x ∈ A i, b j (x - p) < b i (x - p))
    (m : Fin 4) {f : E d →ₗ[ℝ] ℝ}
    (hf : ∀ x ∈ S, ∀ j, (b j (x - p) < b m (x - p) → b j (x - p) < f (x - p)) ∧
      (b m (x - p) < b j (x - p) → f (x - p) < b j (x - p))) :
    ∀ i j, i ≠ j → ∀ x ∈ A i, Function.update b m f j (x - p) < Function.update b m f i (x - p) := by
  intro i j n x hx
  have t := w i j n x hx
  by_cases e : i = m
  · have e' : j ≠ m := fun q => n (e.trans q.symm)
    rw [Function.update_of_ne e', e, Function.update_self]
    rw [e] at t
    exact (hf x (hA i hx) j).1 t
  · rw [Function.update_of_ne e]
    by_cases e' : j = m
    · rw [e', Function.update_self]
      rw [e'] at t
      exact (hf x (hA i hx) i).2 t
    · rw [Function.update_of_ne e']
      exact t

theorem s4 (a : P85) {S : Finset (E (d + 1))} {p : E (d + 1)} {P : Finset (Finset (E (d + 1)))}
    (g : Gn S p) (s : 4 < S.card) (c : Cf S 4 P)
    {q : Finset (E (d + 1)) → (E (d + 1) →ₗ[ℝ] ℝ)}
    (w : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∀ x ∈ A, q B (x - p) < q A (x - p)) :
    ∃ Q, Rp S 4 p P Q ∧ Gs S 4 p Q := by
  let e : P ≃ Fin 4 := Finset.equivFinOfCardEq c.d
  let A : Fin 4 → Finset (E (d + 1)) := fun i => (e.symm i).1
  have hA : ∀ i, A i ∈ P := fun i => (e.symm i).2
  have sA : ∀ i, A i ⊆ S := fun i => cf_s c (hA i)
  have iA : ∀ i j, i ≠ j → A i ≠ A j := fun i j n m => n (e.symm.injective (Subtype.ext m))
  have eA : ∀ X ∈ P, ∃ i, A i = X := fun X hX => ⟨e ⟨X, hX⟩, by
    show (e.symm (e ⟨X, hX⟩)).1 = X
    rw [Equiv.symm_apply_apply]⟩
  let b0 : Fin 4 → E (d + 1) →ₗ[ℝ] ℝ := fun i => q (A i) - q (A 3)
  have w0 : ∀ i j, i ≠ j → ∀ x ∈ A i, b0 j (x - p) < b0 i (x - p) := by
    intro i j n x hx
    have := w _ (hA i) _ (hA j) (iA i j n) x hx
    show q (A j) (x - p) - q (A 3) (x - p) < q (A i) (x - p) - q (A 3) (x - p)
    linarith
  have b3 : b0 3 = 0 := sub_self _
  obtain ⟨f0, m0, z0⟩ := pt ((S ×ˢ Finset.univ).image fun i : E (d + 1) × Fin 4 =>
      ((i.1 - p, b0 i.2 (i.1 - p)) : E (d + 1) × ℝ)) (S.image fun x => x - p)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact sub_ne_zero.2 (ob g (by omega) y hy)) (b0 0)
  have w1 := up sA w0 0 (f := f0) fun x hx j =>
    m0 _ (Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hx, Finset.mem_univ j⟩ :
      (x, j) ∈ S ×ˢ (Finset.univ : Finset (Fin 4))))
  obtain ⟨b1, eb⟩ : ∃ b1, b1 = Function.update b0 0 f0 := ⟨_, rfl⟩
  rw [← eb] at w1
  have b10 : b1 0 = f0 := by rw [eb, Function.update_self]
  have b13 : b1 3 = 0 := by rw [eb, Function.update_of_ne (by decide), b3]
  have z1 : ∀ x ∈ S, f0 (x - p) ≠ 0 := fun x hx =>
    z0 _ (Finset.mem_image_of_mem (fun x => x - p) hx)
  obtain ⟨f1, m1, y1⟩ := pq S p ((S ×ˢ Finset.univ).image fun i : E (d + 1) × Fin 4 =>
      ((i.1 - p, b1 i.2 (i.1 - p)) : E (d + 1) × ℝ)) g f0 (b1 1) z1
  have w2 := up sA w1 1 (f := f1) fun x hx j =>
    m1 _ (Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hx, Finset.mem_univ j⟩ :
      (x, j) ∈ S ×ˢ (Finset.univ : Finset (Fin 4))))
  obtain ⟨b, eb'⟩ : ∃ b, b = Function.update b1 1 f1 := ⟨_, rfl⟩
  rw [← eb'] at w2
  have b20 : b 0 = f0 := by rw [eb', Function.update_of_ne (by decide), b10]
  have b21 : b 1 = f1 := by rw [eb', Function.update_self]
  have b23 : b 3 = 0 := by rw [eb', Function.update_of_ne (by decide), b13]
  let L : E (d + 1) →ₗ[ℝ] E 3 := LinearMap.pi ![b 0, b 1, b 2]
  let c' : Fin 4 → E 3 →ₗ[ℝ] ℝ := ![pj 0, pj 1, pj 2, 0]
  have cL : ∀ i v, c' i (L v) = b i v := by
    intro i v
    fin_cases i
    · rfl
    · rfl
    · rfl
    · show (0 : ℝ) = b 3 v
      rw [b23]
      rfl
  have c0 : (pj 0 : E 3 →ₗ[ℝ] ℝ).comp L = f0 := by
    rw [← b20]
    rfl
  have y2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (pj 0 : E 3 →ₗ[ℝ] ℝ) (L (x - p)) * (pj 1 : E 3 →ₗ[ℝ] ℝ) (L (y - p)) ≠
      (pj 0 : E 3 →ₗ[ℝ] ℝ) (L (y - p)) * (pj 1 : E 3 →ₗ[ℝ] ℝ) (L (x - p)) := by
    intro x hx y hy n
    show b 0 (x - p) * b 1 (y - p) ≠ b 0 (y - p) * b 1 (x - p)
    rw [b20, b21]
    exact y1 x hx y hy n
  obtain ⟨i, G⟩ := gt (L := L) y2
  obtain ⟨σ, l⟩ := iv i
  have u := vr (φ := fun x => L (x - p)) (p := (0 : E 3)) i c fun X hX Y hY n => by
    obtain ⟨m, rfl⟩ := eA X hX
    obtain ⟨m', rfl⟩ := eA Y hY
    have n' : m ≠ m' := fun q => n (by rw [q])
    refine ⟨c' m - c' m', fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [sub_zero, LinearMap.sub_apply, cL, cL]
      linarith [w2 m m' n' x hx]
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [sub_zero, LinearMap.sub_apply, cL, cL]
      linarith [w2 m' m n'.symm x hx]
  have d1 : 0 < (Po S f0 p).card := by
    obtain ⟨x, hx⟩ := c.a _ (hA 0)
    have t := w2 0 3 (by decide) x hx
    rw [b20, b23] at t
    exact Finset.card_pos.2 ⟨x, po.2 ⟨sA 0 hx, t⟩⟩
  have d2 : 0 < (Nn S f0 p).card := by
    obtain ⟨x, hx⟩ := c.a _ (hA 3)
    have t := w2 3 0 (by decide) x hx
    rw [b20, b23] at t
    exact Finset.card_pos.2 ⟨x, ne.2 ⟨sA 3 hx, t⟩⟩
  have d3 : S.card ≤ (Nn S f0 p).card + (Po S f0 p).card := by
    have t := Finset.card_union_le (Nn S f0 p) (Po S f0 p)
    rw [np z1] at t
    exact t
  obtain ⟨m, n, m1', n1', mn, m2, n2⟩ : ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ n + m = 4 ∧
      m ≤ (Po S f0 p).card ∧ n ≤ (Nn S f0 p).card := by
    by_cases h : 3 ≤ (Po S f0 p).card
    · exact ⟨3, 1, by omega, by omega, by omega, h, d2⟩
    · exact ⟨(Po S f0 p).card, 4 - (Po S f0 p).card, d1, by omega, by omega, le_rfl, by omega⟩
  have z2 : ∀ x ∈ S, (pj 0 : E 3 →ₗ[ℝ] ℝ) (L (x - p)) ≠ 0 := by
    intro x hx
    show b 0 (x - p) ≠ 0
    rw [b20]
    exact z1 x hx
  obtain ⟨R, r1, r2, r3⟩ := gl (r := 2) (L := L) (c := pj 0) l z2 G m1' n1'
    (by rw [c0]; exact m2) (by rw [c0]; exact n2)
  rw [mn] at r1
  rw [c0] at r3
  have v : Rp (S.image fun x => L (x - p)) 4 0 (im (fun x => L (x - p)) P) R := by
    refine ⟨u.1, r1, u.2, r2, (a 4 (by norm_num) _ 0 ?_ G).preconnected _ _⟩
    rw [Finset.card_image_of_injOn fun x hx y hy e => i x hx y hy e]
    exact s
  have v' := lr (p := p) (iv_j l) (sq l) v
  rw [iv_i l, im_c l fun A => cf_s c] at v'
  exact ⟨_, v', f0, m, n, z1, m1', n1', mn, r3⟩

theorem c3 : ∀ a, 1 ≤ a → a < 4 → Cn d a := by
  intro a h h'
  interval_cases a
  · exact cn1
  · exact cn2
  · exact cn3

end

end PG.Ra

namespace PG

theorem p88 (a : P85) (b : P86) (c : P84) : P88 := by
  constructor
  · intro d k d3 k2 k3 S p ks g
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    exact Ra.uf c k2 ks g (fun a h h' => Ra.c3 a h (by omega)) fun P u v => Ra.x3 g ks k2 k3 u v
  · intro S p ks g
    refine Ra.uf (d := 3) c (by norm_num) ks g Ra.c3 fun P u v => ?_
    obtain ⟨Q, w, t⟩ := b S p P u v g
    have y := Ra.Gs.v w
    have h : ∃ R, Rp S 4 p Q R ∧ Ra.Gs S 4 p R := by
      rcases t with ⟨x, hx⟩ | ⟨A, hA, B, hB, C, hC, n1, n2, n3, f, f1, f2, f3⟩ | ⟨q, hq⟩
      · exact Ra.x1 g ks y.1 y.2 hx
      · exact Ra.x4 g ks y.1 y.2 hA hB hC n1 n2 n3 f1 f2 f3
      · exact Ra.s4 a g ks y.1 hq
    obtain ⟨R, z, z'⟩ := h
    exact ⟨R, w.t z, z'⟩

end PG
