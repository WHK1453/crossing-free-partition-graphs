import PartitionGraphs.Fa8

namespace PG

set_option linter.unusedSectionVars false

noncomputable section

namespace Fa

section A

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] [AddCommGroup W] [Module ℝ W]
variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {c : V → Fin 4}

theorem pcf (h : ∀ F, Ae (e F)) (o : Ok e S c) : Cf S 4 (Fb S c) := by
  obtain ⟨s, M, a, r⟩ := o
  obtain ⟨f1, f2, f3⟩ := fc s
  refine ⟨f3, fun A hA B hB n => ?_, f2, f1⟩
  obtain ⟨i, rfl⟩ := mfb.1 hA
  obtain ⟨j, rfl⟩ := mfb.1 hB
  have ij : i ≠ j := fun q => n (by rw [q])
  obtain ⟨u, v⟩ := cz2 r a ij
  exact (sp_i _ (h _) u v).dj

theorem prl (h : ∀ F, Ae (e F)) {n : ℕ} {c c' : V → Fin 4} (p : Pt e S n c c') :
    Rl S 4 n (Fb S c) (Fb S c') := by
  induction p with
  | z o => exact rl_r 0 (pcf h o)
  | @s n c c' x j o hx p ih =>
    by_cases q : j = c x
    · rw [q, Function.update_eq_self] at ih
      exact ih.w (Nat.le_succ n)
    · rw [Nat.add_comm]
      exact (rl_m (pcf h o) (pcf h p.a) (mv hx q)).t ih

theorem prp {p : V} (h : ∀ F, Ae (e F)) (g : ∀ c, Ok e S c → Rd p (Fb S c)) {n : ℕ}
    {c c' : V → Fin 4} (w : Pt e S n c c') : Rp S 4 p (Fb S c) (Fb S c') := by
  induction w with
  | z o => exact rp_r (pcf h o) (g _ o)
  | @s n c c' x j o hx w ih =>
    by_cases q : j = c x
    · rw [q, Function.update_eq_self] at ih
      exact ih
    · exact (rp_m (pcf h o) (pcf h w.a) (g _ o) (g _ w.a) (mv hx q)).t ih

theorem f1s (h : F1 S c) : ∃ x, {x} ∈ Fb S c := by
  obtain ⟨x, hx, g⟩ := h
  refine ⟨x, mfb.2 ⟨c x, ?_⟩⟩
  ext y
  rw [mce, Finset.mem_singleton]
  constructor
  · rintro ⟨u, v⟩
    exact g y u v
  · intro q
    rw [q]
    exact ⟨hx, rfl⟩

theorem gcp {P : Finset (Finset V)} (p : Cf S 4 P) (h : ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
    ∃ F : W, (∀ x ∈ A, 0 < e F x) ∧ ∀ x ∈ B, e F x < 0) : ∃ c, Fb S c = P ∧ Ok e S c := by
  obtain ⟨c, a, s⟩ := cp p.d (fun A hA B hB x u v => cf_q p hA hB u v) p.c p.a
  refine ⟨c, a, okm s fun i j n => ?_⟩
  have m : ∀ i, cz S c i ∈ P := fun i => by
    rw [← a]
    exact mfb.2 ⟨i, rfl⟩
  exact h _ (m i) _ (m j) (cz1 s n)

def ea : (Module.Dual ℝ V × ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun F x := F.1 x + F.2
  map_add' F G := by
    funext x
    show (F.1 + G.1) x + (F.2 + G.2) = F.1 x + F.2 + (G.1 x + G.2)
    rw [LinearMap.add_apply]
    ring
  map_smul' t F := by
    funext x
    show (t • F.1) x + t * F.2 = t * (F.1 x + F.2)
    rw [LinearMap.smul_apply, smul_eq_mul]
    ring

def eb (p : V) : Module.Dual ℝ V →ₗ[ℝ] (V → ℝ) where
  toFun f x := f (x - p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eax (F : Module.Dual ℝ V × ℝ) (x : V) : ea F x = F.1 x + F.2 := rfl

theorem ebx (p : V) (f : Module.Dual ℝ V) (x : V) : eb p f x = f (x - p) := rfl

theorem ea1 (F : Module.Dual ℝ V × ℝ) : Ae (ea F) := ⟨F.1, -F.2, fun x => by rw [eax]; ring⟩

theorem eb1 (p : V) (f : Module.Dual ℝ V) : Ae (eb p f) :=
  ⟨f, f p, fun x => by rw [ebx, map_sub]⟩

theorem ea2 (S : Finset V) : H1 (ea (V := V)) S := by
  intro x hx y hy n
  obtain ⟨f, h⟩ := fi S
  refine ⟨(f, -f y), fun q => n (h x hx y hy ?_), ?_⟩
  · rw [eax] at q
    exact eq_of_sub_eq_zero (by linarith)
  · rw [eax]
    ring

theorem eb2 {S : Finset V} {p : V} (g : Gn S p) : H1 (eb p) S := by
  intro x hx y hy n
  by_contra q
  push Not at q
  have k : ∀ f : Module.Dual ℝ V, f (y - p) = 0 → f (x - p) = 0 := fun f h => by
    by_contra z
    exact q f z h
  have m : x - p ∈ Submodule.span ℝ {y - p} := by
    by_contra z
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem z
    exact f1 (k f (f2 (Submodule.mem_span_singleton_self _)))
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 m
  apply g x hx y hy n
  have t1 : 1 - t ≠ 0 := by
    intro z
    have : t = 1 := by linarith
    rw [this, one_smul] at ht
    exact n (sub_left_injective ht).symm
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨-t / (1 - t), ?_⟩
  rw [AffineMap.lineMap_apply_module]
  apply smul_right_injective V t1
  show (1 - t) • ((1 - -t / (1 - t)) • x + (-t / (1 - t)) • y) = (1 - t) • p
  have a1 : (1 - t) * (1 - -t / (1 - t)) = 1 := by
    field_simp
    ring
  have a2 : (1 - t) * (-t / (1 - t)) = -t := mul_div_cancel₀ _ t1
  rw [smul_add, smul_smul, smul_smul, a1, a2]
  linear_combination (norm := module) (-1 : ℝ) • ht

end A

theorem sed {S : Finset (E 3)} {P : Finset (Finset (E 3))} (c : Cf S 4 P) {x : E 3}
    (h : {x} ∈ P) : Ed P := by
  have u := Finset.card_erase_of_mem h
  have v := c.d
  obtain ⟨B, hB, C, hC, n⟩ := Finset.one_lt_card.1 (show 1 < (P.erase {x}).card by omega)
  obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hB
  obtain ⟨c1, c2⟩ := Finset.mem_erase.1 hC
  obtain ⟨F, f1, f2, f3⟩ := sp_o (cf_p c b2 c2 n)
  obtain ⟨H, g1, g2, g3, _⟩ := ij S f1
  have hb : ∀ y ∈ B, 0 < H y := fun y hy => (g2 y (cf_s c b2 hy)).1 (f2 y hy)
  have hc : ∀ y ∈ C, H y < 0 := fun y hy => (g2 y (cf_s c c2 hy)).2 (f3 y hy)
  rcases lt_or_gt_of_ne (g3 x (cf_s c h (Finset.mem_singleton_self x))) with l | l
  · refine ⟨B, b2, {x}, h, C, c2, b1, n, c1.symm, sp_i H g1 hb fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with q | q
    · rw [Finset.mem_singleton.1 q]
      exact l
    · exact hc y q
  · refine ⟨C, c2, {x}, h, B, b2, c1, n.symm, b1.symm, (sp_i H g1 (fun y hy => ?_) hc).symm⟩
    rcases Finset.mem_union.1 hy with q | q
    · rw [Finset.mem_singleton.1 q]
      exact l
    · exact hb y q

end Fa

open Fa

theorem p33q : P33q := by
  intro S P p
  obtain ⟨c, rfl, o⟩ := gcp (e := ea) p fun A hA B hB n => by
    obtain ⟨F, ⟨f, r, h⟩, a, b⟩ := sp_o (cf_p p hA hB n)
    refine ⟨(f, -r), fun x hx => ?_, fun x hx => ?_⟩
    · have := a x hx
      rw [h] at this
      exact this
    · have := b x hx
      rw [h] at this
      exact this
  have d : Module.finrank ℝ (Module.Dual ℝ (E 3) × ℝ) = 4 := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq]
    simp
  obtain ⟨m, hm, c', w, f⟩ := w9 d (ea2 S) o
  have r := prl ea1 w
  have q := pcf ea1 w.b
  rcases f with f | f | f
  · obtain ⟨x, hx⟩ := f1s f
    exact ⟨_, r.w (by omega), sed q hx⟩
  · obtain ⟨i, j, k, n1, n2, n3, F, hF⟩ := f
    refine ⟨_, r.w (by omega), cz S c' i, mfb.2 ⟨i, rfl⟩, cz S c' j, mfb.2 ⟨j, rfl⟩, cz S c' k,
      mfb.2 ⟨k, rfl⟩, cz1 w.b.1 n1, cz1 w.b.1 n2, cz1 w.b.1 n3,
      sp_i _ (ea1 F) (fun x hx => ?_) fun x hx => ?_⟩
    · obtain ⟨u, v⟩ := mce.1 hx
      exact (hF x u).1 v
    · rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨u, v⟩ := mce.1 hx
        exact (hF x u).2.1 v
      · obtain ⟨u, v⟩ := mce.1 hx
        exact (hF x u).2.2 v
  · obtain ⟨g, hg⟩ := fi S
    obtain ⟨m', hm', c2, w', f'⟩ := rb (e := ea) (H := (g, 0)) (o := (0, 1))
      (fun x hx y hy q => hg x hx y hy (by simpa [eax] using q)) (fun x _ => by simp [eax])
      w.b.1 f
    obtain ⟨x, hx⟩ := f1s f'
    exact ⟨_, (r.t (prl ea1 w')).w (by omega), sed (pcf ea1 w'.b) hx⟩

theorem p33 : P33 := by
  intro S P p
  obtain ⟨Q, r, h⟩ := p33q S P p
  exact ⟨Q, r.b, h⟩

theorem p86 : P86 := by
  intro S p P a b g
  obtain ⟨c, rfl, o⟩ := gcp (e := eb p) a b
  have d : Module.finrank ℝ (Module.Dual ℝ (E 4)) = 4 := by
    rw [Subspace.dual_finrank_eq]
    simp
  obtain ⟨m, _, c', w, f⟩ := w9 d (eb2 g) o
  have r := prp (p := p) (eb1 p) (fun c o A hA B hB n => by
    obtain ⟨s, M, a, r⟩ := o
    obtain ⟨i, rfl⟩ := mfb.1 hA
    obtain ⟨j, rfl⟩ := mfb.1 hB
    exact ⟨M i j, cz2 r a fun q => n (by rw [q])⟩) w
  refine ⟨_, r, ?_⟩
  rcases f with f | f | f
  · exact Or.inl (f1s f)
  · obtain ⟨i, j, k, n1, n2, n3, F, hF⟩ := f
    refine Or.inr (Or.inl ⟨cz S c' i, mfb.2 ⟨i, rfl⟩, cz S c' j, mfb.2 ⟨j, rfl⟩, cz S c' k,
      mfb.2 ⟨k, rfl⟩, cz1 w.b.1 n1, cz1 w.b.1 n2, cz1 w.b.1 n3, F, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩)
    · obtain ⟨u, v⟩ := mce.1 hx
      exact (hF x u).1 v
    · obtain ⟨u, v⟩ := mce.1 hx
      exact (hF x u).2.1 v
    · obtain ⟨u, v⟩ := mce.1 hx
      exact (hF x u).2.2 v
  · obtain ⟨F, hF⟩ := f
    have inj : Function.Injective (cz S c') := fun i j q => by
      by_contra n
      exact cz1 w.b.1 n q
    refine Or.inr (Or.inr ⟨fun A => F (Function.invFun (cz S c') A), fun A hA B hB n x hx => ?_⟩)
    obtain ⟨i, rfl⟩ := mfb.1 hA
    obtain ⟨j, rfl⟩ := mfb.1 hB
    obtain ⟨u, v⟩ := mce.1 hx
    have := hF x u j (fun q => n (by rw [q, v]))
    rw [v] at this
    show F _ (x - p) < F _ (x - p)
    rw [Function.leftInverse_invFun inj i, Function.leftInverse_invFun inj j]
    exact this

end

end PG
