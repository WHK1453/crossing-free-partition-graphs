import PartitionGraphs.Hy2

namespace PG.Hy

set_option linter.unusedSectionVars false

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

theorem sh {S : Finset V} {p x y z : V} (g : Gn S p) (a : Ad S p x y) (b : Ad S p x z) :
    Rp S (S.card - 1) p (Pt S x y) (Pt S x z) := by
  have ra := r_ad g a
  have rb := r_ad g b
  have ca := cf_r a.1 a.2.1 a.2.2.1 ra
  have cb := cf_r b.1 b.2.1 b.2.2.1 rb
  by_cases e : y = z
  · subst e
    exact rp_r ca ra
  · exact rp_m ca cb ra rb (mv a.2.1 b.2.1 a.2.2.1 b.2.2.1 e)

def Kk (S : Finset V) (p x y : V) : Prop :=
  ∃ u v, Ad S p x u ∧ Ad S p y v ∧ Rp S (S.card - 1) p (Pt S x u) (Pt S y v)

theorem kk {S : Finset V} {p : V} (g : Gn S p) : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Kk S p x y := by
  refine ch g (Kk S p) (fun x y a => ⟨y, x, a, a.s, ?_⟩) ?_
  · have r := r_ad g a
    rw [pt_s S y x]
    exact rp_r (cf_r a.1 a.2.1 a.2.2.1 r) r
  · rintro x - y - z - ⟨u, v, a, b, c⟩ ⟨u', v', a', b', c'⟩
    exact ⟨u, v', a, b', (c.t (sh g b a')).t c'⟩

theorem ka {S : Finset V} {p : V} (g : Gn S p) {x y u v : V} (a : Ad S p x u)
    (b : Ad S p y v) : Rp S (S.card - 1) p (Pt S x u) (Pt S y v) := by
  by_cases e : x = y
  · subst e
    exact sh g a b
  · obtain ⟨u', v', a', b', c⟩ := kk g x a.1 y b.1 e
    exact ((sh g a a').t c).t (sh g b' b)

theorem ne {S : Finset V} {p : V} (g : Gn S p) (s : 2 ≤ S.card) {x : V} (hx : x ∈ S) :
    ∃ u, Ad S p x u := by
  obtain ⟨y, hy, n⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) x
  obtain ⟨u, _, a, _⟩ := kk g x hx y hy n.symm
  exact ⟨u, a⟩

theorem c1 {S : Finset V} {p : V} (g : Gn S p) (s : 2 ≤ S.card) :
    (Gp S (S.card - 1) p).Connected := by
  have n : Nonempty {P : Vx S (S.card - 1) | Rd p P.1} := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
    obtain ⟨u, a⟩ := ne g s hx
    have r := r_ad g a
    exact ⟨⟨⟨_, cf_r a.1 a.2.1 a.2.2.1 r⟩, r⟩⟩
  refine ⟨fun P Q => ?_⟩
  obtain ⟨⟨P, c⟩, h⟩ := P
  obtain ⟨⟨Q, c'⟩, h'⟩ := Q
  obtain ⟨x, hx, u, hu, m, e⟩ := cl s c
  obtain ⟨y, hy, v, hv, m', e'⟩ := cl s c'
  subst e
  subst e'
  obtain ⟨_, _, _, _, w⟩ := ka g (ad_r hx hu m h) (ad_r hy hv m' h')
  exact w

theorem c2 {S : Finset V} {p : V} (g : Gn S p) (s : 2 ≤ S.card) :
    (Gr S (S.card - 1)).Connected := by
  have C := c1 g s
  let f : Gp S (S.card - 1) p →g Gr S (S.card - 1) :=
    { toFun := fun P => ⟨P.1, p, P.2⟩
      map_rel' := fun h => h }
  have k : ∀ P : {P : Vx S (S.card - 1) | ∃ p, Rd p P.1}, ∃ Q,
      (Gr S (S.card - 1)).Reachable P (f Q) := by
    rintro ⟨⟨P, c⟩, q, h⟩
    obtain ⟨x, hx, y, hy, n, e⟩ := cl s c
    subst e
    obtain ⟨u, a⟩ := ne g s hx
    have r := r_ad g a
    refine ⟨⟨⟨_, cf_r a.1 a.2.1 a.2.2.1 r⟩, r⟩, ?_⟩
    by_cases e : y = u
    · subst e
      exact SimpleGraph.Reachable.refl _
    · by_cases e' : Pt S x y = Pt S x u
      · have : (⟨⟨Pt S x y, c⟩, q, h⟩ : {P : Vx S (S.card - 1) | ∃ p, Rd p P.1}) =
            f ⟨⟨_, cf_r a.1 a.2.1 a.2.2.1 r⟩, r⟩ := Subtype.ext (Subtype.ext e')
        rw [this]
      · exact SimpleGraph.Adj.reachable
          (show (G S (S.card - 1)).Adj _ _ from ⟨e', mv hy a.2.1 n a.2.2.1 e⟩)
  obtain ⟨n⟩ := C.nonempty
  have : Nonempty {P : Vx S (S.card - 1) | ∃ p, Rd p P.1} := ⟨f n⟩
  refine ⟨fun P Q => ?_⟩
  obtain ⟨P', a⟩ := k P
  obtain ⟨Q', b⟩ := k Q
  exact (a.trans ((C.preconnected P' Q').map f)).trans b.symm

end A

theorem gx {d : ℕ} (h : 2 ≤ d) (S : Finset (Fin d → ℝ)) : ∃ p, Gn S p := by
  obtain ⟨e, he⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : S × S => Submodule.span ℝ {(i.2 : Fin d → ℝ) - i.1}) (fun i t => by
      have a := finrank_span_le_card (R := ℝ) ({(i.2 : Fin d → ℝ) - i.1} : Set (Fin d → ℝ))
      rw [Set.toFinset_singleton, Finset.card_singleton, t, finrank_top, Module.finrank_fin_fun] at a
      omega)
  have fn : (⋃ i : S × S, {t : ℝ | t • e ∈
      affineSpan ℝ ({(i.1 : Fin d → ℝ), (i.2 : Fin d → ℝ)} : Set (Fin d → ℝ))}).Finite := by
    refine Set.finite_iUnion fun i => Set.Subsingleton.finite fun t ht u hu => ?_
    obtain ⟨a, ea⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 ht
    obtain ⟨b, eb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hu
    rw [AffineMap.lineMap_apply_module] at ea eb
    by_contra n
    apply he i
    have w : (t - u) • e = (a - b) • ((i.2 : Fin d → ℝ) - i.1) := by
      rw [sub_smul, ← ea, ← eb]
      module
    have z : t - u ≠ 0 := sub_ne_zero.2 n
    refine Submodule.mem_span_singleton.2 ⟨(t - u)⁻¹ * (a - b), ?_⟩
    rw [mul_smul, ← w, smul_smul, inv_mul_cancel₀ z, one_smul]
  obtain ⟨t, ht⟩ := fn.exists_notMem
  refine ⟨t • e, fun x hx y hy _ q => ht ?_⟩
  exact Set.mem_iUnion.2 ⟨(⟨x, hx⟩, ⟨y, hy⟩), q⟩

end

end PG.Hy

theorem PG.p811a : PG.P811a := by
  intro d S h s
  obtain ⟨p, g⟩ := PG.Hy.gx h S
  exact ⟨fun q g' => PG.Hy.c1 g' (by omega), PG.Hy.c2 g (by omega)⟩

