import PartitionGraphs.Com

namespace PG.Hy

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem lf {m : ℕ} {v : Fin m → V} (h : LinearIndependent ℝ v) (c : Fin m → ℝ) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ i, f (v i) = c i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℝ v)
    (LinearMap.ker_eq_bot.2 h.fintypeLinearCombination_injective)
  refine ⟨(Fintype.linearCombination ℝ c).comp g, fun i => ?_⟩
  have e := LinearMap.congr_fun hg (Pi.single i 1)
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at e
  rw [LinearMap.comp_apply, e]
  simp [Fintype.linearCombination_apply, Pi.single_apply]

theorem fk {a b : V} (h : LinearIndependent ℝ ![a, b]) (c : V) :
    (∃ f : V →ₗ[ℝ] ℝ, 0 < f a ∧ 0 < f b ∧ f c < 0) ∨
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ c = s • a + t • b := by
  by_cases m : c ∈ Submodule.span ℝ (Set.range ![a, b])
  · have m' : c ∈ Submodule.span ℝ ({a, b} : Set V) := by
      rw [Set.pair_comm]
      simpa using m
    obtain ⟨s, t, e⟩ := Submodule.mem_span_pair.1 m'
    by_cases n : 0 ≤ s ∧ 0 ≤ t
    · exact Or.inr ⟨s, t, n.1, n.2, e.symm⟩
    · left
      have k : ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ s * u + t * v < 0 := by
        rcases lt_or_ge s 0 with q | q
        · refine ⟨(|t| + 1) / (-s), 1, div_pos (by positivity) (by linarith), one_pos, ?_⟩
          have w : s * ((|t| + 1) / (-s)) = -(|t| + 1) := by
            have : s ≠ 0 := q.ne
            field_simp
          rw [w]
          linarith [le_abs_self t]
        · have q' : t < 0 := lt_of_not_ge fun r => n ⟨q, r⟩
          refine ⟨1, (|s| + 1) / (-t), one_pos, div_pos (by positivity) (by linarith), ?_⟩
          have w : t * ((|s| + 1) / (-t)) = -(|s| + 1) := by
            have : t ≠ 0 := q'.ne
            field_simp
          rw [w]
          linarith [le_abs_self s]
      obtain ⟨u, v, hu, hv, l⟩ := k
      obtain ⟨f, hf⟩ := lf h ![u, v]
      have f0 : f a = u := hf 0
      have f1 : f b = v := hf 1
      refine ⟨f, by rw [f0]; exact hu, by rw [f1]; exact hv, ?_⟩
      rw [← e, map_add, map_smul, map_smul, f0, f1]
      exact l
  · left
    have h3 : LinearIndependent ℝ ![c, a, b] := linearIndependent_finCons.2 ⟨h, m⟩
    obtain ⟨f, hf⟩ := lf h3 ![-1, 1, 1]
    have f0 : f c = -1 := hf 0
    have f1 : f a = 1 := hf 1
    have f2 : f b = 1 := hf 2
    exact ⟨f, by rw [f1]; norm_num, by rw [f2]; norm_num, by rw [f0]; norm_num⟩

theorem gi {S : Finset V} {p : V} (g : Gn S p) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (n : x ≠ y) : LinearIndependent ℝ ![x - p, y - p] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have z : s + t = 0 := by
    by_contra q
    apply g x hx y hy n
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨t / (s + t), ?_⟩
    apply smul_right_injective V q
    show (s + t) • _ = (s + t) • p
    have w : (s + t) * (t / (s + t)) = t := by field_simp
    have w' : (s + t) * (1 - t / (s + t)) = s := by rw [mul_sub, w]; ring
    rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul, w, w']
    have r : s • x + t • y - (s + t) • p = 0 := by rw [← e]; module
    exact sub_eq_zero.1 r
  have t' : t = -s := by linarith
  rw [t'] at e
  have r : s • (x - y) = 0 := by rw [← e]; module
  rcases smul_eq_zero.1 r with r | r
  · exact ⟨r, by rw [t', r, neg_zero]⟩
  · exact absurd (sub_eq_zero.1 r) n

def Ad (S : Finset V) (p x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ∀ z ∈ S, z ≠ x → z ≠ y →
    ∃ f : V →ₗ[ℝ] ℝ, 0 < f (x - p) ∧ 0 < f (y - p) ∧ f (z - p) < 0

theorem Ad.s {S : Finset V} {p x y : V} (h : Ad S p x y) : Ad S p y x := by
  obtain ⟨a, b, c, e⟩ := h
  refine ⟨b, a, c.symm, fun z hz n m => ?_⟩
  obtain ⟨f, u, v, w⟩ := e z hz m n
  exact ⟨f, v, u, w⟩

def Cn (p x y z : V) : Prop := ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z - p = s • (x - p) + t • (y - p)

theorem cn_l {S : Finset V} {p : V} (g : Gn S p) {x y z : V} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (n : ¬∃ f : V →ₗ[ℝ] ℝ, 0 < f (x - p) ∧ 0 < f (y - p) ∧ f (z - p) < 0) : Cn p x y z := by
  rcases fk (gi g hx hy xy) (z - p) with h | ⟨s, t, hs, ht, e⟩
  · exact absurd h n
  · refine ⟨s, t, lt_of_le_of_ne hs fun q => ?_, lt_of_le_of_ne ht fun q => ?_, e⟩
    · rw [← q, zero_smul, zero_add] at e
      have := (LinearIndependent.pair_iff.1 (gi g hz hy zy) 1 (-t) (by rw [e]; module)).1
      exact one_ne_zero this
    · rw [← q, zero_smul, add_zero] at e
      have := (LinearIndependent.pair_iff.1 (gi g hz hx zx) 1 (-s) (by rw [e]; module)).1
      exact one_ne_zero this

theorem Cn.s {p x y z : V} (h : Cn p x y z) : Cn p y x z := by
  obtain ⟨s, t, a, b, e⟩ := h
  exact ⟨t, s, b, a, by rw [e, add_comm]⟩

theorem Cn.t {p x y z w : V} (h : Cn p x y z) (h' : Cn p x z w) : Cn p x y w := by
  obtain ⟨s, t, a, b, e⟩ := h
  obtain ⟨u, v, c, k, e'⟩ := h'
  exact ⟨u + v * s, v * t, by positivity, by positivity, by rw [e', e]; module⟩

theorem cn_n {S : Finset V} {p : V} (g : Gn S p) {x z : V} (hx : x ∈ S) (hz : z ∈ S)
    (n : x ≠ z) : ¬Cn p x z z := by
  rintro ⟨s, t, a, _, e⟩
  have := (LinearIndependent.pair_iff.1 (gi g hx hz n) s (t - 1)
    (by rw [sub_smul, one_smul, ← add_sub_assoc, ← e, sub_self])).1
  exact a.ne' this

theorem ch {S : Finset V} {p : V} (g : Gn S p) (K : V → V → Prop)
    (h1 : ∀ x y, Ad S p x y → K x y)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, K x z → K z y → K x y) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K x y := by
  classical
  have a : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (S.filter fun z => Cn p x y z).card ≤ n →
      K x y := by
    intro n
    induction n with
    | zero =>
      intro x hx y hy xy c
      refine h1 x y ⟨hx, hy, xy, fun z hz zx zy => ?_⟩
      by_contra q
      have m : z ∈ S.filter fun z => Cn p x y z :=
        Finset.mem_filter.2 ⟨hz, cn_l g hx hy hz xy zx zy q⟩
      have := Finset.card_pos.2 ⟨z, m⟩
      omega
    | succ n ih =>
      intro x hx y hy xy c
      by_cases A : Ad S p x y
      · exact h1 x y A
      · have q : ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧
            ¬∃ f : V →ₗ[ℝ] ℝ, 0 < f (x - p) ∧ 0 < f (y - p) ∧ f (z - p) < 0 := by
          by_contra q
          push Not at q
          refine A ⟨hx, hy, xy, fun z hz zx zy => ?_⟩
          exact q z hz zx zy
        obtain ⟨z, hz, zx, zy, q⟩ := q
        have k := cn_l g hx hy hz xy zx zy q
        have m : z ∈ S.filter fun z => Cn p x y z := Finset.mem_filter.2 ⟨hz, k⟩
        refine h2 x hx y hy z hz (ih x hx z hz zx.symm ?_) (ih z hz y hy zy ?_)
        · have l : (S.filter fun w => Cn p x z w).card < (S.filter fun w => Cn p x y w).card := by
            apply Finset.card_lt_card
            refine (Finset.ssubset_iff_of_subset fun w hw => ?_).2 ⟨z, m, fun r => ?_⟩
            · have := Finset.mem_filter.1 hw
              exact Finset.mem_filter.2 ⟨this.1, k.t this.2⟩
            · exact cn_n g hx hz zx.symm (Finset.mem_filter.1 r).2
          omega
        · have l : (S.filter fun w => Cn p z y w).card < (S.filter fun w => Cn p x y w).card := by
            apply Finset.card_lt_card
            refine (Finset.ssubset_iff_of_subset fun w hw => ?_).2 ⟨z, m, fun r => ?_⟩
            · have := Finset.mem_filter.1 hw
              exact Finset.mem_filter.2 ⟨this.1, (k.s.t this.2.s).s⟩
            · exact cn_n g hy hz zy.symm (Finset.mem_filter.1 r).2.s
          omega
  exact fun x hx y hy n => a _ x hx y hy n le_rfl

end

end PG.Hy
