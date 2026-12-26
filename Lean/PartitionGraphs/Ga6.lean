import PartitionGraphs.Ga5

namespace PG.Ga

open scoped Topology

noncomputable section

theorem ic {d N k : ℕ} {y : Fin N → E d} (yi : Function.Injective y) (c : Fin N → Fin k)
    (pi : Function.Injective (pt y c)) :
    ((Finset.univ.image (pt y c)).filter fun A => A.card = 1).card =
      (Finset.univ.filter fun i => (Finset.univ.filter fun t => c t = i).card = 1).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ pi]
  simp only [pt, Finset.card_image_of_injective _ yi]

def Zr {d N k : ℕ} (c : Fin N → Fin k) (Y : Fin (N + 1) → E d) : Prop :=
  ∀ i j, i ≠ j → ∃ f : E d →ₗ[ℝ] ℝ, (∀ t, c t = i → 0 < f (Y t.succ - Y 0)) ∧
    ∀ t, c t = j → f (Y t.succ - Y 0) < 0

theorem zo {d N k : ℕ} {c : Fin N → Fin k} {X : Fin (N + 1) → E d} (h : Zr c X) :
    ∀ᶠ Y in 𝓝 X, Zr c Y := by
  unfold Zr
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases n : i = j
  · exact Filter.Eventually.of_forall fun _ q => absurd n q
  · obtain ⟨f, p, q⟩ := h i j n
    have ct : ∀ t : Fin N, Continuous fun Y : Fin (N + 1) → E d => f (Y t.succ - Y 0) :=
      fun t => f.continuous_of_finiteDimensional.comp
        ((continuous_apply t.succ).sub (continuous_apply 0))
    have a : ∀ᶠ Y in 𝓝 X, ∀ t, (c t = i → 0 < f (Y t.succ - Y 0)) ∧
        (c t = j → f (Y t.succ - Y 0) < 0) := by
      rw [Filter.eventually_all]
      intro t
      refine Filter.Eventually.and ?_ ?_
      · by_cases g : c t = i
        · filter_upwards [(isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const (ct t)).mem_nhds
            (show (0 : ℝ) < f (X t.succ - X 0) from p t g)] with Y b _
          exact b
        · exact Filter.Eventually.of_forall fun _ q => absurd q g
      · by_cases g : c t = j
        · filter_upwards [(isOpen_lt (ct t) continuous_const).mem_nhds (q t g)] with Y b _
          exact b
        · exact Filter.Eventually.of_forall fun _ q => absurd q g
    filter_upwards [a] with Y b _
    exact ⟨f, fun t => (b t).1, fun t => (b t).2⟩

theorem zc {d N k : ℕ} {c : Fin N → Fin k} {x : Fin N → E d} (h : Lz d N k x c) :
    ∃ p : E d, Zr c (Fin.cons p x : Fin (N + 1) → E d) := by
  obtain ⟨e, e0, w⟩ := h
  obtain ⟨m, hm⟩ := Function.ne_iff.1 e0
  let g : E d →ₗ[ℝ] ℝ := (e m)⁻¹ • LinearMap.proj m
  have ge : g e = 1 := inv_mul_cancel₀ hm
  choose! f r f0 p q using w
  have a : ∀ᶠ z : ℝ in 𝓝 0, ∀ i j t, i ≠ j →
      (c t = i → 0 < r i j - f i j (x t) - z * (r i j * g (x t))) ∧
      (c t = j → r i j - f i j (x t) - z * (r i j * g (x t)) < 0) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro t
    have ct : Continuous fun z : ℝ => r i j - f i j (x t) - z * (r i j * g (x t)) := by fun_prop
    by_cases n : i = j
    · exact Filter.Eventually.of_forall fun _ q => absurd n q
    · refine Filter.Eventually.mono (Filter.Eventually.and ?_ ?_) fun z b _ => b
      · by_cases g : c t = i
        · filter_upwards [(isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const ct).mem_nhds
            (show (0 : ℝ) < r i j - f i j (x t) - 0 * _ by
              have := p i j n t g
              rw [zero_mul]
              linarith)] with Y b _
          exact b
        · exact Filter.Eventually.of_forall fun _ q => absurd q g
      · by_cases g : c t = j
        · filter_upwards [(isOpen_lt ct continuous_const).mem_nhds
            (show r i j - f i j (x t) - 0 * _ < (0 : ℝ) by
              have := q i j n t g
              rw [zero_mul]
              linarith)] with Y b _
          exact b
        · exact Filter.Eventually.of_forall fun _ q => absurd q g
  obtain ⟨z, z1, z0⟩ := ((a.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have z0' : 0 < z := z0
  refine ⟨z⁻¹ • e, fun i j n => ⟨-((z * r i j) • g + f i j), ?_⟩⟩
  have ev : ∀ t, (-((z * r i j) • g + f i j)) ((Fin.cons (z⁻¹ • e) x : Fin (N + 1) → E d) t.succ -
      (Fin.cons (z⁻¹ • e) x : Fin (N + 1) → E d) 0) =
      r i j - f i j (x t) - z * (r i j * g (x t)) := by
    intro t
    rw [Fin.cons_succ, Fin.cons_zero, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_sub, map_sub, map_smul, map_smul, f0 i j n, ge]
    simp only [smul_eq_mul]
    field_simp
    ring
  refine ⟨fun t h => ?_, fun t h => ?_⟩
  · rw [ev]
    exact (z1 i j t n).1 h
  · rw [ev]
    exact (z1 i j t n).2 h

theorem gz {d N : ℕ} (d2 : 2 ≤ d) (q : Fin (N + 1) → E d)
    (qg : ∀ m ≤ d + 1, ∀ I : Fin m → Fin (N + 1), Function.Injective I →
      AffineIndependent ℝ (q ∘ I)) : Gn (Finset.univ.image (q ∘ Fin.succ)) (q 0) := by
  intro x hx y hy n
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hy
  have st : s ≠ t := fun h => n (by rw [h])
  have h := qg 3 (by omega) ![s.succ, t.succ, 0] (by
    intro a b g
    fin_cases a <;> fin_cases b <;>
      simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, st.symm])
  intro m
  refine h.notMem_affineSpan_sdiff 2 Set.univ (affineSpan_mono ℝ ?_ m)
  rintro z (hz | hz)
  · exact ⟨0, by simp, by rw [hz]; rfl⟩
  · exact ⟨1, by simp, by rw [hz]; rfl⟩

end

end PG.Ga

namespace PG

open Ga

theorem pg1 : Pg1 := by
  intro d n k N x c d1 k2 kn nN h
  obtain ⟨y, e, w, _, cs⟩ := du kn nN h
  obtain ⟨l, q, _, qz, _, qg, qi, pi, P, P1, iP⟩ :=
    cr d1 id Function.injective_id y w (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  have qi' : Function.Injective (q ∘ id) := qi
  obtain ⟨T, t1, t2, t3, t4⟩ := ts k2 (kn.trans_le nN) qi' e
  obtain ⟨Q, Q1, Q2⟩ := Ga.tw _ T t1 t3
  rw [t2] at Q1
  have n : P ≠ ⟨Q, Q1⟩ := by
    intro g
    apply t4
    rw [← P1, g]
    exact Q2
  refine ⟨Finset.univ.image (q ∘ id), ?_, gg id q qg, ?_, nc iP n, P, iP, ?_⟩
  · rw [Finset.card_image_of_injective _ qi', Finset.card_univ, Fintype.card_fin]
  · intro z hz t
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hz
    exact qz s t
  · rw [P1, ic qi' e pi, cs]

theorem pg2 (h : Psc) : Pg2 := by
  intro d n k N x c d2 k2 kn nN hw hl
  obtain ⟨y, e, w, lz, _⟩ := du kn nN hw
  obtain ⟨p0, z⟩ := zc (lz hl)
  obtain ⟨l, q, l0, _, zq, qg, qi, pi, P, P1, iP⟩ :=
    cr (by omega) Fin.succ (Fin.succ_injective N) (Fin.cons p0 y) w _ (zo z)
  have qi' : Function.Injective (q ∘ Fin.succ) := qi.comp (Fin.succ_injective N)
  obtain ⟨T, t1, t2, t3, t4⟩ := ts k2 (kn.trans_le nN) qi' e
  have g := gz d2 q qg
  have pS : q 0 ∉ Finset.univ.image (q ∘ Fin.succ) := by
    intro m
    obtain ⟨s, _, r⟩ := Finset.mem_image.1 m
    exact Fin.succ_ne_zero s (qi r)
  obtain ⟨Q, Q1, rQ, Q2⟩ := h d _ T (q 0) g pS t1 t3
  rw [t2] at Q1
  have n : P ≠ ⟨Q, Q1⟩ := by
    intro g
    apply t4
    rw [← P1, g]
    exact Q2
  have rP : Rd (q 0) P.1 := by
    rw [P1]
    intro A a B b ab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 a
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 b
    obtain ⟨f, u, v⟩ := zq i j fun r => ab (by rw [r])
    have ev : ∀ t : Fin N, f ((l • q) t.succ - (l • q) 0) = (l • f) (q t.succ - q 0) := by
      intro t
      rw [LinearMap.smul_apply, ← map_smul, smul_sub]
      rfl
    refine ⟨l • f, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨t, a, rfl⟩ := pt_m.1 hz
      have := u t a
      rw [ev] at this
      exact this
    · obtain ⟨t, a, rfl⟩ := pt_m.1 hz
      have := v t a
      rw [ev] at this
      exact this
  have j : ∀ w, ¬(G (Finset.univ.image (q ∘ Fin.succ)) k).Adj P w := iP
  have i1 : (Gp (Finset.univ.image (q ∘ Fin.succ)) k (q 0)).IsIsolated ⟨P, rP⟩ := by
    show ∀ w, ¬(Gp (Finset.univ.image (q ∘ Fin.succ)) k (q 0)).Adj ⟨P, rP⟩ w
    intro w a
    exact j w.1 a
  have i2 : (Gr (Finset.univ.image (q ∘ Fin.succ)) k).IsIsolated ⟨P, q 0, rP⟩ := by
    show ∀ w, ¬(Gr (Finset.univ.image (q ∘ Fin.succ)) k).Adj ⟨P, q 0, rP⟩ w
    intro w a
    exact j w.1 a
  refine ⟨Finset.univ.image (q ∘ Fin.succ), q 0, ?_, gg Fin.succ q qg, g,
    ⟨⟨_, i1⟩, nc i1 (Q := ⟨⟨Q, Q1⟩, rQ⟩) fun e => n (congrArg Subtype.val e)⟩, ⟨_, i2⟩,
    nc i2 (Q := ⟨⟨Q, Q1⟩, q 0, rQ⟩) fun e => n (congrArg Subtype.val e)⟩
  rw [Finset.card_image_of_injective _ qi', Finset.card_univ, Fintype.card_fin]

end PG
