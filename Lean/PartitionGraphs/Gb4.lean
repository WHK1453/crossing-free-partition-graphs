import PartitionGraphs.Gb2

namespace PG.Gb

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Type*} [AddCommGroup W] [Module ℝ W]
  {ι : Type*} [Fintype ι] {k : ℕ}

abbrev Z (k : ℕ) := {q : Fin k × Fin k // q.1 < q.2}

open Classical in
def rr (c o : ι → Fin k) (z : Z k → ι) (t : ι) : ℝ :=
  if ∃ l : c t < o t, z ⟨(c t, o t), l⟩ = t then 1 else 0

def cc (c : ι → Fin k) (z : Z k → ι) : ι ⊕ Z k → Fin k := Sum.elim c fun q => c (z q)

def pp (p : ι → V) (c o : ι → Fin k) (z : Z k → ι) (σ : V →ₗ[ℝ] W) (e : W) : ι ⊕ Z k → W :=
  Sum.elim (fun t => σ (p t) - rr c o z t • e) fun q => σ (p (z q)) + e

def uu (c o : ι → Fin k) (z : Z k → ι) (u y : ι → ℝ) : ι ⊕ Z k → ℝ :=
  Sum.elim (fun t => u t - rr c o z t * y t) fun q => y (z q)

variable {c o : ι → Fin k} {z : Z k → ι}

omit [Fintype ι] in
theorem r01 (t : ι) : rr c o z t = 0 ∨ rr c o z t = 1 := by
  unfold rr
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sT {M : Type*} [AddCommMonoid M] (hz : ∀ q, c (z q) = q.1.1 ∧ o (z q) = q.1.2)
    (i j : Fin k) (F : ι ⊕ Z k → M) : ∑ t ∈ T (cc c z) (cc o z) i j, F t =
      ∑ t ∈ T c o i j, F (Sum.inl t) + if l : i < j then F (Sum.inr ⟨(i, j), l⟩) else 0 := by
  unfold T
  rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
  congr 1
  simp only [cc, Sum.elim_inr, hz]
  split_ifs with l
  · rw [Finset.sum_eq_single (⟨(i, j), l⟩ : Z k)]
    · simp
    · intro b _ hb
      refine ite_eq_right fun e => hb (Subtype.ext (Prod.ext e.1 e.2))
    · simp
  · refine Finset.sum_eq_zero fun b _ => ite_eq_right fun e => l ?_
    have := b.2
    rwa [e.1, e.2] at this

theorem sr {M : Type*} [AddCommGroup M] [Module ℝ M]
    (hz : ∀ q, c (z q) = q.1.1 ∧ o (z q) = q.1.2)
    (i j : Fin k) (F : ι → M) : ∑ t ∈ T c o i j, rr c o z t • F t =
      if l : i < j then F (z ⟨(i, j), l⟩) else 0 := by
  classical
  split_ifs with l
  · rw [Finset.sum_eq_single (z ⟨(i, j), l⟩)]
    · have h := hz ⟨(i, j), l⟩
      have : rr c o z (z ⟨(i, j), l⟩) = 1 := by
        unfold rr
        refine ite_eq_left ?_
        refine ⟨by rw [h.1, h.2]; exact l, ?_⟩
        congr 1
        exact Subtype.ext (Prod.ext h.1 h.2)
      rw [this, one_smul]
    · intro b hb hn
      have h := mT.1 hb
      have : rr c o z b = 0 := by
        unfold rr
        refine ite_eq_right ?_
        rintro ⟨y, e⟩
        apply hn
        rw [← e]
        congr 1
        exact Subtype.ext (Prod.ext h.1 h.2)
      rw [this, zero_smul]
    · intro h
      exact absurd (mT.2 (hz ⟨(i, j), l⟩)) h
  · refine Finset.sum_eq_zero fun b hb => ?_
    have h := mT.1 hb
    have : rr c o z b = 0 := by
      unfold rr
      refine ite_eq_right ?_
      rintro ⟨y, -⟩
      rw [h.1, h.2] at y
      exact l y
    rw [this, zero_smul]

theorem s1 (hz : ∀ q, c (z q) = q.1.1 ∧ o (z q) = q.1.2) (i j : Fin k) (u y : ι → ℝ) :
    ∑ t ∈ T (cc c z) (cc o z) i j, uu c o z u y t = ∑ t ∈ T c o i j, u t := by
  rw [sT hz]
  simp only [uu, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib]
  have := sr hz i j y
  simp only [smul_eq_mul] at this
  rw [this]
  ring

theorem s2 (hz : ∀ q, c (z q) = q.1.1 ∧ o (z q) = q.1.2) (i j : Fin k) (u y : ι → ℝ)
    (p : ι → V) (σ : V →ₗ[ℝ] W) (e : W) :
    ∑ t ∈ T (cc c z) (cc o z) i j, uu c o z u y t • pp p c o z σ e t =
      σ (∑ t ∈ T c o i j, u t • p t) +
        if l : i < j then (2 * y (z ⟨(i, j), l⟩) - u (z ⟨(i, j), l⟩)) • e else 0 := by
  rw [sT hz]
  simp only [uu, pp, Sum.elim_inl, Sum.elim_inr]
  have a : ∀ t ∈ T c o i j, (u t - rr c o z t * y t) • (σ (p t) - rr c o z t • e) =
      σ (u t • p t) + rr c o z t • (-(y t • σ (p t)) - (u t - y t) • e) := by
    intro t _
    rw [map_smul]
    rcases r01 (c := c) (o := o) (z := z) t with r | r
    · rw [r]
      module
    · rw [r]
      module
  rw [Finset.sum_congr rfl a, Finset.sum_add_distrib, sr hz, ← map_sum]
  split_ifs with l
  · module
  · abel

theorem st {p : ι → V} {c o w : ι → Fin k} {f : Fin k → Fin k → V →ₗ[ℝ] ℝ}
    {g : Fin k → Fin k → ℝ} {a : ι → ℝ} (h : Ct p c o w f g a) (π : W →ₗ[ℝ] V) (σ : V →ₗ[ℝ] W)
    (e : W) (πσ : ∀ x, π (σ x) = x) (πe : π e = 0) (hy : ∀ y, ∃ s : ℝ, y = σ (π y) + s • e) :
    ∃ (p' : ι ⊕ Z k → W) (c' o' w' : ι ⊕ Z k → Fin k) (a' : ι ⊕ Z k → ℝ),
      Ct p' c' o' w' (fun i j => f i j ∘ₗ π) g a' := by
  have hz : ∀ q : Z k, ∃ t, c t = q.1.1 ∧ o t = q.1.2 := by
    intro q
    have n : (T c o q.1.1 q.1.2).Nonempty := by
      by_contra n
      rw [Finset.not_nonempty_iff_eq_empty] at n
      have := h.a1 _ _ q.2.ne
      rw [n, Finset.sum_empty] at this
      exact zero_ne_one this
    obtain ⟨t, ht⟩ := n
    exact ⟨t, mT.1 ht⟩
  choose z hz using hz
  have πp : ∀ t, π (pp p c o z σ e t) = p (Sum.elim id z t) := by
    intro t
    rcases t with t | t
    · simp [pp, πσ, πe]
    · simp [pp, πσ, πe]
  have hc : ∀ (v : ι → Fin k) t, cc v z t = v (Sum.elim id z t) := by
    intro v t
    rcases t with t | t <;> rfl
  refine ⟨pp p c o z σ e, cc c z, cc o z, cc w z, uu c o z a fun t => a t / 2,
    ?_, ?_, ?_, ?_, h.ga, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hc, hc]
    exact h.co _
  · intro t
    rw [hc, hc]
    exact h.wc _
  · intro t
    rw [hc, hc]
    exact h.wo _
  · intro i j
    show f j i ∘ₗ π = -(f i j ∘ₗ π)
    rw [h.fa i j, LinearMap.neg_comp]
  · intro t
    show f _ _ (π _) + _ = 0
    rw [hc, hc, πp]
    exact h.z _
  · intro t j
    show _ → _ → 0 < f _ _ (π _) + _
    rw [hc, hc, πp]
    exact h.s _ j
  · intro t
    show 0 < f _ _ (π _) + _
    rw [hc, hc, πp]
    exact h.s' _
  · intro t
    rcases t with t | t
    · show 0 < a t - rr c o z t * (a t / 2)
      have := h.a0 t
      rcases r01 (c := c) (o := o) (z := z) t with r | r
      · rw [r]
        linarith
      · rw [r]
        linarith
    · have := h.a0 (z t)
      show 0 < a (z t) / 2
      linarith
  · intro i j q
    rw [s1 hz]
    exact h.a1 i j q
  · intro i j q
    rw [s2 hz, s2 hz, h.e i j q]
    congr 1
    have : ∀ x : ℝ, (2 * (x / 2) - x) • e = 0 := by
      intro x
      rw [show 2 * (x / 2) - x = 0 by ring, zero_smul]
    simp only [this]
    simp
  · intro i j q
    obtain ⟨n, hn⟩ := h.n i j q
    exact ⟨σ n, by
      show f i j (π (σ n)) = 1
      rw [πσ, hn]⟩
  · intro i j q x s hx
    obtain ⟨r, hr⟩ := hy x
    obtain ⟨u, u1, u2⟩ := h.u i j q (π x) s hx
    refine ⟨uu c o z u fun t => (u t + r) / 2, ?_, ?_⟩
    · rw [s1 hz, s1 hz]
      exact u1
    · rw [s2 hz, s2 hz]
      have : ∀ x : ℝ, 2 * ((x + r) / 2) - x = r := fun x => by ring
      simp only [this]
      conv_rhs => rw [hr, ← u2, map_add]
      rcases lt_or_gt_of_ne q with l | l
      · rw [dite_eq_left l, dite_eq_right (not_lt.2 l.le)]
        abel
      · rw [dite_eq_left l, dite_eq_right (not_lt.2 l.le)]
        abel

def Cd (d k N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → E d) (c o w : ι → Fin k)
    (f : Fin k → Fin k → E d →ₗ[ℝ] ℝ) (g : Fin k → Fin k → ℝ) (a : ι → ℝ),
    Fintype.card ι = N ∧ Ct p c o w f g a

def Ce (d k N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → E d) (c o w : ι → Fin k)
    (f : Fin k → Fin k → E d →ₗ[ℝ] ℝ) (g : Fin k → Fin k → ℝ) (a : ι → ℝ),
    Fintype.card ι = N ∧ Ct p c o w f g a ∧ ∃ e : E d, e ≠ 0 ∧ ∀ i j, f i j e = 0

theorem Ce.d {d k N : ℕ} (h : Ce d k N) : Cd d k N := by
  obtain ⟨ι, i, p, c, o, w, f, g, a, n, q, _⟩ := h
  exact ⟨ι, i, p, c, o, w, f, g, a, n, q⟩

theorem up {d k N : ℕ} (h : Cd d k N) : Ce (d + 1) k (N + Fintype.card (Z k)) := by
  obtain ⟨ι, i, p, c, o, w, f, g, a, n, q⟩ := h
  let π : E (d + 1) →ₗ[ℝ] E d := LinearMap.funLeft ℝ ℝ Fin.castSucc
  let σ : E d →ₗ[ℝ] E (d + 1) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ℝ) x 0
      map_add' := by
        intro x y
        funext t
        refine Fin.lastCases ?_ (fun t => ?_) t
        · simp
        · simp
      map_smul' := by
        intro s x
        funext t
        refine Fin.lastCases ?_ (fun t => ?_) t
        · simp
        · simp }
  let e : E (d + 1) := Pi.single (Fin.last d) 1
  have πe : π e = 0 := by
    funext t
    show e (Fin.castSucc t) = 0
    simp [e]
  obtain ⟨p', c', o', w', a', h'⟩ := st q π σ e (by
      intro x
      funext t
      show Fin.snoc (α := fun _ => ℝ) x 0 (Fin.castSucc t) = x t
      simp) πe (by
      intro y
      refine ⟨y (Fin.last d), ?_⟩
      funext t
      show y t = Fin.snoc (α := fun _ => ℝ) (π y) 0 t + y (Fin.last d) * e t
      refine Fin.lastCases ?_ (fun t => ?_) t
      · simp [e]
      · simp only [Fin.snoc_castSucc, e, π]
        simp [LinearMap.funLeft_apply])
  refine ⟨ι ⊕ Z k, inferInstance, p', c', o', w', _, g, a', ?_, h', e, ?_, ?_⟩
  · rw [Fintype.card_sum, n]
  · intro h
    have := congrFun h (Fin.last d)
    simp [e] at this
  · intro i j
    show f i j (π e) = 0
    rw [πe, map_zero]

end A

end

end PG.Gb
