import PartitionGraphs.Com

open Filter Topology

namespace PG.Gc

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {J : Type*} [Fintype J]

def Cn (a b : J → V) (v : V) : Prop :=
  ∃ g : J → ℝ, (∀ l, 0 < g l) ∧ ∑ l, g l = 1 ∧ ∑ l, g l • b l = 0 ∧ ∑ l, g l • a l = v

def Ns (a b : J → V) (v : V) : Prop :=
  ∃ h : J → ℝ, ∑ l, h l = 0 ∧ ∑ l, h l • a l = 0 ∧ ∑ l, h l • b l = v

def Ms (a b : J → V) (v : V) : Prop :=
  ∃ h : J → ℝ, ∑ l, h l = 0 ∧ ∑ l, h l • b l = 0 ∧ ∑ l, h l • a l = v

def Pe (a b : J → V) (e : ℝ) (l : J) : V := a l + e⁻¹ • b l

theorem ns0 (a b : J → V) : Ns a b 0 := ⟨0, by simp, by simp, by simp⟩

theorem ms0 (a b : J → V) : Ms a b 0 := ⟨0, by simp, by simp, by simp⟩

theorem pe (a b : J → V) (e : ℝ) (g : J → ℝ) :
    ∑ l, g l • Pe a b e l = ∑ l, g l • a l + e⁻¹ • ∑ l, g l • b l := by
  unfold Pe
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_add, smul_comm (g l) e⁻¹]

theorem s4 (a : J → V) (g h y z : J → ℝ) (p q r s : ℝ) :
    ∑ l, (p * g l + q * h l + r * y l + s * z l) • a l =
      p • ∑ l, g l • a l + q • ∑ l, h l • a l + r • ∑ l, y l • a l + s • ∑ l, z l • a l := by
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  module

theorem s4' (g h y z : J → ℝ) (p q r s : ℝ) :
    ∑ l, (p * g l + q * h l + r * y l + s * z l) =
      p * ∑ l, g l + q * ∑ l, h l + r * ∑ l, y l + s * ∑ l, z l := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

structure Ob {K : Type*} (Λ : K → Type) [∀ i, Fintype (Λ i)] (a b : ∀ i, Λ i → V)
    (i : K) (l : Λ i) (j c : K) : Prop where
  u : ∃ (r : ℝ) (p q n n' : V), 0 < r ∧ Cn (a j) (b j) p ∧ Cn (a c) (b c) q ∧
    Ns (a j) (b j) n ∧ Ns (a c) (b c) n' ∧ p + r • b i l + n = q + n'
  v : ∀ v, ∃ (r : ℝ) (n m n' m' : V), Ns (a j) (b j) n ∧ Ms (a j) (b j) m ∧
    Ns (a c) (b c) n' ∧ Ms (a c) (b c) m' ∧ v = r • b i l + n + m + n' + m'

theorem ev (g h y z B r : ℝ) (p : 0 < g) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < (1 - e * (r / (1 - e * B))) * g + e * h +
      e * (r / (1 - e * B)) * y + e * (r / (1 - e * B)) * e * z := by
  have n : (1 : ℝ) - 0 * B ≠ 0 := by simp
  have k0 : ContinuousAt (fun e : ℝ => 1 - e * B) 0 := by fun_prop
  have k1 : ContinuousAt (fun _ : ℝ => r) 0 := continuousAt_const
  have k : ContinuousAt (fun e : ℝ => r / (1 - e * B)) 0 := k1.div k0 n
  have c : ContinuousAt (fun e : ℝ => (1 - e * (r / (1 - e * B))) * g + e * h +
      e * (r / (1 - e * B)) * y + e * (r / (1 - e * B)) * e * z) 0 := by fun_prop
  have t := c.eventually (lt_mem_nhds (a := 0) (by simpa using p))
  exact t.filter_mono nhdsWithin_le_nhds

theorem ev' (g h y z B r : ℝ) (p : 0 < g) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < 1 * g + e * h +
      -(e * (r / (1 - e * B))) * y + -(e * (r / (1 - e * B)) * e) * z := by
  have n : (1 : ℝ) - 0 * B ≠ 0 := by simp
  have k0 : ContinuousAt (fun e : ℝ => 1 - e * B) 0 := by fun_prop
  have k1 : ContinuousAt (fun _ : ℝ => r) 0 := continuousAt_const
  have k : ContinuousAt (fun e : ℝ => r / (1 - e * B)) 0 := k1.div k0 n
  have c : ContinuousAt (fun e : ℝ => 1 * g + e * h +
      -(e * (r / (1 - e * B))) * y + -(e * (r / (1 - e * B)) * e) * z) 0 := by fun_prop
  have t := c.eventually (lt_mem_nhds (a := 0) (by simpa using p))
  exact t.filter_mono nhdsWithin_le_nhds

theorem ew (B : ℝ) : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < 1 - e * B := by
  have c : ContinuousAt (fun e : ℝ => 1 - e * B) 0 := by fun_prop
  have t := c.eventually (lt_mem_nhds (a := 0) (by simp))
  exact t.filter_mono nhdsWithin_le_nhds

variable {K : Type*} {Λ : K → Type} [∀ i, Fintype (Λ i)] {a b : ∀ i, Λ i → V}
  {i j c : K} {l : Λ i}

theorem ob_w (o : Ob Λ a b i l j c) : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ (t : ℝ) (g : Λ j → ℝ)
    (g' : Λ c → ℝ), 0 < t ∧ (∀ s, 0 < g s) ∧ (∀ s, 0 < g' s) ∧ t + ∑ s, g s = 1 ∧
    ∑ s, g' s = 1 ∧ t • Pe (a i) (b i) e l + ∑ s, g s • Pe (a j) (b j) e s =
      ∑ s, g' s • Pe (a c) (b c) e s := by
  obtain ⟨r, p, q, n, n', r0, ⟨g, g0, g1, g2, g3⟩, ⟨g', g0', g1', g2', g3'⟩,
    ⟨h, h1, h2, h3⟩, ⟨h', h1', h2', h3'⟩, E⟩ := o.u
  obtain ⟨B, m, w, m', w', ⟨H, H1, H2, H3⟩, ⟨Y, Y1, Y2, Y3⟩, ⟨H', H1', H2', H3'⟩,
    ⟨Y', Y1', Y2', Y3'⟩, F⟩ := o.v (p - a i l)
  have u := eventually_all.2 fun s => ev (g s) (h s) (Y s) (H s) B r (g0 s)
  have u' := eventually_all.2 fun s => ev' (g' s) (h' s) (Y' s) (H' s) B r (g0' s)
  filter_upwards [u, u', ew B, self_mem_nhdsWithin] with e v v' k (e0 : 0 < e)
  set L := r / (1 - e * B) with hL
  have L1 : L - r - e * L * B = 0 := by rw [hL]; field_simp; ring
  have L0 : 0 < L := div_pos r0 k
  clear_value L
  refine ⟨e * L, _, _, mul_pos e0 L0, v, v', ?_, ?_, ?_⟩
  · rw [s4', g1, h1, Y1, H1]; ring
  · rw [s4', g1', h1', Y1', H1']; ring
  · rw [pe, pe, s4, s4, s4, s4, g2, g3, h2, h3, Y2, Y3, H2, H3, g2', g3', h2', h3', Y2', Y3',
      H2', H3']
    have E' : q = p + r • b i l + n - n' := by rw [E]; abel
    have F' : a i l = p - (B • b i l + m + w + m' + w') := by rw [← F]; abel
    rw [← sub_eq_zero]
    unfold Pe
    rw [E', F']
    have U := congrArg (fun t : ℝ => t • b i l) L1
    simp only [zero_smul] at U
    refine Eq.trans ?_ U
    match_scalars <;> field_simp <;> ring

theorem ob_s (o : Ob Λ a b i l j c) {e : ℝ} (e0 : 0 < e) (S : AffineSubspace ℝ V)
    (k : Pe (a i) (b i) e l ∈ S) (k1 : ∀ s, Pe (a j) (b j) e s ∈ S)
    (k2 : ∀ s, Pe (a c) (b c) e s ∈ S) : S = ⊤ := by
  have w : ∀ (d : K), (∀ s, Pe (a d) (b d) e s ∈ S) → ∀ h : Λ d → ℝ, ∑ s, h s = 0 →
      ∑ s, h s • Pe (a d) (b d) e s ∈ S.direction := by
    intro d kd h hs
    have t : ∑ s, h s • Pe (a d) (b d) e s =
        ∑ s, h s • (Pe (a d) (b d) e s - Pe (a i) (b i) e l) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, zero_smul, sub_zero]
    rw [t]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (AffineSubspace.vsub_mem_direction (kd s) k)
  have wn : ∀ d, (∀ s, Pe (a d) (b d) e s ∈ S) → ∀ v, Ns (a d) (b d) v → v ∈ S.direction := by
    rintro d kd v ⟨h, h1, h2, h3⟩
    have t := w d kd h h1
    rw [pe, h2, h3, zero_add] at t
    have t' := Submodule.smul_mem _ e t
    rwa [smul_smul, mul_inv_cancel₀ e0.ne', one_smul] at t'
  have wm : ∀ d, (∀ s, Pe (a d) (b d) e s ∈ S) → ∀ v, Ms (a d) (b d) v → v ∈ S.direction := by
    rintro d kd v ⟨h, h1, h2, h3⟩
    have t := w d kd h h1
    rwa [pe, h2, h3, smul_zero, add_zero] at t
  have wc : ∀ d, (∀ s, Pe (a d) (b d) e s ∈ S) → ∀ v, Cn (a d) (b d) v →
      v - Pe (a i) (b i) e l ∈ S.direction := by
    rintro d kd v ⟨h, _, h1, h2, h3⟩
    have t : v - Pe (a i) (b i) e l =
        ∑ s, h s • (Pe (a d) (b d) e s - Pe (a i) (b i) e l) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
      rw [pe, h2, h3, smul_zero, add_zero]
    rw [t]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (AffineSubspace.vsub_mem_direction (kd s) k)
  obtain ⟨r, p, q, n, n', r0, hp, hq, hn, hn', E⟩ := o.u
  have bt : b i l ∈ S.direction := by
    have t : b i l = r⁻¹ • ((q - Pe (a i) (b i) e l) - (p - Pe (a i) (b i) e l) + n' - n) := by
      have E' : r • b i l = q + n' - p - n := by rw [← E]; abel
      have E2 : (q - Pe (a i) (b i) e l) - (p - Pe (a i) (b i) e l) + n' - n =
        q + n' - p - n := by abel
      rw [E2, ← E', smul_smul, inv_mul_cancel₀ r0.ne', one_smul]
    rw [t]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (wc c k2 _ hq) (wc j k1 _ hp)) (wn c k2 _ hn')) (wn j k1 _ hn))
  have D : S.direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨B, n, m, n', m', x1, x2, x3, x4, x5⟩ := o.v v
    rw [x5]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ bt) (wn j k1 _ x1)) (wm j k1 _ x2)) (wn c k2 _ x3)) (wm c k2 _ x4)
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_, k⟩).1 D

end A

end

end PG.Gc
