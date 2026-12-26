import PartitionGraphs.Rc2

open Topology Filter

namespace PG.Rc

noncomputable section

variable {d : ℕ}

theorem ev {B : ℝ → Prop} (h : ∀ a b, B a → B b → a = b) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬B t := by
  by_cases q : ∃ b, B b
  · obtain ⟨b, hb⟩ := q
    have t : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ b := by
      by_cases e : b = 0
      · rw [e]
        exact self_mem_nhdsWithin
      · exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds (Ne.symm e))
    filter_upwards [t] with t n k
    exact n (h t b k hb)
  · exact Eventually.of_forall fun t k => q ⟨t, k⟩

theorem kv (h : 2 ≤ d) (f : E d →ₗ[ℝ] ℝ) : ∃ v : E d, v ≠ 0 ∧ f v = 0 := by
  have n : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_self, Module.finrank_fin_fun]
    omega)
  obtain ⟨v, a, b⟩ := (Submodule.ne_bot_iff _).1 n
  exact ⟨v, b, a⟩

theorem tc (x v : E d) : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
  have c : Continuous fun t : ℝ => x + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have t := c.tendsto 0
  simp only [zero_smul, add_zero] at t
  exact t.mono_left nhdsWithin_le_nhds

theorem fg (h : 2 ≤ d) (S : Finset (E d)) (c : E d) : ∃ᶠ p in 𝓝 c, Gn S p := by
  obtain ⟨f, i⟩ := fi S
  obtain ⟨v, v0, fv⟩ := kv h f
  refine (tc c v).frequently (Eventually.frequently ?_)
  refine (Finset.eventually_all S).2 fun x hx => (Finset.eventually_all S).2 fun y hy => ?_
  by_cases n : x = y
  · exact Eventually.of_forall fun t q => absurd n q
  · have k : f y - f x ≠ 0 := sub_ne_zero.2 fun e => n (i y hy x hx e).symm
    have t := ev (B := fun t : ℝ => c + t • v ∈ affineSpan ℝ ({x, y} : Set (E d))) (by
      intro a b ha hb
      obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 ha
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hb
      have s1 := congrArg f hs
      have r1 := congrArg f hr
      rw [AffineMap.lineMap_apply_module, map_add, map_add, map_smul, map_smul, map_smul, fv,
        smul_eq_mul, smul_eq_mul, smul_zero] at s1 r1
      have e : s = r := mul_right_cancel₀ k (by linarith)
      rw [e, hr] at hs
      exact (smul_left_injective ℝ v0 (add_left_cancel hs)).symm)
    filter_upwards [t] with t q _
    exact q

theorem pc (h : 2 ≤ d) (S : Finset (E d)) : IsPreconnected ((S : Set (E d))ᶜ) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  by_cases n : x = y
  · exact ⟨{x}, Set.singleton_subset_iff.2 hx, rfl, n.symm, isPreconnected_singleton⟩
  obtain ⟨f, f1⟩ := l1 (sub_ne_zero.2 (Ne.symm n))
  obtain ⟨v, v0, fv⟩ := kv h f
  have o : IsOpen ((S : Set (E d))ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨e, e0, he⟩ := Metric.isOpen_iff.1 o x hx
  have a : ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • v ∈ Metric.ball x e :=
    (tc x v).eventually (Metric.ball_mem_nhds x e0)
  have b : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ s ∈ S, s ∉ segment ℝ (x + t • v) y := by
    refine (Finset.eventually_all S).2 fun s hs => ev fun t r ht hr => ?_
    rw [segment_eq_image] at ht hr
    obtain ⟨l, _, u⟩ := ht
    obtain ⟨m, _, w⟩ := hr
    have u' : (1 - l) • (x + t • v) + l • y = s := u
    have w' : (1 - m) • (x + r • v) + m • y = s := w
    have u1 := congrArg f u'
    have w1 := congrArg f w'
    rw [map_sub] at f1
    rw [map_add, map_smul, map_smul, map_add, map_smul, fv, smul_zero, add_zero, smul_eq_mul,
      smul_eq_mul] at u1 w1
    have g : l = m := by
      have z : l * (f y - f x) = m * (f y - f x) := by linarith
      rwa [f1, mul_one, mul_one] at z
    have k : 1 - m ≠ 0 := by
      intro z
      have z' : m = 1 := by linarith
      rw [z', sub_self, zero_smul, zero_add, one_smul] at w'
      exact hy (by rw [w']; exact hs)
    rw [g, ← w'] at u'
    exact smul_left_injective ℝ v0
      (add_left_cancel (smul_right_injective _ k (add_right_cancel u')))
  obtain ⟨t, ta, tb⟩ := (a.and b).exists
  refine ⟨Metric.ball x e ∪ segment ℝ (x + t • v) y, ?_, Or.inl (Metric.mem_ball_self e0),
    Or.inr (right_mem_segment ℝ _ _), IsPreconnected.union (x + t • v) ta
      (left_mem_segment ℝ _ _) (convex_ball x e).isPreconnected (convex_segment _ _).isPreconnected⟩
  rintro z (hz | hz)
  · exact he hz
  · exact fun q => tb z q hz

def Rq (S : Finset (E d)) (k : ℕ) (P Q : Finset (Finset (E d))) : Prop :=
  ∃ (a : Cf S k P) (b : Cf S k Q) (c : ∃ p, Rd p P) (e : ∃ p, Rd p Q),
    (Gr S k).Reachable ⟨⟨P, a⟩, c⟩ ⟨⟨Q, b⟩, e⟩

theorem Rq.t {S : Finset (E d)} {k : ℕ} {P Q R : Finset (Finset (E d))} (h : Rq S k P Q)
    (h' : Rq S k Q R) : Rq S k P R := by
  obtain ⟨a, _, c, _, w⟩ := h
  obtain ⟨_, b, _, e, w'⟩ := h'
  exact ⟨a, b, c, e, w.trans w'⟩

theorem Rq.s {S : Finset (E d)} {k : ℕ} {P Q : Finset (Finset (E d))} (h : Rq S k P Q) :
    Rq S k Q P := by
  obtain ⟨a, b, c, e, w⟩ := h
  exact ⟨b, a, e, c, w.symm⟩

theorem rq {S : Finset (E d)} {k : ℕ} {p : E d} {P Q : Finset (Finset (E d))}
    (h : (Gp S k p).Connected) (a : Cf S k P) (b : Cf S k Q) (c : Rd p P) (e : Rd p Q) :
    Rq S k P Q := by
  let f : Gp S k p →g Gr S k := ⟨fun u => ⟨u.1, p, u.2⟩, fun h => h⟩
  exact ⟨a, b, ⟨p, c⟩, ⟨p, e⟩, (h.preconnected ⟨⟨P, a⟩, c⟩ ⟨⟨Q, b⟩, e⟩).map f⟩

theorem gns {S : Finset (E d)} {p : E d} (l : 1 < S.card) (g : Gn S p) : p ∉ S := by
  intro h
  obtain ⟨y, hy, n⟩ := Finset.exists_mem_ne l p
  exact g p h y hy n.symm (left_mem_affineSpan_pair ℝ p y)

theorem r9 (h : 2 ≤ d) {k : ℕ} (a : 1 ≤ k) {S : Finset (E d)} (l : k < S.card)
    (H : ∀ p, Gn S p → (Gp S k p).Connected) : (Gr S k).Connected := by
  have t : ∀ c : E d, ∃ P, c ∉ S → Cf S k P ∧ ∀ᶠ p in 𝓝 c, Gn S p → Rd p P := by
    intro c
    by_cases q : c ∈ S
    · exact ⟨∅, fun n => absurd q n⟩
    · obtain ⟨P, p⟩ := lo q a l.le
      exact ⟨P, fun _ => p⟩
  choose F hF using t
  have w : ∀ P, Cf S k P → (∃ p, Rd p P) → ∃ p, p ∉ S ∧ Rq S k P (F p) := by
    rintro P c ⟨q, r⟩
    obtain ⟨p, g, r'⟩ := ((fg h S q).and_eventually (rdo r)).exists
    have n := gns (by omega) g
    exact ⟨p, n, rq (H p g) c (hF p n).1 r' ((hF p n).2.self_of_nhds g)⟩
  have m : ∀ x y, x ∉ S → y ∉ S → Rq S k (F x) (F y) := by
    intro x y hx hy
    refine (pc h S).induction₂ (fun x y => Rq S k (F x) (F y)) ?_
      (fun _ _ _ _ _ _ u v => u.t v) (fun _ _ _ _ u => u.s) (x := x) (y := y) hx hy
    intro z hz
    have hz' : z ∉ S := hz
    have o : ∀ᶠ y in 𝓝 z, ∀ᶠ p in 𝓝 y, Gn S p → Rd p (F z) :=
      eventually_eventually_nhds.2 (hF z hz').2
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds o, self_mem_nhdsWithin] with y u v
    have v' : y ∉ S := v
    obtain ⟨p, g, r1, r2⟩ := ((fg h S y).and_eventually (u.and (hF y v').2)).exists
    exact rq (H p g) (hF z hz').1 (hF y v').1 (r1 g) (r2 g)
  have n : Nonempty {P : Vx S k | ∃ p, Rd p P.1} := by
    obtain ⟨p, g⟩ := (fg h S 0).exists
    have n := gns (by omega) g
    exact ⟨⟨⟨F p, (hF p n).1⟩, p, (hF p n).2.self_of_nhds g⟩⟩
  refine ⟨fun P Q => ?_⟩
  obtain ⟨x, hx, u⟩ := w P.1.1 P.1.2 P.2
  obtain ⟨y, hy, v⟩ := w Q.1.1 Q.1.2 Q.2
  obtain ⟨_, _, _, _, r⟩ := (u.t (m x y hx hy)).t v.s
  exact r

end

end PG.Rc

namespace PG

theorem p89 (a : P84) (b : P85) (c : P88) : P89 := by
  intro d k h h' q S l
  refine Rc.r9 h (by omega) l fun p g => ?_
  by_cases e : d = 2
  · subst e
    exact a k h' S p l g
  by_cases e' : d = 3
  · subst e'
    exact b k h' S p l g
  rcases q with q | q | q | ⟨q, r⟩
  · exact absurd q e
  · exact absurd q e'
  · exact c.1 d k (by omega) h' q S p l g
  · subst q r
    exact c.2 S p l g

end PG
