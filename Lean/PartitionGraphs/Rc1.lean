import PartitionGraphs.Com

namespace PG.Rc

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem l1 {u : V} (h : u ≠ 0) : ∃ f : V →ₗ[ℝ] ℝ, f u = 1 := by
  have n : u ∉ (⊥ : Submodule ℝ V) := fun e => h ((Submodule.mem_bot ℝ).1 e)
  obtain ⟨f, a, _⟩ := Submodule.exists_le_ker_of_notMem n
  exact ⟨(f u)⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ a]⟩

theorem l2 {u v : V} (h : u ≠ 0) (n : ∀ s : ℝ, v ≠ s • u) (a b : ℝ) :
    ∃ f : V →ₗ[ℝ] ℝ, f u = a ∧ f v = b := by
  have m : v ∉ Submodule.span ℝ {u} := fun e => by
    obtain ⟨s, e⟩ := Submodule.mem_span_singleton.1 e
    exact n s e.symm
  obtain ⟨g, g1, g2⟩ := Submodule.exists_le_ker_of_notMem m
  obtain ⟨h, h1⟩ := l1 h
  have g3 : g u = 0 := g2 (Submodule.mem_span_singleton_self u)
  refine ⟨a • h + ((b - a * h v) * (g v)⁻¹) • g, ?_, ?_⟩
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h1, g3]
    simp
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc, inv_mul_cancel₀ g1]
    ring

theorem l3 {u v : V} (h : u ≠ 0) (k : v ≠ 0) (n : ∀ s : ℝ, 0 < s → v ≠ s • u) :
    ∃ f : V →ₗ[ℝ] ℝ, 0 < f u ∧ f v < 0 := by
  by_cases e : ∃ s : ℝ, v = s • u
  · obtain ⟨s, e⟩ := e
    obtain ⟨f, a⟩ := l1 h
    refine ⟨f, by rw [a]; exact one_pos, ?_⟩
    rw [e, map_smul, a, smul_eq_mul, mul_one]
    rcases lt_trichotomy s 0 with q | q | q
    · exact q
    · rw [q, zero_smul] at e
      exact absurd e k
    · exact absurd e (n s q)
  · obtain ⟨f, a, b⟩ := l2 h (fun s q => e ⟨s, q⟩) 1 (-1)
    exact ⟨f, by rw [a]; exact one_pos, by rw [b]; norm_num⟩

theorem gl {S : Finset V} {p x y : V} (g : Gn S p) (hx : x ∈ S) (hy : y ∈ S) (n : x ≠ y)
    (s : ℝ) : y - p ≠ s • (x - p) := by
  intro e
  apply g x hx y hy n
  have t : 1 - s ≠ 0 := by
    intro q
    have q' : s = 1 := by linarith
    rw [q', one_smul] at e
    exact n (sub_left_injective e).symm
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨(1 - s)⁻¹, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  have e' : y = s • (x - p) + p := by rw [← e]; abel
  apply smul_right_injective V t
  show (1 - s) • ((1 - (1 - s)⁻¹) • x + (1 - s)⁻¹ • y) = (1 - s) • p
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ t, mul_sub, mul_inv_cancel₀ t, e']
  module

theorem nv [DecidableEq V] (S : Finset V) (p : V) (h : p ∉ S) (f : V →ₗ[ℝ] ℝ) :
    ∃ g : V →ₗ[ℝ] ℝ, ∀ x ∈ S, g (x - p) ≠ 0 ∧ (0 < f (x - p) → 0 < g (x - p)) ∧
      (f (x - p) < 0 → g (x - p) < 0) := by
  obtain ⟨j, a⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : S => (i : V) - p) fun i => sub_ne_zero.2 fun e => h (by rw [← e]; exact i.2)
  obtain ⟨e, e0, k⟩ := pr S (fun x => f (x - p)) fun x => j (x - p)
  refine ⟨f + e • j, fun x hx => ?_⟩
  have b := k e e0 le_rfl x hx
  have c : (f + e • j) (x - p) = f (x - p) + e * j (x - p) := rfl
  rw [c]
  refine ⟨?_, b.1, b.2⟩
  rcases lt_trichotomy (f (x - p)) 0 with q | q | q
  · exact (b.2 q).ne
  · rw [q, zero_add]
    exact mul_ne_zero e0.ne' (a ⟨x, hx⟩)
  · exact (b.1 q).ne'

def N1 (p : V) (A B : Finset V) : Prop :=
  ∃ f : V →ₗ[ℝ] ℝ, (∀ x ∈ A, 0 < f (x - p)) ∧ ∀ x ∈ B, f (x - p) < 0

theorem n1s {p : V} {A B : Finset V} (h : N1 p A B) : N1 p B A := by
  obtain ⟨f, a, b⟩ := h
  refine ⟨-f, fun x hx => ?_, fun x hx => ?_⟩
  · have t := b x hx
    rw [LinearMap.neg_apply]
    linarith
  · have t := a x hx
    rw [LinearMap.neg_apply]
    linarith

theorem n1m {p : V} {A B C : Finset V} (h : N1 p A B) (c : C ⊆ A) : N1 p C B := by
  obtain ⟨f, a, b⟩ := h
  exact ⟨f, fun x hx => a x (c hx), b⟩

theorem n1z {p : V} {A B : Finset V} (h : N1 p A B) : Sp A B := by
  obtain ⟨f, a, b⟩ := h
  refine Sp.symm ⟨f, f p, fun x hx => ?_, fun x hx => ?_⟩
  · have t := b x hx
    rw [map_sub] at t
    linarith
  · have t := a x hx
    rw [map_sub] at t
    linarith

theorem n1d [DecidableEq V] {p : V} {A : Finset V} {x y : V} (h : p ∉ A) (hx : x ∈ A)
    (hy : y ∈ A)
    (n : ∀ s : ℝ, 0 < s → y - p ≠ s • (x - p)) :
    ∃ B C : Finset V, x ∈ B ∧ y ∈ C ∧ B ∪ C = A ∧ N1 p B C := by
  have ne : ∀ z ∈ A, z - p ≠ 0 := fun z hz => sub_ne_zero.2 fun e => h (by rw [← e]; exact hz)
  obtain ⟨f, a, b⟩ := l3 (ne x hx) (ne y hy) n
  obtain ⟨g, k⟩ := nv A p h f
  refine ⟨A.filter fun z => 0 < g (z - p), A.filter fun z => g (z - p) < 0,
    Finset.mem_filter.2 ⟨hx, (k x hx).2.1 a⟩, Finset.mem_filter.2 ⟨hy, (k y hy).2.2 b⟩, ?_,
    g, fun z hz => (Finset.mem_filter.1 hz).2, fun z hz => (Finset.mem_filter.1 hz).2⟩
  ext z
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro (q | q)
    · exact q.1
    · exact q.1
  · intro q
    rcases lt_or_gt_of_ne (k z q).1 with r | r
    · exact Or.inr ⟨q, r⟩
    · exact Or.inl ⟨q, r⟩

theorem spl [DecidableEq V] {N : Finset V → Finset V → Prop} (s : ∀ A B, N A B → N B A)
    (m : ∀ A B C, N A B → C ⊆ A → N C B) (z : ∀ A B, N A B → Sp A B) {S : Finset V} {k : ℕ}
    {P : Finset (Finset V)} (c : Cf S k P) (n : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → N A B)
    {A B C : Finset V} (a : A ∈ P) (b : B.Nonempty) (b' : C.Nonempty) (e : B ∪ C = A)
    (h : N B C) : Cf S (k + 1) (insert B (insert C (P.erase A))) ∧
      ∀ X ∈ insert B (insert C (P.erase A)), ∀ Y ∈ insert B (insert C (P.erase A)),
        X ≠ Y → N X Y := by
  have bA : B ⊆ A := by rw [← e]; exact Finset.subset_union_left
  have cA : C ⊆ A := by rw [← e]; exact Finset.subset_union_right
  have r : ∀ D ∈ P.erase A, N A D := fun D hD =>
    n A a D (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hD).symm
  have rb : ∀ D ∈ P.erase A, N B D := fun D hD => m _ _ _ (r D hD) bA
  have rc : ∀ D ∈ P.erase A, N C D := fun D hD => m _ _ _ (r D hD) cA
  have rr : ∀ D ∈ P.erase A, ∀ F ∈ P.erase A, D ≠ F → N D F := fun D hD F hF q =>
    n D (Finset.mem_of_mem_erase hD) F (Finset.mem_of_mem_erase hF) q
  constructor
  · apply mk2 b b' (z _ _ h) (fun D hD => c.a D (Finset.mem_of_mem_erase hD))
      (fun D hD => z _ _ (s _ _ (rb D hD))) (fun D hD => z _ _ (s _ _ (rc D hD)))
      fun D hD F hF q => z _ _ (rr D hD F hF q)
    · rw [← Finset.union_assoc, e, ← c.c]
      conv_lhs => rw [← Finset.insert_erase a, Finset.biUnion_insert]
      rfl
    · have t := Finset.card_erase_of_mem a
      have t' : 0 < P.card := Finset.card_pos.2 ⟨A, a⟩
      have t'' := c.d
      omega
  · intro X hX Y hY q
    rcases Finset.mem_insert.1 hX with x | x
    · rcases Finset.mem_insert.1 hY with y | y
      · exact absurd (x.trans y.symm) q
      · rcases Finset.mem_insert.1 y with y | y
        · rw [x, y]
          exact h
        · rw [x]
          exact rb Y y
    · rcases Finset.mem_insert.1 x with x | x
      · rcases Finset.mem_insert.1 hY with y | y
        · rw [x, y]
          exact s _ _ h
        · rcases Finset.mem_insert.1 y with y | y
          · exact absurd (x.trans y.symm) q
          · rw [x]
            exact rc Y y
      · rcases Finset.mem_insert.1 hY with y | y
        · rw [y]
          exact s _ _ (rb X x)
        · rcases Finset.mem_insert.1 y with y | y
          · rw [y]
            exact s _ _ (rc X x)
          · exact rr X x Y y q

theorem ph [DecidableEq V] {S T : Finset V} {k : ℕ} {P : Finset (Finset V)} (c : Cf S k P)
    (t : T ⊆ S) (l : k < T.card) : ∃ A ∈ P, ∃ x ∈ T, ∃ y ∈ T, x ∈ A ∧ y ∈ A ∧ x ≠ y := by
  have h : ∀ x : V, ∃ A, x ∈ T → A ∈ P ∧ x ∈ A := by
    intro x
    by_cases q : x ∈ T
    · obtain ⟨A, a, b⟩ := cf_x c (t q)
      exact ⟨A, fun _ => ⟨a, b⟩⟩
    · exact ⟨∅, fun q' => absurd q' q⟩
  choose g hg using h
  obtain ⟨x, hx, y, hy, n, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show P.card < T.card by rw [c.d]; exact l) (f := g) fun x hx => (hg x hx).1
  exact ⟨g x, (hg x hx).1, x, hx, y, hy, (hg x hx).2, by rw [e]; exact (hg y hy).2, n⟩

theorem q1 [DecidableEq V] {S T : Finset V} {p : V} (g : Gn S p) (h : p ∉ S) (t : T ⊆ S)
    (n : T.Nonempty) : ∀ k, k + 1 ≤ T.card → ∃ P, Cf S (k + 1) P ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → N1 p A B) ∧ ∀ A ∈ P, ∃ x ∈ T, x ∈ A := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨{S}, one S (n.mono t), fun A a B b q => ?_, fun A a => ?_⟩
    · exact absurd ((Finset.mem_singleton.1 a).trans (Finset.mem_singleton.1 b).symm) q
    · obtain ⟨x, hx⟩ := n
      rw [Finset.mem_singleton.1 a]
      exact ⟨x, hx, t hx⟩
  | succ k ih =>
    intro l
    obtain ⟨P, c, a, b⟩ := ih (by omega)
    obtain ⟨A, hA, x, hx, y, hy, xA, yA, q⟩ := ph c t (by omega)
    obtain ⟨B, C, xB, yC, e, r⟩ := n1d (fun j => h (cf_s c hA j)) xA yA
      fun s _ => gl g (t hx) (t hy) q s
    obtain ⟨u, v⟩ := spl (N := N1 p) (fun _ _ => n1s) (fun _ _ _ => n1m) (fun _ _ => n1z) c a hA
      ⟨x, xB⟩ ⟨y, yC⟩ e r
    refine ⟨_, u, v, fun X hX => ?_⟩
    rcases Finset.mem_insert.1 hX with w | w
    · rw [w]
      exact ⟨x, hx, xB⟩
    · rcases Finset.mem_insert.1 w with w | w
      · rw [w]
        exact ⟨y, hy, yC⟩
      · exact b X (Finset.mem_of_mem_erase w)

end A

end

end PG.Rc

namespace PG

theorem psc : Psc := by
  classical
  intro d S T p g h t n
  have c0 : 0 < T.card := Finset.card_pos.2 n
  obtain ⟨P, c, a, b⟩ := Rc.q1 g h t n (T.card - 1) (by omega)
  rw [show T.card - 1 + 1 = T.card by omega] at c
  refine ⟨P, by convert c, a, fun A hA x hx y hy xA yA => ?_⟩
  by_contra q
  have b' : ∀ B : Finset (E d), ∃ z, B ∈ P → z ∈ T.erase x ∧ z ∈ B := by
    intro B
    by_cases hB : B ∈ P
    · by_cases e : x ∈ B
      · have e' : A = B := cf_q c hA hB xA e
        exact ⟨y, fun _ => ⟨Finset.mem_erase.2 ⟨Ne.symm q, hy⟩, by rw [← e']; exact yA⟩⟩
      · obtain ⟨z, hz, zB⟩ := b B hB
        exact ⟨z, fun _ => ⟨Finset.mem_erase.2 ⟨fun w => e (by rw [← w]; exact zB), hz⟩, zB⟩⟩
    · exact ⟨x, fun w => absurd w hB⟩
  choose f hf using b'
  obtain ⟨B, hB, C, hC, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (T.erase x).card < P.card by
      rw [c.d, Finset.card_erase_of_mem hx]
      omega) (f := f) fun B hB => (hf B hB).1
  exact ne (cf_q c hB hC (hf B hB).2 (by rw [e]; exact (hf C hC).2))

end PG
