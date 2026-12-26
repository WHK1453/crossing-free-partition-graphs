import PartitionGraphs.Gc4

namespace PG.Gc

noncomputable section

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {R : Type} [Fintype R]

def ws (a : R → Z) : Option R → Z
  | none => -∑ l, a l
  | some l => a l

omit [Module ℝ Z] in
theorem w0 (a : R → Z) : ∑ o, ws a o = 0 := by
  simp [Fintype.sum_option, ws]

theorem w0' (a : R → Z) (c : ℝ) : ∑ o, c • ws a o = 0 := by
  rw [← Finset.smul_sum, w0, smul_zero]

def Np (R : Type) [Fintype R] : ℝ := (Fintype.card (Option R) : ℝ)

theorem npp : 0 < Np R := Nat.cast_pos.2 Fintype.card_pos

theorem npc (c : ℝ) : ∑ _o : Option R, c = Np R * c := by simp [Np]

theorem w1 (a : R → Z) (y : R → ℝ) : ∃ h : Option R → ℝ, ∑ o, h o = 0 ∧
    ∑ o, h o • ws a o = ∑ l, y l • a l := by
  refine ⟨fun o => o.elim 0 y - (∑ l, y l) / Np R, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, npc, Fintype.sum_option]
    have := (npp (R := R)).ne'
    simp only [Option.elim]
    field_simp
    ring
  · simp only [sub_smul, Finset.sum_sub_distrib, w0', sub_zero]
    simp [Fintype.sum_option, ws]

def b6 (u : V3) : Option (Option R) → V3 × Z
  | none => (u, 0)
  | some _ => -(u, 0)

def a6 (c : V3) (a : R → Z) : Option (Option R) → V3 × Z
  | none => (c, 0)
  | some o => (c, ws a o)

theorem c6 (c u : V3) (a : R → Z) : Cn (a6 c a) (b6 u) (c, 0) := by
  have n := npp (R := R)
  refine ⟨fun o => o.elim (1 / 2) fun _ => 1 / (2 * Np R), ?_, ?_, ?_, ?_⟩
  · rintro (_ | o)
    · norm_num
    · exact div_pos one_pos (by linarith)
  · rw [Fintype.sum_option]
    simp only [Option.elim, npc]
    field_simp
    norm_num
  · rw [Fintype.sum_option]
    simp only [Option.elim, b6, ← Finset.sum_smul, npc]
    match_scalars
    field_simp
    norm_num
  · rw [Fintype.sum_option]
    simp only [Option.elim, a6]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, ← Finset.sum_smul, npc]
      match_scalars
      field_simp
      norm_num
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, w0', smul_zero, add_zero]

theorem n6 (c u : V3) (a : R → Z) (s : ℝ) : Ns (a6 c a) (b6 u) (s • u, 0) := by
  have n := npp (R := R)
  refine ⟨fun o => o.elim (s / 2) fun _ => -s / (2 * Np R), ?_, ?_, ?_⟩
  · rw [Fintype.sum_option]
    simp only [Option.elim, npc]
    field_simp
    ring
  · rw [Fintype.sum_option]
    simp only [Option.elim, a6]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, ← Finset.sum_smul, npc, Prod.fst_zero]
      match_scalars
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, w0', smul_zero, add_zero,
        Prod.snd_zero]
  · rw [Fintype.sum_option]
    simp only [Option.elim, b6, ← Finset.sum_smul, npc]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg]
      match_scalars
      field_simp
      ring
    · simp

theorem m6 (c u : V3) (a : R → Z) (y : R → ℝ) : Ms (a6 c a) (b6 u) (0, ∑ l, y l • a l) := by
  obtain ⟨h, h1, h2⟩ := w1 a y
  refine ⟨fun o => o.elim 0 h, ?_, ?_, ?_⟩
  · rw [Fintype.sum_option]
    simp only [Option.elim, h1, add_zero]
  · rw [Fintype.sum_option]
    simp only [Option.elim, b6, ← Finset.sum_smul, h1, zero_smul, add_zero]
  · rw [Fintype.sum_option]
    simp only [Option.elim, a6]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_sum, ← Finset.sum_smul, h1, zero_smul, zero_add]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, h2, smul_zero, zero_add]

def sb' (s : Bool) : ℝ := if s then 1 else -1

def b7 (u : V3) : Bool ⊕ Option R → V3 × Z
  | .inl _ => (u, 0)
  | .inr _ => -(2 : ℝ) • (u, 0)

def a7 (c e : V3) (a : R → Z) : Bool ⊕ Option R → V3 × Z
  | .inl s => (c + (9 / 10 * sb' s) • e, 0)
  | .inr o => (c, ws a o)

theorem c7 (c e u : V3) (a : R → Z) {k : ℝ} (hk : |k| < 3 / 5) :
    Cn (a7 c e a) (b7 u) (c + k • e, 0) := by
  have n := npp (R := R)
  have q := abs_lt.1 hk
  refine ⟨Sum.elim (fun s => 1 / 3 + 5 / 9 * sb' s * k) fun _ => 1 / (3 * Np R), ?_, ?_, ?_, ?_⟩
  · rintro (s | o)
    · cases s <;> simp [sb'] <;> linarith
    · exact div_pos one_pos (by linarith)
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, npc, sb']
    field_simp
    simp
    ring
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, b7, ← Finset.sum_smul, npc, sb', ite_true,
      Bool.false_eq_true, ite_false]
    match_scalars
    field_simp
    ring
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, a7, sb', ite_true, Bool.false_eq_true, ite_false]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, ← Finset.sum_smul, npc]
      match_scalars <;> field_simp <;> ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, w0', smul_zero, add_zero]

theorem c7' (c e u : V3) (a : R → Z) : Cn (a7 c e a) (b7 u) (c, 0) := by
  simpa using c7 c e u a (k := 0) (by norm_num)

theorem n7 (c e u : V3) (a : R → Z) (s : ℝ) : Ns (a7 c e a) (b7 u) (s • u, 0) := by
  have n := npp (R := R)
  refine ⟨Sum.elim (fun _ => s / 6) fun _ => -s / (3 * Np R), ?_, ?_, ?_⟩
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, npc]
    field_simp
    ring
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, a7, sb', ite_true, Bool.false_eq_true, ite_false]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, ← Finset.sum_smul, npc, Prod.fst_zero]
      match_scalars <;> field_simp <;> ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, w0', smul_zero, add_zero,
        Prod.snd_zero]
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, b7, ← Finset.sum_smul, npc]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst]
      match_scalars
      field_simp
      ring
    · simp

theorem m7 (c e u : V3) (a : R → Z) (k : ℝ) (y : R → ℝ) :
    Ms (a7 c e a) (b7 u) (k • e, ∑ l, y l • a l) := by
  obtain ⟨h, h1, h2⟩ := w1 a y
  refine ⟨Sum.elim (fun s => 5 / 9 * sb' s * k) h, ?_, ?_, ?_⟩
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, h1, sb']
    simp
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, b7, ← Finset.sum_smul, h1, zero_smul, sb', ite_true,
      Bool.false_eq_true, ite_false]
    module
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, a7, sb', ite_true, Bool.false_eq_true, ite_false]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, ← Finset.sum_smul, h1]
      module
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, h2, smul_zero, zero_add]

end

end PG.Gc
