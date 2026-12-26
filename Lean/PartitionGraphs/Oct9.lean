import PartitionGraphs.Oct8

namespace PG.Oct
open PG.Sv (e0 e1)

noncomputable section

theorem ex_s {n : ℕ} {U : Finset ℕ} (h : U ⊆ Finset.range 8) (c : U.card = n) (g : ℕ → ℝ)
    (z : ∀ i, i ∉ U → g i = 0) :
    ∑ i ∈ Finset.range 8, g i = ∑ k : Fin n, g (U.orderEmbOfFin c k) := by
  rw [← Finset.sum_subset h fun i _ b => z i b]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ U c, Finset.sum_map]
  rfl

def Dp (w : ℕ → ℝ) : Prop := ∑ i ∈ Finset.range 8, w i = 0 ∧
  ∀ t, t < 3 → ∑ i ∈ Finset.range 8, w i * (q i t : ℝ) = 0

def sp (w : ℕ → ℝ) : Finset ℕ := by classical exact (Finset.range 8).filter fun i => w i ≠ 0

theorem sp_m {w : ℕ → ℝ} {i : ℕ} : i ∈ sp w ↔ i < 8 ∧ w i ≠ 0 := by
  unfold sp
  rw [Finset.mem_filter, Finset.mem_range]

theorem c4 {w : ℕ → ℝ} (d : Dp w) (h : (sp w).card ≤ 4) : ∀ i, i < 8 → w i = 0 := by
  obtain ⟨U, u1, u2, u3⟩ := Finset.exists_subsuperset_card_eq (n := 4)
    (show sp w ⊆ Finset.range 8 from fun i hi => Finset.mem_range.2 (sp_m.1 hi).1) h (by simp)
  have z : ∀ i, i ∈ Finset.range 8 → i ∉ U → w i = 0 := fun i hi n => by
    by_contra k
    exact n (u1 (sp_m.2 ⟨Finset.mem_range.1 hi, k⟩))
  have ez : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range 8, w i * g i =
      ∑ k : Fin 4, w (U.orderEmbOfFin u3 k) * g (U.orderEmbOfFin u3 k) := by
    intro g
    have := ex_s u2 u3 (fun i => if i ∈ U then w i * g i else 0) fun i hi => ite_eq_right hi
    rw [← Finset.sum_congr rfl fun i hi => ?_, this]
    · exact Finset.sum_congr rfl fun k _ => ite_eq_left (Finset.orderEmbOfFin_mem U u3 k)
    · show (if i ∈ U then w i * g i else 0) = w i * g i
      split
      · rfl
      · rename_i n
        rw [z i hi n, zero_mul]
  have mo : ∀ i j : Fin 4, i < j → U.orderEmbOfFin u3 i < U.orderEmbOfFin u3 j :=
    fun i j l => (U.orderEmbOfFin u3).strictMono l
  have lt := Finset.mem_range.1 (u2 (Finset.orderEmbOfFin_mem U u3 3))
  have nz := z4s lt (mo 2 3 (by decide)) (mo 1 2 (by decide)) (mo 0 1 (by decide))
  have s0 := d.1
  have s1 := d.2 0 (by omega)
  have s2 := d.2 1 (by omega)
  have s3 := d.2 2 (by omega)
  have s0' : ∑ i ∈ Finset.range 8, w i * 1 = 0 := by simpa using s0
  rw [ez, Fin.sum_univ_four] at s0' s1 s2 s3
  have al : ∀ i, i ∈ U → ∃ k, U.orderEmbOfFin u3 k = i := by
    intro i hi
    have : i ∈ Finset.univ.map (U.orderEmbOfFin u3).toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
      exact hi
    obtain ⟨k, _, e⟩ := Finset.mem_map.1 this
    exact ⟨k, e⟩
  generalize U.orderEmbOfFin u3 = e at *
  have nz' : ((dd (e 3) (e 2) (e 1) (e 0) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 nz
  unfold dd at nz'
  push_cast at nz'
  have k3 : w (e 3) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left nz'
    linear_combination
      (s1 - (q (e 0) 0 : ℝ) * s0') * (((q (e 2) 1 : ℝ) - q (e 0) 1) * ((q (e 1) 2 : ℝ) - q (e 0) 2)
        - ((q (e 2) 2 : ℝ) - q (e 0) 2) * ((q (e 1) 1 : ℝ) - q (e 0) 1)) +
      (s2 - (q (e 0) 1 : ℝ) * s0') * (((q (e 2) 2 : ℝ) - q (e 0) 2) * ((q (e 1) 0 : ℝ) - q (e 0) 0)
        - ((q (e 2) 0 : ℝ) - q (e 0) 0) * ((q (e 1) 2 : ℝ) - q (e 0) 2)) +
      (s3 - (q (e 0) 2 : ℝ) * s0') * (((q (e 2) 0 : ℝ) - q (e 0) 0) * ((q (e 1) 1 : ℝ) - q (e 0) 1)
        - ((q (e 2) 1 : ℝ) - q (e 0) 1) * ((q (e 1) 0 : ℝ) - q (e 0) 0))
  have k2 : w (e 2) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left nz'
    linear_combination
      (s1 - (q (e 0) 0 : ℝ) * s0') * (((q (e 1) 1 : ℝ) - q (e 0) 1) * ((q (e 3) 2 : ℝ) - q (e 0) 2)
        - ((q (e 1) 2 : ℝ) - q (e 0) 2) * ((q (e 3) 1 : ℝ) - q (e 0) 1)) +
      (s2 - (q (e 0) 1 : ℝ) * s0') * (((q (e 1) 2 : ℝ) - q (e 0) 2) * ((q (e 3) 0 : ℝ) - q (e 0) 0)
        - ((q (e 1) 0 : ℝ) - q (e 0) 0) * ((q (e 3) 2 : ℝ) - q (e 0) 2)) +
      (s3 - (q (e 0) 2 : ℝ) * s0') * (((q (e 1) 0 : ℝ) - q (e 0) 0) * ((q (e 3) 1 : ℝ) - q (e 0) 1)
        - ((q (e 1) 1 : ℝ) - q (e 0) 1) * ((q (e 3) 0 : ℝ) - q (e 0) 0))
  have k1 : w (e 1) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left nz'
    linear_combination
      (s1 - (q (e 0) 0 : ℝ) * s0') * (((q (e 3) 1 : ℝ) - q (e 0) 1) * ((q (e 2) 2 : ℝ) - q (e 0) 2)
        - ((q (e 3) 2 : ℝ) - q (e 0) 2) * ((q (e 2) 1 : ℝ) - q (e 0) 1)) +
      (s2 - (q (e 0) 1 : ℝ) * s0') * (((q (e 3) 2 : ℝ) - q (e 0) 2) * ((q (e 2) 0 : ℝ) - q (e 0) 0)
        - ((q (e 3) 0 : ℝ) - q (e 0) 0) * ((q (e 2) 2 : ℝ) - q (e 0) 2)) +
      (s3 - (q (e 0) 2 : ℝ) * s0') * (((q (e 3) 0 : ℝ) - q (e 0) 0) * ((q (e 2) 1 : ℝ) - q (e 0) 1)
        - ((q (e 3) 1 : ℝ) - q (e 0) 1) * ((q (e 2) 0 : ℝ) - q (e 0) 0))
  have k0 : w (e 0) = 0 := by linarith
  intro i hi
  by_cases g : i ∈ U
  · obtain ⟨k, rfl⟩ := al i g
    fin_cases k
    · exact k0
    · exact k1
    · exact k2
    · exact k3
  · exact z i (Finset.mem_range.2 hi) g

section S

variable {a b c d e : ℕ}

theorem g0 : sg a b c d e a = co a b c d e 0 := by
  unfold sg
  rw [e1 rfl]
  rfl

theorem g1 (h1 : b < a) : sg a b c d e b = co a b c d e 1 := by
  unfold sg
  rw [e0 (by omega), e1 rfl]
  rfl

theorem g2 (h1 : b < a) (h2 : c < b) : sg a b c d e c = co a b c d e 2 := by
  unfold sg
  rw [e0 (show c ≠ a by omega), e0 (show c ≠ b by omega), e1 rfl]
  rfl

theorem g3 (h1 : b < a) (h2 : c < b) (h3 : d < c) : sg a b c d e d = co a b c d e 3 := by
  unfold sg
  rw [e0 (show d ≠ a by omega), e0 (show d ≠ b by omega), e0 (show d ≠ c by omega), e1 rfl]
  rfl

theorem g4 (h1 : b < a) (h2 : c < b) (h3 : d < c) (h4 : e < d) :
    sg a b c d e e = co a b c d e 4 := by
  unfold sg
  rw [e0 (show e ≠ a by omega), e0 (show e ≠ b by omega), e0 (show e ≠ c by omega),
    e0 (show e ≠ d by omega), e1 rfl]
  rfl

theorem gn {i : ℕ} (h0 : i ≠ a) (h1 : i ≠ b) (h2 : i ≠ c) (h3 : i ≠ d) (h4 : i ≠ e) :
    sg a b c d e i = 0 := by
  unfold sg
  rw [e0 h0, e0 h1, e0 h2, e0 h3, e0 h4]
  rfl

end S

theorem gz {U : Finset ℕ} (u2 : U ⊆ Finset.range 8) (u3 : U.card = 5) : ∃ s : ℕ → ℤ,
    (∀ i ∈ U, s i ≠ 0) ∧ (∀ i, i ∉ U → s i = 0) ∧ Dp (fun i => (s i : ℝ)) ∧ ∃ o ∈ F, vs s o := by
  have mo : ∀ i j : Fin 5, i < j → U.orderEmbOfFin u3 i < U.orderEmbOfFin u3 j :=
    fun i j l => (U.orderEmbOfFin u3).strictMono l
  have lt := Finset.mem_range.1 (u2 (Finset.orderEmbOfFin_mem U u3 4))
  have ex := fun g z => ex_s u2 u3 g z
  have al : ∀ i, i ∈ U → ∃ k, U.orderEmbOfFin u3 k = i := by
    intro i hi
    have : i ∈ Finset.univ.map (U.orderEmbOfFin u3).toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ]
      exact hi
    obtain ⟨k, _, e⟩ := Finset.mem_map.1 this
    exact ⟨k, e⟩
  have ml := fun k => Finset.orderEmbOfFin_mem U u3 k
  generalize U.orderEmbOfFin u3 = e at *
  have m1 := mo 3 4 (by decide)
  have m2 := mo 2 3 (by decide)
  have m3 := mo 1 2 (by decide)
  have m4 := mo 0 1 (by decide)
  have nn : ∀ i, i ∉ U → sg (e 4) (e 3) (e 2) (e 1) (e 0) i = 0 := by
    intro i hi
    have : ∀ k, i ≠ e k := fun k h => hi (by rw [h]; exact ml k)
    exact gn (this _) (this _) (this _) (this _) (this _)
  refine ⟨sg (e 4) (e 3) (e 2) (e 1) (e 0), ?_, nn, ⟨?_, ?_⟩, z5s lt m1 m2 m3 m4⟩
  · intro i hi
    obtain ⟨k, rfl⟩ := al i hi
    fin_cases k
    · show sg (e 4) (e 3) (e 2) (e 1) (e 0) (e 0) ≠ 0
      rw [g4 m1 m2 m3 m4]
      exact z4s lt m1 m2 m3
    · show sg (e 4) (e 3) (e 2) (e 1) (e 0) (e 1) ≠ 0
      rw [g3 m1 m2 m3]
      exact neg_ne_zero.2 (z4s lt m1 m2 (by omega))
    · show sg (e 4) (e 3) (e 2) (e 1) (e 0) (e 2) ≠ 0
      rw [g2 m1 m2]
      exact z4s lt m1 (by omega) m4
    · show sg (e 4) (e 3) (e 2) (e 1) (e 0) (e 3) ≠ 0
      rw [g1 m1]
      exact neg_ne_zero.2 (z4s lt (by omega) m3 m4)
    · show sg (e 4) (e 3) (e 2) (e 1) (e 0) (e 4) ≠ 0
      rw [g0]
      exact z4s (by omega) m2 m3 m4
  · rw [ex _ fun i hi => by rw [nn i hi, Int.cast_zero], Fin.sum_univ_five,
      g0, g1 m1, g2 m1 m2, g3 m1 m2 m3, g4 m1 m2 m3 m4]
    have := congrArg (fun z : ℤ => (z : ℝ)) (co_s (e 4) (e 3) (e 2) (e 1) (e 0))
    push_cast at this
    linarith
  · intro t ht
    show ∑ i ∈ Finset.range 8, ((sg (e 4) (e 3) (e 2) (e 1) (e 0) i : ℤ) : ℝ) * (q i t : ℝ) = 0
    rw [ex _ fun i hi => by rw [nn i hi, Int.cast_zero, zero_mul], Fin.sum_univ_five,
      g0, g1 m1, g2 m1 m2, g3 m1 m2 m3, g4 m1 m2 m3 m4]
    have := congrArg (fun z : ℤ => (z : ℝ)) (co_t (e 4) (e 3) (e 2) (e 1) (e 0) t ht)
    push_cast at this
    linarith

end

end PG.Oct
