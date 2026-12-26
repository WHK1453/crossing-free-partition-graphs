import PartitionGraphs.Re2

namespace PG.Re

noncomputable section

open Finset

def fa (p : E 3) : ℝ := p 0 + 1

def fb (p : E 3) : ℝ := p 0

def fc (p : E 3) : ℝ := p 1

def fd (p : E 3) : ℝ := p 2

def fx : E 3 → ℝ := fa + fb + fc - fd

def fy : E 3 → ℝ := fa + (4 : ℝ) • fb + (3 : ℝ) • fc - (2 : ℝ) • fd

def fz : E 3 → ℝ := fa + fb + (1 / 10 : ℝ) • (fc + fd)

def Lf (x : E 3 → ℝ) : Fin 4 → Fin 4 → E 3 → ℝ :=
  ![![0, x, fa, fb], ![-x, 0, -fc, -fd], ![-fa, fc, 0, fy], ![-fb, fd, -fy, 0]]

def Q4 : Fin 4 → Finset (E 3) :=
  ![{![1, -4, -2], ![1, 0, 0], ![1, -1, 0]}, {![-1, -1, -1], ![-2, -1, -1]},
    {![-2, 2, -2], ![-2, 4, 0]}, {![-1, 0, 1], ![-1, -2, 2]}]

def eg : Fin 6 → Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  ![(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1)]

def Lg (x : E 3 → ℝ) (e : Fin 6) : E 3 → ℝ := Lf x (eg e).1 (eg e).2.1

def Nb (x : E 3 → ℝ) (e : Fin 6) : Fin 4 → E 3 → ℝ :=
  ![Lf x (eg e).1 (eg e).2.2.1, Lf x (eg e).1 (eg e).2.2.2, Lf x (eg e).2.2.1 (eg e).2.1,
    Lf x (eg e).2.2.2 (eg e).2.1]

def M6 : Fin 6 → Fin 4 → ℝ :=
  ![![1, 1, 1, -1], ![2, 2, -1, 1], ![-3, 2, 1, 1], ![4, 2, 3, -1], ![1, 2, -3, 1],
    ![-1, 3, 4, 2]]

def Rz (x : E 3 → ℝ) : Prop :=
  (∀ i j, Ae (Lf x i j) ∧ Lf x j i = -Lf x i j) ∧
    (∀ i j, i ≠ j → ∀ p ∈ Q4 i, 0 < Lf x i j p) ∧
    ∀ T : Finset (Fin 6), T.card = 4 → LinearIndepOn ℝ (Lg x) (T : Set (Fin 6))

theorem ae3 {F : E 3 → ℝ} (a b c r : ℝ) (h : ∀ p, F p = a * p 0 + b * p 1 + c * p 2 - r) :
    Ae F := by
  refine ⟨a • LinearMap.proj 0 + b • LinearMap.proj 1 + c • LinearMap.proj 2, r, fun p => ?_⟩
  rw [h]
  simp

theorem an (x : E 3 → ℝ) (h : Ae x) (i j : Fin 4) : Ae (Lf x i j) ∧ Lf x j i = -Lf x i j := by
  have a : Ae fa := ae3 1 0 0 (-1) fun p => by simp [fa]
  have b : Ae fb := ae3 1 0 0 0 fun p => by simp [fb]
  have c : Ae fc := ae3 0 1 0 0 fun p => by simp [fc]
  have d : Ae fd := ae3 0 0 1 0 fun p => by simp [fd]
  have y : Ae fy := ae3 5 3 (-2) (-1) fun p => by simp [fy, fa, fb, fc, fd]; ring
  have z : Ae (0 : E 3 → ℝ) := ae3 0 0 0 0 fun p => by simp
  constructor
  · fin_cases i <;> fin_cases j <;>
      first
      | exact z
      | exact h
      | exact a
      | exact b
      | exact c
      | exact d
      | exact y
      | exact ae_n h
      | exact ae_n a
      | exact ae_n b
      | exact ae_n c
      | exact ae_n d
      | exact ae_n y
  · fin_cases i <;> fin_cases j <;> simp [Lf]

theorem ax : Ae fx := ae3 2 1 (-1) (-1) fun p => by simp [fx, fa, fb, fc, fd]; ring

theorem az : Ae fz := ae3 2 (1 / 10) (1 / 10) (-1) fun p => by
  simp [fz, fa, fb, fc, fd]
  ring

theorem q0 : ∀ p ∈ Q4 0, 0 < p 0 := by
  intro p hp
  simp only [Q4, Matrix.cons_val_zero, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp

theorem q1 : ∀ i, i ≠ 0 → ∀ p ∈ Q4 i, p 0 < 0 := by
  intro i h p hp
  fin_cases i
  · exact absurd rfl h
  all_goals
    simp [Q4] at hp
    rcases hp with rfl | rfl <;> simp

theorem sg (x : E 3 → ℝ) (h0 : ∀ p ∈ Q4 0, 0 < x p) (h1 : ∀ p ∈ Q4 1, x p < 0) :
    ∀ i j, i ≠ j → ∀ p ∈ Q4 i, 0 < Lf x i j p := by
  intro i j n p hp
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl n | skip
  · exact h0 p hp
  rotate_left 2
  · exact neg_pos.2 (h1 p hp)
  all_goals
    simp [Q4] at hp
    rcases hp with rfl | rfl | rfl <;> simp [Lf, fa, fb, fc, fd, fy] <;> norm_num

theorem lz {s t : ℝ} (h : (s = 1 ∧ t = -1) ∨ (s = 1 / 10 ∧ t = 1 / 10)) (z : Fin 6 → ℝ)
    (e1 : z 1 = -(z 0 + z 5)) (e2 : z 2 = -(z 0 + 4 * z 5)) (e3 : z 3 = s * z 0 + 3 * z 5)
    (e4 : z 4 = t * z 0 - 2 * z 5) (i j : Fin 6) (n : i < j) (a : z i = 0) (b : z j = 0) :
    ∀ k, z k = 0 := by
  have k : z 0 = 0 ∧ z 5 = 0 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> fin_cases j <;>
      first
      | exact absurd n (by decide)
      | (simp at a b; constructor <;> linarith)
  obtain ⟨k0, k5⟩ := k
  rw [k0, k5] at e1 e2 e3 e4
  simp at e1 e2 e3 e4
  intro i
  fin_cases i
  · exact k0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact k5

theorem li (x : E 3 → ℝ) (s t : ℝ) (h : ∀ p, x p = p 0 + 1 + p 0 + s * p 1 + t * p 2)
    (h1 : (s = 1 ∧ t = -1) ∨ (s = 1 / 10 ∧ t = 1 / 10)) :
    ∀ T : Finset (Fin 6), T.card = 4 → LinearIndepOn ℝ (Lg x) (T : Set (Fin 6)) := by
  intro T hT
  rw [linearIndepOn_finset_iff]
  intro g hg i hi
  let z : Fin 6 → ℝ := fun e => if e ∈ T then g e else 0
  have hz : ∑ e, z e • Lg x e = 0 := by
    rw [← hg]
    simp only [z, ite_smul, zero_smul, sum_ite_mem, univ_inter]
  have c : 1 < Tᶜ.card := by
    rw [card_compl, hT]
    decide
  obtain ⟨a, ha, b, hb, n⟩ := one_lt_card.1 c
  have v : ∀ e ∈ Tᶜ, z e = 0 := fun e he => ite_eq_right (mem_compl.1 he)
  have w : ∀ p, z 0 * x p + z 1 * fa p + z 2 * fb p - z 3 * fc p - z 4 * fd p + z 5 * fy p = 0 := by
    intro p
    have := congrFun hz p
    simp [Fin.sum_univ_succ, Lg, Lf, eg] at this
    linarith
  have w0 := w ![0, 0, 0]
  have w1 := w ![1, 0, 0]
  have w2 := w ![0, 1, 0]
  have w3 := w ![0, 0, 1]
  simp [h, fa, fb, fc, fd, fy] at w0 w1 w2 w3
  have m := lz h1 z (by linarith) (by linarith) (by linarith) (by linarith)
  have k : z i = 0 := by
    rcases lt_or_gt_of_ne n with q | q
    · exact m a b q (v a ha) (v b hb) i
    · exact m b a q (v b hb) (v a ha) i
  simpa [z, hi] using k

theorem rx : Rz fx := by
  refine ⟨an _ ax, sg _ ?_ ?_, li _ 1 (-1) (fun p => ?_) (Or.inl ⟨rfl, rfl⟩)⟩
  · intro p hp
    simp [Q4] at hp
    rcases hp with rfl | rfl | rfl <;> simp [fx, fa, fb, fc, fd] <;> norm_num
  · intro p hp
    simp [Q4] at hp
    rcases hp with rfl | rfl <;> simp [fx, fa, fb, fc, fd] <;> norm_num
  · simp [fx, fa, fb, fc, fd]
    ring

theorem rz : Rz fz := by
  refine ⟨an _ az, sg _ ?_ ?_, li _ (1 / 10) (1 / 10) (fun p => ?_) (Or.inr ⟨rfl, rfl⟩)⟩
  · intro p hp
    simp [Q4] at hp
    rcases hp with rfl | rfl | rfl <;> simp [fz, fa, fb, fc, fd] <;> norm_num
  · intro p hp
    simp [Q4] at hp
    rcases hp with rfl | rfl <;> simp [fz, fa, fb, fc, fd] <;> norm_num
  · simp [fz, fa, fb, fc, fd]
    ring

theorem mx (e : Fin 6) : Lg fx e = ∑ t, M6 e t • Nb fx e t := by
  ext p
  fin_cases e <;>
    simp [Fin.sum_univ_succ, Lg, Nb, Lf, eg, M6, fx, fy, fa, fb, fc, fd] <;> ring

theorem mz : Lg fz 0 = ∑ t, (![1, 1, 1 / 10, 1 / 10] : Fin 4 → ℝ) t • Nb fz 0 t := by
  ext p
  simp [Fin.sum_univ_succ, Lg, Nb, Lf, eg, fz, fa, fb, fc, fd]
  ring

theorem m3 (e : Fin 6) : (univ.filter fun t => 0 < M6 e t).card = 3 := by
  rw [card_filter, Fin.sum_univ_four]
  fin_cases e <;> norm_num [M6]

theorem c4' : Cf (univ.biUnion Q4) 4 (univ.image Q4) := by
  refine (cfm (fun i => ?_) fun i j h => ?_).2
  · fin_cases i <;> simp [Q4]
  · refine sp_i (Lf fx i j) (rx.1 i j).1 (rx.2.1 i j h.ne) fun p hp => ?_
    have := rx.2.1 j i h.ne' p hp
    rw [(rx.1 i j).2] at this
    exact neg_pos.1 this

theorem e4 : Cf (univ.biUnion Q4) 4 (univ.image Q4) ∧
    (Rz fx ∧ ∀ e, Lg fx e = ∑ t, M6 e t • Nb fx e t ∧
      (univ.filter fun t => 0 < M6 e t).card = 3) ∧
    ((∀ p ∈ Q4 0, 0 < p 0) ∧ ∀ i, i ≠ 0 → ∀ p ∈ Q4 i, p 0 < 0) ∧
    Rz fz ∧ Lg fz 0 = ∑ t, (![1, 1, 1 / 10, 1 / 10] : Fin 4 → ℝ) t • Nb fz 0 t :=
  ⟨c4', ⟨rx, fun e => ⟨mx e, m3 e⟩⟩, ⟨q0, q1⟩, rz, mz⟩

end

end PG.Re
