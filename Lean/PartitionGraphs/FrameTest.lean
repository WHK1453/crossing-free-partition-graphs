import PartitionGraphs.FixedCount
namespace PG.Arith
noncomputable section
open MvPolynomial Te
variable {r n q : ℕ}

def chartP (r q : ℕ) (a : Fin (r+1+q)) (j : Fin r) : Expr (Fin q × Fin r) :=
  Fin.addCases (m := r+1) (n := q) (motive := fun _ => Expr (Fin q × Fin r))
    (Fin.cases 0 fun i => if i = j then 1 else 0) (fun i => X (i,j)) a

def chartPoints (y : Fin q × Fin r → ℝ) (a : Fin (r+1+q)) (j : Fin r) :=
  aeval y (chartP r q a j)

theorem chartDegree (a : Fin (r+1+q)) (j : Fin r) :
    (chartP r q a j).totalDegree ≤ 1 := by
  cases a using Fin.addCases with
  | left a =>
    cases a using Fin.cases with
    | zero => simp [chartP]
    | succ i => by_cases h : i = j <;> simp [chartP,h]
  | right i => simp [chartP]

theorem frameDet (y : Fin q × Fin r → ℝ) :
    (Hm (chartPoints y) (Fin.castAdd q)).det = (-1 : ℝ)^r := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_castSucc]
  have e : ((Hm (chartPoints y) (Fin.castAdd q)).submatrix Fin.succ (Fin.last r).succAbove) = 1 := by
    ext i j
    simp [Fin.succAbove_last,Hm,chartPoints,chartP,Matrix.one_apply,apply_ite]
  rw [e,Matrix.det_one]
  simp [Hm,chartPoints,chartP]

theorem pairTest (x : Fin n → E r) {J : Fin (r+1) → Fin n} (z : (Hm x J).det ≠ 0) :
    Function.Injective x ↔ ∀ i j : Fin n, i ≠ j → ∃ I : Fin (r+1) → Fin n,
      (Hm x I).det ≠ 0 ∧ i ∈ Set.range I ∧ j ∈ Set.range I := by
  constructor
  · intro f i j ne
    have a : LinearIndepOn ℝ (hm x) (↑({i,j} : Finset (Fin n))) := by
      rw [linearIndepOn_finset_iff]
      intro g eq k hk
      rw [Finset.sum_pair ne] at eq
      have b := congrFun eq (Fin.last r)
      simp [hm] at b
      have u : g i = 0 := by
        by_contra c
        apply ne
        apply f
        ext t
        have v := congrFun eq t.castSucc
        simp [hm] at v
        exact mul_left_cancel₀ c (by nlinarith [congrArg (· * x j t) b])
      simp [u] at b
      simp at hk
      rcases hk with rfl|rfl <;> assumption
    obtain ⟨I,v,w⟩ := bx (X := hm x) (J := J) z a
    exact ⟨I,v,w (by simp),w (by simp)⟩
  · intro f i j e
    by_contra ne
    obtain ⟨I,d,⟨a,rfl⟩,⟨b,rfl⟩⟩ := f i j ne
    have v := ((Te.dl (X := hm x) (I := I)).mp d).injective
    exact ne (congrArg I (v (by simp [hm,e])))

theorem exchangeSign (x : Fin n → E r) (I : Fin (r+1) → Fin n) (a : Fin n)
    (h : (Hm x I).det ≠ 0) :
    ∃ i, 0 < (Hm x I).det * (Hm x (Function.update I i a)).det := by
  have u := congrFun (cr (hm x) I a) (Fin.last r)
  rw [Finset.sum_apply] at u
  simp [hm,Md] at u
  by_contra! z
  have b := Finset.sum_nonpos (s := Finset.univ) fun i _ => z i
  rw [← Finset.mul_sum] at b
  have e : (Hm x I).det = ∑ i, (Hm x (Function.update I i a)).det := u
  rw [← e] at b
  exact (mul_self_pos.mpr h).not_ge b
end
end PG.Arith
