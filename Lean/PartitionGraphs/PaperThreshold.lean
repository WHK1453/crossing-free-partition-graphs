import PartitionGraphs.PaperCount
import PartitionGraphs.PaperFilter
import PartitionGraphs.FrameAlgorithm
namespace PG.Arith
noncomputable section
open Finset Te
open scoped Classical
variable {r q : ℕ}
set_option maxHeartbeats 2000000

def initial (w : Word r (r+1+q)) :=
  w (Fin.castAdd q) = rationalSign ((-1:ℚ)^r) ∧
  (∀ i j, i ≠ j → ∃ I, w I ≠ none ∧ i ∈ Set.range I ∧ j ∈ Set.range I) ∧
  cofactorCheck w

theorem realizedScreen (y : Fin q × Fin r → ℝ) :
    initial (signs (chartPoints y)) ↔ screen (signs (chartPoints y)) ∧
      supportFilter (signs (chartPoints y)) := by
  have f := filterSound (chartPoints y)
  refine ⟨fun h => ⟨⟨h.1,h.2.1,?_⟩,f⟩, fun h => ⟨h.1.1,h.1.2.1,cofactorSound _⟩⟩
  intro I i a
  have b := (active _).mp i
  obtain ⟨j,h⟩ := exchangeSign _ _ a b
  exact ⟨j,(sameDir b).mpr h⟩

theorem realizedPatterns (y : Fin q × Fin r → ℝ) (h : initial (signs (chartPoints y))) :
    circuitPattern (signs (chartPoints y)) = matroidPattern (signs (chartPoints y)) := by
  have j := (screenExact y).mp ((realizedScreen y).mp h).1
  have z : (Hm (chartPoints y) (Fin.castAdd q)).det ≠ 0 := by
    rw [frameDet]; exact pow_ne_zero _ (by norm_num)
  funext A B
  exact Bool.eq_iff_iff.mpr (((circuitRealizes _ z j).2 A B).trans ((realizesPattern _ z j).2 A B).symm)

def paperB (r q k : ℕ) := (univ : Finset (SmallWord r (r+1+q))).filter fun w =>
  initial (expandWord w) ∧ matrixFail (indexGraph (circuitPattern (expandWord w)) k)

theorem accepted_iff (k : ℕ) (w : SmallWord r (r+1+q)) :
    w ∈ paperB r q k ∧ 0 < formula10 w ↔ goodWord r q k w := by
  simp only [paperB,mem_filter,mem_univ,true_and,goodWord,count_positive_iff]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨y,rfl⟩ := (testValue_iff w).mp h
    rw [expandSigns] at a b ⊢
    rw [realizedPatterns y a] at b
    exact ⟨((realizedScreen y).mp a).1,((realizedScreen y).mp a).2,b,h⟩
  · rintro ⟨a,b,c,h⟩
    obtain ⟨y,rfl⟩ := (testValue_iff w).mp h
    rw [expandSigns] at a b c ⊢
    have e := (realizedScreen y).mpr ⟨a,b⟩
    rw [realizedPatterns y e]
    exact ⟨⟨e,c⟩,h⟩

def rankSum (r q k : ℕ) : ℚ := ∑ w ∈ paperB r q k, formula10 w

theorem rankSum_pos (r q k : ℕ) :
    0 < rankSum r q k ↔ ∃ w, goodWord r q k w := by
  have h (w : SmallWord r (r+1+q)) (_ : w ∈ paperB r q k) : 0 ≤ formula10 w := by
    obtain ⟨n,e⟩ := formula10_nat w
    rw [e]; positivity
  simp_rw [← accepted_iff]
  exact sum_pos_iff_of_nonneg h

def formula11 (n k : ℕ) : WithTop ℕ :=
  ((ranks n k).filter fun r => 0 < rankSum r (n-(r+1)) k).inf fun r => (r : WithTop ℕ)

theorem threshold_eq (n k : ℕ) : formula11 n k = frameRho n k := by
  simp only [formula11,frameRho,rankSum_pos]

theorem paper101 {n k : ℕ} (a : 2 ≤ k) (b : k < n) (d : ℕ) :
    Al d n k ↔ (d : WithTop ℕ) < formula11 n k := by
  rw [threshold_eq]; exact fixed101 a b d

theorem paperBand (d k : ℕ) (a : 2 ≤ k) :
    (∀ n, k < n → n < 3 * 2^(d-2) - 1 → Al d n k) ↔
    (d : WithTop ℕ) < (band d k).inf (fun n => formula11 n k) := by
  simp only [threshold_eq]; exact fixedBand d k a
end
end PG.Arith
