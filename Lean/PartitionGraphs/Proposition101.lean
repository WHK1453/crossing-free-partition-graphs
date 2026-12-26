import PartitionGraphs.GraphDecision
namespace PG.Arith
noncomputable section
open Finset

def ranks (n k : ℕ) := Icc 3 (min (n - 2) (k.choose 2))
def failures (n k : ℕ) := (ranks n k).filter fun r => universal r n k = false
def rho (n k : ℕ) : WithTop ℕ := (failures n k).inf fun r => (r : WithTop ℕ)
def band (d k : ℕ) := Ico (k+1) (3 * 2^(d-2) - 1)
def bandRho (d k : ℕ) : WithTop ℕ := (band d k).inf fun n => rho n k

theorem proposition101 {n k : ℕ} (a : 2 ≤ k) (b : k < n) (d : ℕ) :
    Al d n k ↔ (d : WithTop ℕ) < rho n k := by
  let _ : NeZero n := ⟨by omega⟩
  rw [rho,Finset.lt_inf_iff (show (d : WithTop ℕ) < ⊤ from WithTop.coe_lt_top d)]
  simp only [failures,ranks,mem_filter,mem_Icc]
  constructor
  · intro h r hr
    by_contra! u
    have c := (universal_iff r n k).mpr (t1 (WithTop.coe_le_coe.mp u) h)
    exact Bool.false_ne_true (hr.2.symm.trans c)
  · intro h
    rcases t3 a b with all | ⟨r,lo,hi,q⟩
    · exact all d
    · apply (q d).mpr
      apply WithTop.coe_lt_coe.mp
      apply h r
      refine ⟨⟨lo,hi⟩,?_⟩
      exact Bool.eq_false_iff.mpr fun t => (lt_irrefl r) ((q r).mp ((universal_iff r n k).mp t))

theorem proposition101_band (d k : ℕ) (a : 2 ≤ k) :
    (∀ n, k < n → n < 3 * 2^(d-2) - 1 → Al d n k) ↔ (d : WithTop ℕ) < bandRho d k := by
  rw [bandRho,Finset.lt_inf_iff (show (d : WithTop ℕ) < ⊤ from WithTop.coe_lt_top d)]
  simp only [band,mem_Ico]
  exact ⟨fun h n t => (proposition101 a t.1 d).mp (h n t.1 t.2),
    fun h n b c => (proposition101 a b d).mpr (h n ⟨b,c⟩)⟩

theorem threshold_expanded (d n k : ℕ) (a : 2 ≤ k) (b : k < n) :
    (∀ S : Finset (Fin d → ℝ), S.card = n → (G S k).Connected) ↔
      (d : WithTop ℕ) < rho n k := proposition101 a b d
end
end PG.Arith
