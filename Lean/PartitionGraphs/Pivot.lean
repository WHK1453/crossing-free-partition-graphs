import PartitionGraphs.ArithImports
import PartitionGraphs.Inertia
namespace PG.Arith
variable {ι R V : Type} [CommRing R] [DecidableEq ι]
abbrev Tab (ι R : Type) := ι → ι → R
def pivot (M : Tab ι R) (i j : ι) := M i i + M i j + M j i + M j j
def move (M : Tab ι R) (i j : ι) : Tab ι R := fun k l =>
  let a := pivot M i j
  if k = i then (if l = i then a else 0) else
  if l = i then 0 else a * (a * M k l - (M k i + M k j) * (M l i + M l j))
def findPivot (order : List (ι × ι)) (sign : R → ℤ) (s : Finset ι) (M : Tab ι R) :=
  order.find? fun p => decide (p.1 ∈ s ∧ p.2 ∈ s ∧ sign (pivot M p.1 p.2) ≠ 0)
def diagonalize (order : List (ι × ι)) (sign : R → ℤ) : ℕ → Finset ι → Tab ι R → Tab ι R
  | 0, _, M => M
  | n+1,s,M => match findPivot order sign s M with
    | none => M
    | some (i,j) => diagonalize order sign n (s.erase i) (move M i j)

variable [Fintype ι] [AddCommGroup V] [Module ℝ V]
variable (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ V)
theorem changeBasis (i j : ι) (a : ℝ) (ha : a ≠ 0) :
    ∃ c : Module.Basis ι ℝ V, ∀ k, c k = if k = i then b i + b j else
      a • b k - B (b k) (b i + b j) • (b i + b j) := by
  let v := b i + b j
  let f : ι → V := fun k => if k = i then v else a • b k - B (b k) v • v
  let S := Submodule.span ℝ (Set.range f)
  have mem (k) : f k ∈ S := Submodule.subset_span (Set.mem_range_self k)
  have u : v ∈ S := by simpa [f] using mem i
  have d (k) (h : k ≠ i) : b k ∈ S := by
    apply (S.smul_mem_iff ha).mp
    have x := mem k
    simp only [f, h, ↓reduceIte] at x
    simpa using S.add_mem x (S.smul_mem (B (b k) v) u)
  have z : ⊤ ≤ S := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    by_cases h : k = i
    · subst k
      by_cases e : j = i
      · subst j
        apply (S.smul_mem_iff (show (2 : ℝ) ≠ 0 by norm_num)).mp
        rw [two_smul]; exact u
      · simpa [v] using S.sub_mem u (d j e)
    · exact d k h
  exact ⟨basisOfTopLeSpanOfCardEqFinrank f z (Module.finrank_eq_card_basis b).symm,
    fun k => by rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩

def chart (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ V) (s : Finset ι)
    (M : Tab ι R) (φ : R →+* ℝ) :=
  (∀ k l, B (b k) (b l) = φ (M k l)) ∧ ∀ k l, k ∉ s → k ≠ l → B (b k) (b l) = 0

theorem chart.moveStep {B : LinearMap.BilinForm ℝ V} {b : Module.Basis ι ℝ V}
    {s : Finset ι} {M : Tab ι R} {φ : R →+* ℝ}
    (h : chart B b s M φ) (sym : ∀ x y, B x y = B y x)
    (i j : ι) (_hi : i ∈ s) (hj : j ∈ s) (a : φ (pivot M i j) ≠ 0) :
    ∃ c : Module.Basis ι ℝ V, chart B c (s.erase i) (move M i j) φ := by
  let v := b i + b j
  have e : φ (pivot M i j) = B v v := by simp only [pivot, map_add, ← h.1, v, LinearMap.add_apply]; ring
  obtain ⟨c,hc⟩ := changeBasis B b i j (B v v) (e ▸ a)
  have r (k l) : B (c k) (c l) = φ (move M i j k l) := by
    rw [hc,hc]
    unfold move
    by_cases u : k = i <;> by_cases w : l = i <;>
      simp only [u,w,↓reduceIte, map_zero, map_mul, map_sub, e, map_add, ← h.1,
        LinearMap.sub_apply, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, v] <;>
      (try simp only [sym (b i) (b l), sym (b j) (b l)]) <;> ring
  refine ⟨c,r,?_⟩
  intro k l n t
  rw [r]
  by_cases u : k = i
  · subst k; simp [move, Ne.symm t]
  by_cases w : l = i
  · simp [move,u,w]
  have g : k ∉ s := fun g => n (Finset.mem_erase.mpr ⟨u,g⟩)
  have kj : k ≠ j := fun f => g (f ▸ hj)
  simp [move, u, w, ← h.1, h.2 k l g t, h.2 k i g u, h.2 k j g kj]
end PG.Arith
