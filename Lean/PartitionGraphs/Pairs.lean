import PartitionGraphs.Te4
import PartitionGraphs.Codes
namespace PG.Arith
noncomputable section
open MvPolynomial Code
variable {n d : ℕ}
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Vars (n d : ℕ) := Fin n × Fin d
def points (x : Vars n d → ℝ) (i : Fin n) (j : Fin d) := x (i,j)
def apart (x : Fin n → E d) (A B : Block n) := Disjoint (hu (A.image x)) (hu (B.image x))

theorem sqZero {ι : Type} [Fintype ι] (f : ι → ℝ) : ∑ i, f i ^ 2 = 0 ↔ f = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [funext_iff]

abbrev injCode (n d : ℕ) : Code (Vars n d) :=
  all fun i : Fin n => all fun j : Fin n =>
    if i = j then trivialCode _ else Code.ne (∑ k : Fin d, (X (i,k)-X (j,k))^2)

theorem satInj (x : Vars n d → ℝ) : (injCode n d).Sat x ↔ Function.Injective (points x) := by
  simp only [injCode, satAll]
  have u (i j : Fin n) :
      aeval x (∑ k : Fin d, (X (i,k)-X (j,k) : Expr (Vars n d))^2) = 0 ↔ points x i = points x j := by
    simpa [map_sum, points, sub_eq_zero] using (sqZero (points x i - points x j))
  constructor
  · intro h i j e
    by_contra q
    have r := h i j
    simp only [q, ↓reduceIte, satNe, ne_eq, u] at r
    exact r e
  · intro h i j
    split
    · exact satTriv x
    · exact (satNe _ _).mpr fun a => by have := h ((u i j).mp a); contradiction

def score (n d : ℕ) (i : Fin n) : Expr (Vars n d ⊕ Option (Fin d)) :=
  (∑ j, X (.inr (some j)) * X (.inl (i,j))) - X (.inr none)

abbrev sepCode (d : ℕ) (A B : Block n) : Code (Vars n d) :=
  bind (both (all fun i : A => pos (-score n d i)) (all fun i : B => pos (score n d i)))

theorem dot (f : E d →ₗ[ℝ] ℝ) (x : E d) :
    ∑ j, f (Pi.single j 1) * x j = f x := by
  have a : x = ∑ j, x j • (Pi.single j 1 : E d) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [a, map_sum]
  simp [mul_comm]

theorem satSep (x : Vars n d → ℝ) (A B : Block n) :
    (sepCode d A B).Sat x ↔ apart (points x) A B := by
  simp only [sepCode, satBind, satBoth, satAll, satPos,map_neg, score, map_sub,map_sum,map_mul,
    aeval_X,Sum.elim_inr,Sum.elim_inl, neg_pos, sub_neg,sub_pos]
  constructor
  · rintro ⟨y,u,v⟩
    apply Sp.dj
    let f : E d →ₗ[ℝ] ℝ := ∑ j : Fin d, y (some j) • LinearMap.proj j
    refine ⟨f,y none,?_,?_⟩
    · intro p hp
      obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hp
      simpa [f,points,LinearMap.sum_apply] using u ⟨i,h⟩
    · intro p hp
      obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hp
      simpa [f,points,LinearMap.sum_apply] using v ⟨i,h⟩
  · intro a
    obtain ⟨f,r,u,v⟩ := hb a
    refine ⟨fun j => j.elim r (fun t => f (Pi.single t 1)),?_,?_⟩
    · intro i
      exact (dot f (points x i)).trans_lt (u _ (Finset.mem_image_of_mem _ i.property))
    · intro i
      exact (v _ (Finset.mem_image_of_mem _ i.property)).trans_eq (dot f (points x i)).symm

abbrev meetCode (d : ℕ) (A B : Block n) : Code (Vars n d) :=
  bind (τ := Fin n) (both (Code.ne (∑ i : Fin n, X (.inr i)^2))
    (both (all fun i : Fin n => both
      (if i ∈ A then trivialCode _ else nn (-X (.inr i)))
      (if i ∈ B then trivialCode _ else nn (X (.inr i))))
    (both (atom (∑ i : Fin n, X (.inr i)))
      (all fun j : Fin d => atom (∑ i : Fin n, X (.inr i) * X (.inl (i,j)))))))

theorem satMeet (x : Vars n d → ℝ) (A B : Block n) :
    (meetCode d A B).Sat x ↔ Te.Dd (points x) A B := by
  simp only [meetCode,satBind,satBoth,satNe,satAll,satAtom,map_sum,map_pow,map_mul,aeval_X,
    Sum.elim_inr,Sum.elim_inl,ne_eq,sqZero,Te.Dd,Te.hs]
  apply exists_congr
  intro c
  have u (i : Fin n) :
      ((if i ∈ A then trivialCode _ else nn (-X (.inr i))).Sat (Sum.elim x c) ∧
       (if i ∈ B then trivialCode _ else nn (X (.inr i))).Sat (Sum.elim x c)) ↔
       (0 < c i → i ∈ A) ∧ (c i < 0 → i ∈ B) := by
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [a,b, satNn]
  simp only [u]
  rw [and_comm (a := ∑ i, c i = 0)]
  simp [funext_iff, Finset.sum_apply, points]
end
end PG.Arith
