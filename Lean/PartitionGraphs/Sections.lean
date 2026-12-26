import PartitionGraphs.Positive
import PartitionGraphs.Re7
namespace PG.Sections
open Finset Vi
noncomputable section

def v (i : ℕ) : E 3 := ![(i:ℝ),0,1]
def cut (a : ℝ) : E 3 →ₗ[ℝ] ℝ := a • LinearMap.proj 2 - LinearMap.proj 0
theorem cv (a : ℝ) (i : ℕ) : cut a (v i) = a - i := by simp [cut,v]

theorem valid {P : Finset (Finset ℕ)} (h : Re.Iv 4 5 P) : Ok v (range 5) 4 P := by
  refine ⟨h.a,?_,?_,h.d⟩
  · have o : ∀ A ∈ P, ∀ B ∈ P, (∀ x ∈ A, ∀ y ∈ B, x < y) → Sc v A B := by
      intro A a B b r
      let m := A.max' (h.a A a)
      refine ⟨cut (m + 1/2),fun x hx => ?_,fun y hy => ?_⟩
      · rw [cv]
        have t : (x : ℝ) ≤ m := by exact_mod_cast A.le_max' x hx
        linarith
      · rw [cv]
        have t : (m : ℝ) + 1 ≤ y := by exact_mod_cast r m (A.max'_mem _) y hy
        linarith
    intro A a B b n
    exact (h.b A a B b n).elim (o A a B b) (fun t => (o B b A a (fun x hx y hy => t y hy x hx)).s)
  · ext i
    rw [mem_biUnion,mem_range,h.c]
    rfl

def P := Re.Pc 5 1 2 3
def Q := Re.Pc 5 1 2 4
def R := Re.Pc 5 1 3 4
def D := Re.Pc 5 2 3 4

theorem relay : PositivePath v (LinearMap.proj 2) (range 5) 4 P D ∧
    MoveAt 3 P Q ∧ MoveAt 2 Q R ∧ MoveAt 1 R D ∧
    ∀ i : ℕ, i = 3 ∨ i = 4 → ¬ Sc v ({0,i} : Finset ℕ) {1} := by
  have a : Ok v (range 5) 4 P := valid (Re.pcv (by decide) (by decide) (by decide) (by decide))
  have b : Ok v (range 5) 4 Q := valid (Re.pcv (by decide) (by decide) (by decide) (by decide))
  have c : Ok v (range 5) 4 R := valid (Re.pcv (by decide) (by decide) (by decide) (by decide))
  have d : Ok v (range 5) 4 D := valid (Re.pcv (by decide) (by decide) (by decide) (by decide))
  have x : MoveAt 3 P Q := ⟨{{0},{1}},{4},{2},by decide,by decide,by decide,by decide⟩
  have y : MoveAt 2 Q R := ⟨{{0},{4}},{3},{1},by decide,by decide,by decide,by decide⟩
  have z : MoveAt 1 R D := ⟨{{3},{4}},{2},{0},by decide,by decide,by decide,by decide⟩
  refine ⟨.head ⟨a,b,3,one_pos,x⟩ (.head ⟨b,c,2,one_pos,y⟩ (.single ⟨c,d,1,one_pos,z⟩)),x,y,z,?_⟩
  rintro i h ⟨f,u,w⟩
  have r := u 0 (by simp)
  have s := u i (by simp)
  have t := w 1 (by simp)
  have e : (i:ℝ) • v 1 = ((i:ℝ)-1) • v 0 + v i := by
    funext j
    fin_cases j <;> simp [v]
  have g := congrArg f e
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at g
  rcases h with rfl|rfl <;> norm_num at g <;> linarith

def a : E 3 := ![0,0,1]
def b : E 3 := ![2,0,1]
def c : E 3 := ![1,1,-1]
theorem ray : Sc id {b,c} {a} ∧ Sc id {a,b} {c} ∧
    (∀ x : E 3, x ∈ K id {b,c} ∧ x 2 = 1 ↔ ∃ t : ℝ, 0 ≤ t ∧ x = b + t • (b+c)) ∧
    (∀ x : E 3, x ∈ K id {c} → x 2 ≤ 0) := by
  refine ⟨⟨-cut 1,?_,?_⟩,⟨LinearMap.proj 2,?_,?_⟩,?_,?_⟩
  · simp [cut,b,c]
  · simp [cut,a]
  · simp [a,b]
  · simp [c]
  · intro x
    constructor
    · rintro ⟨h,e⟩
      obtain ⟨s,t,_,ht,r⟩ := k2 h
      change x = s • b + t • c at r
      rw [r] at e
      simp [b,c] at e
      refine ⟨t,ht,?_⟩
      rw [r,show s = 1+t by linarith,add_smul,one_smul,smul_add,add_assoc]
    · rintro ⟨t,ht,rfl⟩
      refine ⟨ka (ki (by simp : b ∈ ({b,c} : Finset (E 3))))
        (ks ht (ka (ki (by simp [b,c])) (ki (by simp [b,c])))),?_⟩
      simp [b,c]
  · intro x h
    obtain ⟨t,ht,rfl⟩ := k1 h
    simpa [c] using ht

def signs (x : ℝ) : ℤ × ℤ :=
  (if 0 < -x then 1 else if -x = 0 then 0 else -1,
   if 0 < 1-x then 1 else if 1-x = 0 then 0 else -1)

theorem appendixB (x : ℝ) :
    (signs x = (1,1) ↔ x < 0) ∧ (signs x = (0,1) ↔ x = 0) ∧
    (signs x = (-1,1) ↔ 0 < x ∧ x < 1) ∧ (signs x = (-1,0) ↔ x = 1) ∧
    (signs x = (-1,-1) ↔ 1 < x) ∧
    (({(0:ℝ),1,x} : Finset ℝ).card = 3 ↔ x ≠ 0 ∧ x ≠ 1) := by
  have h : ({(0:ℝ),1,x} : Finset ℝ).card = 3 ↔ x ≠ 0 ∧ x ≠ 1 := by
    by_cases e : x = 0
    · subst x; norm_num
    by_cases f : x = 1
    · subst x; norm_num
    rw [card_insert_of_notMem (by simp [Ne.symm e]), card_pair (Ne.symm f)]
    exact iff_of_true rfl ⟨e,f⟩
  simp only [h,iff_self,and_true,signs,Prod.mk.injEq]
  split_ifs <;> norm_num <;> grind
theorem dimension : Nat.choose 3 2 = 3 ∧ 2*1*3+4 = 10 ∧ (10-1)^2 = 81 := by decide
end
end PG.Sections
