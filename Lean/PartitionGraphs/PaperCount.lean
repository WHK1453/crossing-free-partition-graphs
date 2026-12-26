import PartitionGraphs.SortedWords
namespace PG.Arith
noncomputable section
open MvPolynomial Filter Topology Finset Te
open scoped Classical
set_option maxHeartbeats 1800000
variable {m L r q : ℕ} {ι : Type} [Fintype ι]

theorem arNeg (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L) (f : Poly m Bi) :
    arSig (symRule p h l) (-f) = - arSig (symRule p h l) f := by
  obtain ⟨c,a,b⟩ := ((arSig_sound p h l (-f)).and (arSig_sound p h l f)).exists
  obtain ⟨t,u,v⟩ := (a.and b).exists
  let R := sys p h l t
  let _ := IsArtinianRing.of_finite ℝ R.Alg
  let _ := Fintype.ofFinite (Pt R.Alg)
  rw [← u, ← v, map_neg,map_neg,hermiteSignature,hermiteSignature,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_neg]
  simp only [sgn,neg_pos,neg_neg_iff_pos]
  split_ifs <;> first | norm_num; done | linarith

def subsetWeight (s : ι → Bool) (D : Finset ι) : ℤ := ∏ i ∈ D, if s i then (1 : ℤ) else -1

omit [Fintype ι] in
theorem extractSigns (p : Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L)
    (s : ι → Bool) (f : ι → Poly m Bi) (D : Finset ι) (g : Poly m Bi) :
    arSig (symRule p h l) (g * ∏ i ∈ D, if s i then f i else -f i) =
    subsetWeight s D * arSig (symRule p h l) (g * ∏ i ∈ D, f i) := by
  induction D using Finset.induction_on generalizing g with
  | empty => simp [subsetWeight]
  | @insert i D hi ih =>
    unfold subsetWeight at *
    rw [prod_insert hi,prod_insert hi,prod_insert hi,← mul_assoc,← mul_assoc]
    cases e : s i
    · simp only [Bool.false_eq_true,ite_false]
      have eq (v : Poly m Bi) : g * (-f i) * v = -(g * f i * v) := by ring
      rw [eq,arNeg,ih]; ring
    · simp only [ite_true,ih,one_mul]

def delta (w : SmallWord r (r+1+q)) (i : Active w) :=
  (frame (chartP r q) (activeRow w i)).det
def inactiveDelta (w : SmallWord r (r+1+q)) (i : Inactive w) :=
  (frame (chartP r q) (zeroRow w i)).det
def paperP (w : SmallWord r (r+1+q)) := barrier (delta w) (inactiveDelta w)
theorem paperDegree (w : SmallWord r (r+1+q)) :
    (paperP w).totalDegree < exponent r q := by
  exact barrierDegree _ _ (fun i => minorDegree _ chartDegree (activeRow w i))
    (fun i => minorDegree _ chartDegree (zeroRow w i))
    ((Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq familySize)
    (Nat.choose_pos (by omega))

theorem paperSetup (w : SmallWord r (r+1+q)) :
    Setup (val (toReal (paperP w))) (fun i => val (toReal (widen (signPoly w i)))) (exponent r q) := by
  have a := barrierSetup (delta w) (inactiveDelta w) (L := exponent r q)
    ⟨r*(r+1+q).choose (r+1)+2,by unfold exponent; ring⟩ (by unfold exponent; omega)
  rcases a with ⟨b,_,c,d,e,f⟩
  refine ⟨b,fun _ => val_cont _,c,?_,e,f⟩
  intro x i z
  apply d x i
  unfold signPoly oriented at z
  split at z
  · exact z
  · simpa only [evalReal,widen,map_neg,neg_eq_zero,delta] using z

def formula10 (w : SmallWord r (r+1+q)) : ℚ :=
  let h := paperDegree w
  let l : 1 < exponent r q := by unfold exponent; omega
  let U := symRule (paperP w) h l
  let H := fixedCut (paperP w) h l
  ((∑ D ∈ (univ : Finset (Active w)).powerset,
    let Q := ∏ i ∈ D, up (widen (delta w i))
    subsetWeight (direction w) D * (arSig U Q + arSig U (H * Q)) : ℤ) : ℚ) /
    2 ^ (Fintype.card (Active w) + 1)

theorem formula10_eq (w : SmallWord r (r+1+q)) :
    formula10 w = fixedCount (paperP w) (fun i => widen (signPoly w i))
      (paperDegree w) (by unfold exponent; omega) := by
  unfold formula10 fixedCount fixedSum
  dsimp only
  congr 2
  apply sum_congr rfl
  intro D _
  let f := fun i => up (widen (delta w i))
  have eq (i) : up (widen (signPoly w i)) = if direction w i then f i else -f i := by
    cases e : direction w i <;> simp [signPoly,oriented,up,widen,delta,f,e]
  simp only [eq,mul_add]
  have u := extractSigns _ (paperDegree w) (by unfold exponent; omega) (direction w) f D 1
  rw [one_mul,one_mul] at u
  rw [u,extractSigns]

theorem formula10_nat (w : SmallWord r (r+1+q)) : ∃ n : ℕ, formula10 w = n := by
  rw [formula10_eq]
  obtain ⟨_,_,e⟩ := (fixedExact _ _ (paperDegree w) (by unfold exponent;omega) (paperSetup w)).exists
  exact e

theorem formula10_iff (w : SmallWord r (r+1+q)) :
    0 < formula10 w ↔ ∃ y : Fin q × Fin r → ℝ, smallSigns (chartPoints y) = w := by
  rw [formula10_eq,fixedCorrect _ _ _ _ (paperSetup w)]
  have a (y : Fin q × Fin r → ℝ) :
      ((∀ i, 0 < aeval y (signPoly w i)) ∧ ∀ i, aeval y (inactiveDelta w i) = 0) ↔
      smallSigns (chartPoints y) = w := by
    rw [← smallMatch]
    simp only [inactiveDelta,minorVal]
    apply and_congr_left'
    apply forall_congr'
    intro i
    unfold signPoly oriented
    split <;> simp [minorVal] <;> rfl
  simp_rw [← a]
  constructor
  · rintro ⟨x,u,b⟩
    rw [paperP,barrierVal,add_eq_zero_iff_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _),
      sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at b
    refine ⟨x ∘ (idx _ ∘ some),?_,?_⟩
    · simpa only [evalReal,widen,aeval_rename] using u
    · intro i
      simpa only [evalReal,widen,aeval_rename] using sq_eq_zero_iff.mp (b.1 i (mem_univ _))
  · rintro ⟨y,u,v⟩
    let z := ∏ i, aeval y (delta w i)
    have nz : z ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i _ e
      have t := u i
      unfold delta at e
      unfold signPoly oriented at t
      split at t <;> simp [e] at t
    let x : Space (Fintype.card (Option (Fin q × Fin r))) := fun k =>
      ((idx _).symm k).elim z⁻¹ y
    have b (p : Expr (Fin q × Fin r)) : val (toReal (widen p)) x = aeval y p := by
      rw [evalReal,widen,aeval_rename]
      rw [show x ∘ (idx _ ∘ some) = y by ext i; simp [x]]
    refine ⟨x,fun i => by rw [b]; exact u i,?_⟩
    have xx : x (idx _ none) = z⁻¹ := by simp [x]
    rw [paperP,barrierVal,xx]
    simp only [b,v,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    rw [inv_mul_cancel₀ nz]; norm_num

theorem count_positive_iff (w : SmallWord r (r+1+q)) :
    0 < formula10 w ↔ 0 < testValue w := (formula10_iff w).trans (testValue_iff w).symm
end
end PG.Arith
