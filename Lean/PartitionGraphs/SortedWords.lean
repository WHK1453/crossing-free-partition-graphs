import PartitionGraphs.CramerWords
import PartitionGraphs.NormalizeChart
namespace PG.Arith
open Finset Te
noncomputable section
variable {r n q : ℕ}
abbrev Family (r n : ℕ) := ↥(powersetCard (r+1) (univ : Finset (Fin n)))
abbrev SmallWord (r n : ℕ) := Family r n → Option Bool
theorem familySize : Fintype.card (Family r n) = n.choose (r+1) := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

def sorted (I : Family r n) : Row r n :=
  I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2

theorem sorting (J : Row r n) (j : Function.Injective J) :
    ∃ I : Family r n, ∃ e : Equiv.Perm (Fin (r+1)), J = sorted I ∘ e := by
  let I : Family r n := ⟨univ.image J,mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_image_of_injective _ j,card_univ,Fintype.card_fin]⟩⟩
  have h (i) : ∃ k, sorted I k = J i := by
    have a : J i ∈ I.val := mem_image_of_mem _ (mem_univ i)
    rw [← map_orderEmbOfFin_univ I.val (mem_powersetCard.mp I.property).2] at a
    obtain ⟨k,_,u⟩ := mem_map.mp a
    exact ⟨_,u⟩
  choose e g using h
  have inj : Function.Injective e := fun a b w => j ((g a).symm.trans
    ((congrArg (sorted I) w).trans (g b)))
  exact ⟨I,Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj),funext fun i => (g i).symm⟩

def expandWord (w : SmallWord r n) (J : Row r n) : Option Bool :=
  if h : Function.Injective J then
    let I := (sorting J h).choose
    let e := (sorting J h).choose_spec.choose
    if Equiv.Perm.sign e = 1 then w I else (w I).map Bool.not
  else none

def smallSigns (x : Fin n → E r) : SmallWord r n := fun I => signs x (sorted I)

theorem expandSigns (x : Fin n → E r) : expandWord (smallSigns x) = signs x := by
  funext J
  unfold expandWord
  split
  · rename_i h
    let I := (sorting J h).choose
    let e := (sorting J h).choose_spec.choose
    have a : J = sorted I ∘ e := (sorting J h).choose_spec.choose_spec
    have b : (Hm x J).det = (Equiv.Perm.sign e : ℤ) * (Hm x (sorted I)).det := by
      rw [a,← Matrix.det_permute]
      rfl
    change (if Equiv.Perm.sign e = 1 then dir (Hm x (sorted I)).det else
      (dir (Hm x (sorted I)).det).map Bool.not) = dir (Hm x J).det
    rw [b]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with m|m
    · simp [m]
    · simp [m,dir]
      split_ifs <;> simp_all <;> linarith
  · rename_i h
    have a : (Hm x J).det = 0 := by
      by_contra u
      have b := ((Te.dl (I := J) (X := hm x)).mp u).injective
      exact h fun i j eq => b (congrArg (hm x) eq)
    simp [signs,a,dir]

abbrev Active (w : SmallWord r n) := {I // w I ≠ none}
abbrev Inactive (w : SmallWord r n) := {I // w I = none}
def direction (w : SmallWord r n) (i : Active w) := (w i.val).getD false
def activeRow (w : SmallWord r n) (i : Active w) := sorted i.val
def zeroRow (w : SmallWord r n) (i : Inactive w) := sorted i.val

theorem smallMatch (w : SmallWord r n) (x : Fin n → E r) :
    ((∀ i : Active w, if direction w i then 0 < (Hm x (activeRow w i)).det
      else (Hm x (activeRow w i)).det < 0) ∧
    (∀ i : Inactive w, (Hm x (zeroRow w i)).det = 0)) ↔ smallSigns x = w := by
  constructor
  · rintro ⟨a,b⟩
    funext I
    change dir (Hm x (sorted I)).det = _
    cases e : w I with
    | none =>
      have k : (Hm x (sorted I)).det = 0 := b ⟨I,e⟩
      simp [k,dir]
    | some v =>
      have h := a ⟨I,by simp [e]⟩
      cases v <;> simp [direction,activeRow,e] at h
      · simp [dir,h,h.not_gt]
      · simp [dir,h]
  · rintro rfl
    constructor
    · rintro ⟨I,h⟩
      change dir (Hm x (sorted I)).det ≠ none at h
      simp only [direction,activeRow,smallSigns,signs]
      unfold dir at *
      split_ifs <;> simp_all
    · rintro ⟨I,h⟩
      exact of_not_not fun ne => (active _).mpr ne h

def exponent (r q : ℕ) := 2*r*(r+1+q).choose (r+1)+4
def signPoly (w : SmallWord r (r+1+q)) :=
  oriented (chartP r q) (activeRow w) (direction w)
def penalty (w : SmallWord r (r+1+q)) :=
  barrier (signPoly w) (fun i => (frame (chartP r q) (zeroRow w i)).det)

theorem testSpec (w : SmallWord r (r+1+q)) :
    ∃ h : (penalty w).totalDegree < exponent r q,
    0 < fixedCount _ (fun i => widen (signPoly w i)) h (by unfold exponent;omega) ↔
    ∃ y : Fin q × Fin r → ℝ, smallSigns (chartPoints y) = w := by
  have a : Fintype.card (Active w) ≤ (r+1+q).choose (r+1) :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq familySize
  obtain ⟨h,e⟩ := fixedMinor (chartP r q) chartDegree (activeRow w)
    (zeroRow w) (direction w) _ a (Nat.choose_pos (by omega))
  refine ⟨h,e.trans ?_⟩
  exact exists_congr fun y => smallMatch w (chartPoints y)
theorem testDegree (w : SmallWord r (r+1+q)) : (penalty w).totalDegree < exponent r q :=
  (testSpec w).choose
def testValue (w : SmallWord r (r+1+q)) :=
  fixedCount (penalty w) (fun i => widen (signPoly w i)) (testDegree w)
    (by unfold exponent;omega)
theorem integralValue (w : SmallWord r (r+1+q)) : ∃ n : ℕ, testValue w = (n : ℚ) := by
  have b := barrierSetup (signPoly w) (fun i => (frame (chartP r q) (zeroRow w i)).det)
    (L := exponent r q) ⟨r*(r+1+q).choose (r+1)+2, by unfold exponent; ring⟩ (by unfold exponent;omega)
  obtain ⟨_,_,e⟩ := (fixedExact _ _ (testDegree w) (by unfold exponent;omega) b).exists
  exact e
theorem testValue_iff (w : SmallWord r (r+1+q)) :
    0 < testValue w ↔ ∃ y : Fin q × Fin r → ℝ, smallSigns (chartPoints y) = w :=
  (testSpec w).choose_spec
end
end PG.Arith
