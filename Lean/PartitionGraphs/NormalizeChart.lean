import PartitionGraphs.Screen
namespace PG.Arith
open Finset
noncomputable section
variable {r q : ℕ}

def normal (b : AffineBasis (Fin (r+1)) ℝ (E r)) : E r →ᵃ[ℝ] E r :=
  AffineMap.pi fun i : Fin r => b.coord i.succ

theorem normalInj (b : AffineBasis (Fin (r+1)) ℝ (E r)) : Function.Injective (normal b) := by
  intro x y e
  have h (i : Fin r) : b.coord i.succ x = b.coord i.succ y := congrFun e i
  apply b.ext_elem
  intro i
  cases i using Fin.cases with
  | succ i => exact h i
  | zero =>
    have a := b.sum_coord_apply_eq_one x
    have c := b.sum_coord_apply_eq_one y
    rw [Fin.sum_univ_succ] at a c
    simp_rw [h] at a
    exact add_right_cancel (a.trans c.symm)

set_option maxHeartbeats 650000
theorem normalizeChart (k : ℕ) (S : Finset (E r)) (a : S.card = r+1+q)
    (z : affineSpan ℝ (S : Set (E r)) = ⊤) :
    ∃ y : Fin q × Fin r → ℝ, Function.Injective (chartPoints y) ∧
    Nonempty (G S k ≃g G (univ.image (chartPoints y)) k) := by
  classical
  obtain ⟨T,s,b,e⟩ := AffineBasis.exists_affine_subbasis z
  have fin := S.finite_toSet.subset s
  let _ := fin.fintype
  have c : Fintype.card T = r+1 := by
    rw [show r+1 = Module.finrank ℝ (E r)+1 by simp]
    exact b.ind'.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp b.tot'
  let B := b.reindex (Fintype.equivFinOfCardEq c)
  let A := univ.image B
  have j : A ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    change b _ ∈ S
    rw [e]
    exact s (Subtype.property _)
  have m : A.card = r+1 := by
    rw [show A = univ.image B from rfl,card_image_of_injective _ (show Function.Injective (⇑B) from B.ind'.injective),card_univ,Fintype.card_fin]
  have n : (S \ A).card = q := by rw [card_sdiff_of_subset j,a,m];omega
  let H := (Fintype.equivFinOfCardEq (show Fintype.card ↥(S \ A) = q by simpa using n)).symm
  let t (i : Fin q) : E r := (H i).val
  let y (p : Fin q × Fin r) := normal B (t p.1) p.2
  have u (i : Fin (r+1)) : chartPoints y (Fin.castAdd q i) = normal B (B i) := by
    ext l
    change _ = B.coord l.succ (B i)
    rw [AffineBasis.coord_apply]
    cases i using Fin.cases with
    | zero => simp [chartPoints,chartP]
    | succ i => by_cases v : i = l <;> simp [chartPoints,chartP,v,eq_comm]
  have v (i : Fin q) : chartPoints y (Fin.natAdd (r+1) i) = normal B (t i) := by
    ext l
    simp [chartPoints,chartP,y]
  have im : univ.image (chartPoints y) = S.image (normal B) := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      cases i using Fin.addCases with
      | left i => exact mem_image.mpr ⟨_,j (mem_image_of_mem B (mem_univ i)),(u i).symm⟩
      | right i => exact mem_image.mpr ⟨_,(mem_sdiff.mp (H i).property).1,(v i).symm⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      by_cases h : x ∈ A
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨_,mem_univ _,u i⟩
      obtain ⟨i,hi⟩ := H.surjective ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩
      exact mem_image.mpr ⟨_,mem_univ _,(v i).trans (congrArg (normal B) (congrArg Subtype.val hi))⟩
  have w (D : Finset (E r)) : hu (D.image (normal B)) = normal B '' hu D := by
    rw [hu,coe_image,hu,AffineMap.image_convexHull]
  refine ⟨y,?_,?_⟩
  · apply Set.injOn_univ.mp
    rw [← Finset.coe_univ]
    apply card_image_iff.mp
    rw [im,card_image_of_injective _ (normalInj B),card_univ,Fintype.card_fin,a]
  · rw [im]
    apply Te.ig (φ := normal B) k (fun _ _ _ _ u => normalInj B u)
    · intro C D _ _ h
      rw [w,w]
      exact Set.disjoint_image_of_injective (normalInj B) h
    · intro C D _ _ h
      rw [w,w] at h
      exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp h (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
end
end PG.Arith
