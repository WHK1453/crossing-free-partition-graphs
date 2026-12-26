import PartitionGraphs.Weights
import PartitionGraphs.Re6

namespace PG.Lines
noncomputable section
open Finset
def A (i : Fin 6) := pa 4 12 q col i.val
def S := (range 12).image (pt 4 q)
def apex : E 4 := Pi.single 3 1

theorem example13 : (insert apex S).card = 13 ∧ ¬(G (insert apex S) 6).Connected ∧
    ∀ Q, ¬(G (insert apex S) 6).IsIsolated Q := by
  have t : ∀ i, i < 12 → col i < 6 := by unfold col; omega
  have u : univ.biUnion A = S := by
    ext x
    rw [mem_biUnion,S,mem_image]
    constructor
    · rintro ⟨j,_,h⟩
      obtain ⟨i,l,_,r⟩ := pa_mem.1 h
      exact ⟨i,mem_range.2 l,r⟩
    · rintro ⟨i,l,rfl⟩
      exact ⟨⟨col i,t i (mem_range.1 l)⟩,mem_univ _,pa_mem.2 ⟨i,mem_range.1 l,rfl,rfl⟩⟩
  have a : ∀ i : Fin 6, 1 < (A i).card := by
    have h := pairs
    simp only [List.all_eq_true,List.mem_range] at h
    exact fun i => tw_s (by decide : 3 ≤ 4) (h i i.isLt)
  obtain ⟨b,s,n⟩ := ck_s (by decide : 3 ≤ 4) (tb0 3 T) pass
  have z := iso' 6 (Fintype.card_fin 6) A (fun i => n i i.isLt)
    (fun i j ne => s i i.isLt j j.isLt (fun e => ne (Fin.ext e))) (by
      intro i j ne x hx _
      obtain ⟨l,hl,e,rfl⟩ := pa_mem.1 hx
      obtain ⟨v,hv,d,w⟩ := b l hl j j.isLt (by rw [e]; exact fun f => ne (Fin.ext f))
      exact ⟨⟨v,hv⟩,fun f => d (congrArg Fin.val f),w⟩) ⟨0,1,by decide,a _,a _⟩
  rw [u] at z
  obtain ⟨l,P,_,e,_,isoP,_⟩ := z
  have out : apex ∉ affineSpan ℝ (S : Set (E 4)) := by
    intro m
    have g : affineSpan ℝ (S : Set (E 4)) ≤
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)).toAffineSubspace := by
      rw [affineSpan_le]
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.1 (mem_coe.1 hy)
      show pt 4 q i 3 = 0
      simp [pt,q,tb]
    have f : apex 3 = 0 := g m
    simp [apex] at f
  refine ⟨?_,p71 6 S apex P (by decide) l isoP (by
    rw [e]
    intro B hB
    obtain ⟨i,_,rfl⟩ := mem_image.1 hB
    exact a i) out⟩
  rw [card_insert_of_notMem (fun h => out (subset_affineSpan ℝ _ (mem_coe.2 h)))]
  unfold S
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  apply Ap.ij_s inj (Subset.refl _) i (mem_coe.1 hi) j (mem_coe.1 hj)
  funext t
  exact congrFun eq ⟨t.val,by omega⟩
end
end PG.Lines
