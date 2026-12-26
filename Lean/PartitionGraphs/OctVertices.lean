import PartitionGraphs.OctMasks
import PartitionGraphs.Oct12
namespace PG.Oct
open Eight
noncomputable section
set_option maxHeartbeats 1600000
variable {f g : ℕ → ℕ}
theorem validT (h : Legal f) : bt f valid ↔ Cf S 4 (Pf f) := by
  have a : bt f used ↔ Su f := by
    rw [used,allT h]
    unfold Su
    apply forall_congr'
    intro i
    apply forall_congr'
    intro u
    rw [someT]
    exact exists_congr fun j => and_congr_right fun v => tagT h v u
  rw [mask.1,ta,a,tn h,bannedT h]
  exact ⟨fun t => cf_f h t.1 t.2,fun t => ⟨cf_u t,cf_b h t⟩⟩
theorem canonicalT (h : Legal f) : bt f canonical ↔ Cf S 4 (Pf f) ∧ Cn f 8 := by
  rw [mask.2,ta,validT h,orderedM,allT h]
  apply and_congr_right'
  constructor
  · intro a i hi b e
    have x := h i
    have u : b < 3 := by omega
    have v := (allT h _ _).mp (a i hi) b u
    rw [to',tn h,tagT h hi (by omega),someT] at v
    obtain ⟨j,k,t⟩ := v.resolve_left (not_not.mpr e)
    exact ⟨j,k,(tagT h (by omega) (by omega)).mp t⟩
  · intro a i hi
    apply (allT h _ _).mpr
    intro b u
    rw [to',tn h,tagT h hi (by omega),someT]
    by_cases e : f i = b+1
    · obtain ⟨j,k,t⟩ := a i hi b e
      exact Or.inr ⟨j,k,(tagT h (by omega) (by omega)).mpr t⟩
    exact Or.inl e

theorem samePf (_a : Legal f) (b : Legal g) (c : Cf S 4 (Pf f)) (e : ∀ i, i < 8 → f i = g i) :
    Pf f = Pf g := ke b (cf_u c) fun i hi j hj => by rw [e i hi,e j hj]

theorem small {n} (h : n ∈ vertices) : n < 65536 := by
  by_contra! e
  have t := (names_iff _).mp h
  have u : canonical < 2^65536 := by decide +kernel
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (u.trans_le (Nat.pow_le_pow_right (by decide) e))).symm.trans t)
abbrev Name := ↥vertices
abbrev Node := Vx S 4
theorem decode_name (x : Name) : Cf S 4 (Pf (dec x.val)) ∧ Cn (dec x.val) 8 := by
  apply (canonicalT (dl x.val)).mp
  unfold bt
  rw [enc (small x.property)]
  exact (names_iff _).mp x.property
def unpack (x : Name) : Node := ⟨_,(decode_name x).1⟩
theorem uniqueName : Function.Injective unpack := by
  intro x y h
  have t := uq (dl x.val) (dl y.val) (decode_name x).2 (decode_name y).2 (congrArg Subtype.val h)
  exact Subtype.ext ((enc (small x.property)).symm.trans ((ix_e _ t).trans (enc (small y.property))))
theorem everyName : Function.Surjective unpack := by
  intro P
  obtain ⟨f,h,c,e⟩ := ef P.property
  have a : Cf S 4 (Pf f) := e.symm ▸ P.property
  have u := (canonicalT h).mpr ⟨a,c⟩
  refine ⟨⟨code f,(names_iff _).mpr u⟩,Subtype.ext ?_⟩
  exact (samePf h (dl (code f)) a fun i hi => (digits h hi).symm).symm.trans e
def namesEquiv : Name ≃ Node := Equiv.ofBijective unpack ⟨uniqueName,everyName⟩
theorem vertexCount : Nat.card (Vx S 4) = 1371 := by
  rw [← Nat.card_congr namesEquiv,Nat.card_eq_fintype_card,Fintype.card_coe,number]
end
end PG.Oct
