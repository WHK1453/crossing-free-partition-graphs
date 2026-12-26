import PartitionGraphs.CoverCount
namespace PG.Ap.Dir
open Finset
noncomputable section
variable {S : Finset V} {o : V}
abbrev Bip (S : Finset V) := {P : Vx S 2 // Rd 0 P.val}
abbrev Cuts (o : V) (S : Finset V) := ((cells o S ∅).erase S : Finset (Finset V))
theorem ofCut (A : ↥(Cuts o S)) :
    Cf S 2 {A.val,S \ A.val} ∧ Rd 0 {A.val,S \ A.val} := by
  obtain ⟨n,m⟩ := mem_erase.mp A.property
  obtain ⟨s,a,f,_,w⟩ := memCells.mp m
  let B := S \ A.val
  have b : B.Nonempty := by
    obtain ⟨x,hx,ne⟩ := (ssubset_iff_of_subset s).mp (Finset.ssubset_iff_subset_ne.mpr ⟨s,n⟩)
    exact ⟨x,mem_sdiff.mpr ⟨hx,ne⟩⟩
  have ne : A.val ≠ B := by
    intro e
    have u : o ∈ B := e ▸ a
    exact (mem_sdiff.mp u).2 a
  have pos : ∀ x ∈ A.val, 0 < f x := fun x hx => by simpa [side,hx] using w x (s hx)
  have neg : ∀ x ∈ B, f x < 0 := fun x hx => by
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    simpa [side,v] using w x u
  have d := (sp_i f ⟨f,0,fun _ => by simp⟩ pos neg).dj
  constructor
  · refine ⟨?_,?_,?_,card_pair ne⟩
    · intro C h
      rcases mem_insert.mp h with rfl|e
      · exact ⟨o,a⟩
      · exact (mem_singleton.mp e).symm ▸ b
    · intro C hc D hd u
      simp only [mem_insert,mem_singleton] at hc hd
      rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> first | exact d | exact d.symm | contradiction
    · change ({A.val,B} : Finset (Finset V)).biUnion id = S
      rw [biUnion_insert, singleton_biUnion]
      exact union_sdiff_of_subset s
  · intro C hc D hd u
    simp only [mem_insert,mem_singleton] at hc hd
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
    · contradiction
    · exact ⟨f,by simpa using pos,by simpa [B] using neg⟩
    · exact ⟨-f,by simpa [B] using neg,by simpa using pos⟩
    · contradiction

def toBip (A : ↥(Cuts o S)) : Bip S :=
  ⟨⟨_,(ofCut A).1⟩,(ofCut A).2⟩

theorem bij (a : o ∈ S) : Function.Bijective (toBip (o := o) (S := S)) := by
  constructor
  · intro A B e
    have g : B.val ∈ (toBip A).val.val := by rw [e];exact mem_insert_self _ _
    exact Subtype.ext (cf_q (toBip A).val.property (mem_insert_self _ _) g
      (memCells.mp (mem_erase.mp A.property).2).2.1 (memCells.mp (mem_erase.mp B.property).2).2.1)
  · intro P
    have c := P.val.property
    obtain ⟨A,u,a'⟩ := cf_x c a
    obtain ⟨B,v,z⟩ : ∃ B, A ≠ B ∧ P.val.val = {A,B} := by
      obtain ⟨X,Y,n,e⟩ := card_eq_two.mp c.d
      rw [e] at u
      rcases mem_insert.mp u with rfl|w
      · exact ⟨_,n,e⟩
      · rw [mem_singleton.mp w]
        exact ⟨X,n.symm,e.trans (by ext; simp [or_comm])⟩
    have b : B ∈ P.val.val := by simp [z]
    have r : S \ A = B := by
      ext x
      rw [mem_sdiff]
      constructor
      · rintro ⟨m,n⟩
        obtain ⟨D,hD,w⟩ := cf_x c m
        rw [z] at hD
        simp only [mem_insert,mem_singleton] at hD
        rcases hD with rfl|rfl
        · contradiction
        · exact w
      · exact fun w => ⟨cf_s c b w,fun k => v (cf_q c u b k w)⟩
    obtain ⟨f,h,g⟩ := P.property A u B b v
    have k : A ∈ Cuts o S := by
      refine mem_erase.mpr ⟨?_,memCells.mpr ⟨cf_s c u,a',f,by simp [vanish],?_⟩⟩
      · intro e
        obtain ⟨x,hx⟩ := c.a _ b
        exact v (cf_q c u b (e.symm ▸ cf_s c b hx) hx)
      · intro x hx
        by_cases w : x ∈ A
        · simpa [side,w] using h _ w
        · have l : x ∈ B := r ▸ mem_sdiff.mpr ⟨hx,w⟩
          simpa [side,w] using g _ l
    refine ⟨⟨A,k⟩,Subtype.ext (Subtype.ext ?_)⟩
    change ({A,S \ A} : Finset (Finset V)) = P.val.val
    rw [r,z]

theorem count15275 : Nat.card (Bip (I6.image Yp)) = 15275 := by
  obtain ⟨o,h⟩ := card_pos.mp (show 0 < U.card by rw [show U.card = 26 from a2.1];decide)
  have m : U ∈ cells o U ∅ := by
    refine memCells.mpr ⟨Subset.rfl,h,LinearMap.proj (4 : Fin 5),by simp [vanish],?_⟩
    intro x hx
    rw [side,ite_eq_left hx]
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [Yp]; positivity
  have c := enumeration 25 (Subset.refl U) (empty_subset U) (disjoint_empty_right _) h a2.1
    (by simp)
  rw [← Nat.card_congr (Equiv.ofBijective _ (bij h)),Nat.card_eq_fintype_card,Fintype.card_coe,
    card_erase_of_mem m,c]
  decide +kernel
end
end PG.Ap.Dir
