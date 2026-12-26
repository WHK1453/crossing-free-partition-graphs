import PartitionGraphs.Chambers
namespace PG.Ap.Dir
open Finset
noncomputable section
open scoped Classical
variable {S Z A : Finset V} {x o : V}
def cells (o : V) (S Z : Finset V) :=
  S.powerset.filter fun A => o ∈ A ∧ ∃ f, fits S Z A f

theorem memCells : A ∈ cells o S Z ↔ A ⊆ S ∧ o ∈ A ∧ ∃ f, fits S Z A f := by
  simp [cells]

theorem deletion (hx : x ∉ S) (ho : o ∈ S) (h : ∃ f : F, vanish Z f ∧ f x = 1) :
    (cells o (insert x S) Z).card = (cells o S Z).card + (cells o S (insert x Z)).card := by
  let P := S.powerset.filter fun A => o ∈ A ∧ ∃ f, fits S Z A f ∧ 0 < f x
  let N := S.powerset.filter fun A => o ∈ A ∧ ∃ f, fits S Z A f ∧ f x < 0
  have u : P ∪ N = cells o S Z := by
    ext A
    simp only [P,N,mem_union,mem_filter,mem_powerset,memCells]
    constructor
    · rintro (⟨a,b,f,v,_⟩|⟨a,b,f,v,_⟩) <;> exact ⟨a,b,f,v⟩
    · rintro ⟨a,b,f,v⟩
      rcases lt_trichotomy (f x) 0 with n|n|n
      · exact Or.inr ⟨a,b,f,v,n⟩
      · exact Or.inl ⟨a,b,((splitAt h).mp ⟨f,by
          refine ⟨?_,v.2⟩
          intro y hy
          rcases mem_insert.mp hy with rfl|hy
          · exact n
          · exact v.1 _ hy⟩).1⟩
      · exact Or.inl ⟨a,b,f,v,n⟩
  have i : P ∩ N = cells o S (insert x Z) := by
    ext A
    simp only [P,N,mem_inter,mem_filter,mem_powerset,memCells,splitAt h]
    tauto
  have dis : Disjoint (P.image (insert x)) N := by
    apply disjoint_left.mpr
    intro A a b
    obtain ⟨B,_,rfl⟩ := mem_image.mp a
    exact hx ((mem_powerset.mp (mem_filter.mp b).1) (mem_insert_self _ _))
  have inj : Set.InjOn (insert x) (P : Set (Finset V)) := by
    intro A a B b e
    have t := congrArg (fun C : Finset V => C.erase x) e
    have g : x ∉ A := fun v => hx ((mem_powerset.mp (mem_filter.mp a).1) v)
    have k : x ∉ B := fun v => hx ((mem_powerset.mp (mem_filter.mp b).1) v)
    simpa [g,k] using t
  have j : cells o (insert x S) Z = P.image (insert x) ∪ N := by
    ext A
    rw [memCells,mem_union]
    constructor
    · rintro ⟨s,a,f,v,w⟩
      have y := w x (mem_insert_self _ _)
      by_cases b : x ∈ A
      · left
        refine mem_image.mpr ⟨A.erase x,mem_filter.mpr ⟨mem_powerset.mpr ?_,
          mem_erase.mpr ⟨fun e => hx (e ▸ ho),a⟩,f,⟨v,?_⟩,by simpa [side,b] using y⟩,
          insert_erase b⟩
        · intro t ht
          exact (mem_insert.mp (s (mem_erase.mp ht).2)).resolve_left (mem_erase.mp ht).1
        · intro t ht
          simpa [side,show t ≠ x from fun e => hx (e ▸ ht)] using w t (mem_insert_of_mem ht)
      · right
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_,a,f,⟨v,fun t ht => w t (mem_insert_of_mem ht)⟩,
          by simpa [side,b] using y⟩
        intro t ht
        exact (mem_insert.mp (s ht)).resolve_left fun e => b (e ▸ ht)
    · rintro (a|a)
      · obtain ⟨B,u,rfl⟩ := mem_image.mp a
        obtain ⟨s,b,f,⟨v,w⟩,p⟩ := mem_filter.mp u
        refine ⟨insert_subset_insert x (mem_powerset.mp s),mem_insert_of_mem b,f,v,?_⟩
        intro t ht
        rcases mem_insert.mp ht with rfl|ht
        · simpa [side]
        · simpa [side,show t ≠ x from fun e => hx (e ▸ ht)] using w t ht
      · obtain ⟨s,b,f,⟨v,w⟩,p⟩ := mem_filter.mp a
        refine ⟨(mem_powerset.mp s).trans (subset_insert _ _),b,f,v,?_⟩
        intro t ht
        rcases mem_insert.mp ht with e|ht
        · simpa [side,e,show x ∉ A from fun q => hx (mem_powerset.mp s q)]
        · exact w _ ht
  rw [j,card_union_of_disjoint dis,card_image_of_injOn inj,← u,← i,card_union_add_card_inter]

def cover : ℕ → ℕ → ℕ
  | _,0 => 0
  | 0,_+1 => 1
  | n+1,d+1 => cover n (d+1) + cover n d

theorem enumeration (n : ℕ) (s : S ⊆ U) (z : Z ⊆ U) (d : Disjoint S Z) (a : o ∈ S)
    (b : S.card = n+1) (l : Z.card ≤ 5) : (cells o S Z).card = cover n (5-Z.card) := by
  induction n generalizing S Z
  all_goals
    by_cases e : Z.card = 5
    · obtain ⟨B,w⟩ := basis5 Z z e
      have h : cells o S Z = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A u
        obtain ⟨_,_,f,v,g⟩ := memCells.mp u
        have q : f = 0 := B.ext fun i => by rw [w,v _ i.property]; rfl
        have := g o a
        simp [side,q] at this
      rw [h,e,card_empty,Nat.sub_self,cover]


  · 
    have k : S = {o} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr a)
      (by rw [b,card_singleton])).symm
    subst S
    obtain ⟨f,v,w⟩ := unitAt z (by omega) (s a) (disjoint_left.mp d a)
    have u : cells o {o} Z = {{o}} := by
      ext A
      rw [memCells,mem_singleton]
      constructor
      · exact fun h => Subset.antisymm h.1 (singleton_subset_iff.mpr h.2.1)
      · rintro rfl
        exact ⟨Subset.rfl,a,f,v,by simp [side,w]⟩
    rw [u,card_singleton,show 5-Z.card = (4-Z.card)+1 by omega,cover]
  · rename_i n ih
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.erase o).card by rw [card_erase_of_mem a,b];omega)
    obtain ⟨xo,xx⟩ := mem_erase.mp hx
    have m := unitAt z (by omega) (s xx) (disjoint_left.mp d xx)
    have xz := disjoint_left.mp d xx
    have k : (S.erase x).card = n+1 := by rw [card_erase_of_mem xx,b];omega
    have j : o ∈ S.erase x := mem_erase.mpr ⟨xo.symm,a⟩
    have f := deletion (notMem_erase x S) j m
    rw [insert_erase xx] at f
    have w : Disjoint (S.erase x) Z := d.mono_left (erase_subset _ _)
    rw [f,ih ((erase_subset _ _).trans s) z w j k l,
      ih ((erase_subset _ _).trans s) (insert_subset (s xx) z)
        (disjoint_insert_right.mpr ⟨notMem_erase _ _,w⟩) j k (by rw [card_insert_of_notMem xz];omega),
      card_insert_of_notMem xz,show 5-Z.card = (4-Z.card)+1 by omega,
      show 5-(Z.card+1) = 4-Z.card by omega,cover]
end
end PG.Ap.Dir
