import PartitionGraphs.Pairs
namespace PG.Arith
noncomputable section
open Code Ra
variable {n d k : ℕ}
abbrev Pattern (n : ℕ) := Block n → Block n → Bool
abbrev Part (n : ℕ) := Finset (Block n)

def represents (r : Pattern n) (x : Fin n → E d) :=
  Function.Injective x ∧ ∀ A B, r A B = true ↔ apart x A B

abbrev patCode (d : ℕ) (r : Pattern n) : Code (Vars n d) :=
  both (injCode n d) (all fun A => all fun B =>
    if r A B then sepCode d A B else
    if Disjoint A B then meetCode d A B else trivialCode _)

theorem satPattern (r : Pattern n) (x : Vars n d → ℝ) :
    (patCode d r).Sat x ↔ represents r (points x) := by
  rw [patCode,satBoth,satInj,represents]
  apply and_congr_right
  intro j
  simp only [satAll]
  apply forall_congr'
  intro A
  apply forall_congr'
  intro B
  split
  · rename_i h
    simp only [satSep,h,true_iff]
  · rename_i h
    simp [h]
    split
    · rename_i e
      rw [satMeet]
      exact ⟨Te.d1,Te.d2 j e⟩
    · rename_i e
      refine iff_of_true (satTriv _) fun g => e ?_
      rw [Finset.disjoint_left]
      exact fun i a b => Set.disjoint_left.mp g
        (hu_sub (Finset.mem_image_of_mem _ a)) (hu_sub (Finset.mem_image_of_mem _ b))

theorem realizable (d : ℕ) (r : Pattern n) :
    (patCode d r).test = true ↔ ∃ x : Fin n → E d, represents r x := by
  rw [test_iff]
  simp only [satPattern]
  exact ⟨fun ⟨x,h⟩ => ⟨_,h⟩,fun ⟨x,h⟩ => ⟨fun a => x a.1 a.2,h⟩⟩

def valid (r : Pattern n) (k : ℕ) (P : Part n) :=
  (∀ A ∈ P, A.Nonempty) ∧ (∀ A ∈ P, ∀ B ∈ P, A ≠ B → r A B = true) ∧
  P.biUnion id = Finset.univ ∧ P.card = k

theorem validity {r : Pattern n} {x : Fin n → E d} (h : represents r x) (P : Part n) :
    valid r k P ↔ Cf (Finset.univ.image x) k (im x P) := by
  have j := Finset.image_injective h.1
  have e : (im x P).biUnion id = (P.biUnion id).image x := by
    rw [im, Finset.image_biUnion, Finset.biUnion_image]; rfl
  have c : (im x P).card = P.card := Finset.card_image_of_injective _ j
  constructor
  · rintro ⟨a,b,u,v⟩
    refine ⟨?_,?_,by rw [e,u],c.trans v⟩
    · intro A t
      obtain ⟨I,i,rfl⟩ := Finset.mem_image.mp t
      exact (a I i).image _
    · intro A t B w n
      obtain ⟨I,i,rfl⟩ := Finset.mem_image.mp t
      obtain ⟨J,l,rfl⟩ := Finset.mem_image.mp w
      exact (h.2 I J).mp (b I i J l (fun eq => n (eq ▸ rfl)))
  · intro g
    refine ⟨fun A a => Finset.image_nonempty.mp (g.a _ (Finset.mem_image_of_mem _ a)),
      fun A a B b t => (h.2 _ _).mpr (g.b _ (Finset.mem_image_of_mem _ a)
      _ (Finset.mem_image_of_mem _ b) (fun u => t (j u))), j (e.symm.trans g.c), c.symm.trans g.d⟩

theorem ontoParts {x : Fin n → E d} (v : Vx (Finset.univ.image x) k) :
    ∃ P : Part n, im x P = v.val := by
  have a : v.val ⊆ Finset.univ.image (Finset.image x : Block n → _) := by
    intro A t
    obtain ⟨B,_,b⟩ := Finset.subset_image_iff.mp (cf_s v.property t)
    exact Finset.mem_image.mpr ⟨B,Finset.mem_univ _,b⟩
  obtain ⟨P,_,p⟩ := Finset.subset_image_iff.mp a
  exact ⟨P,p⟩

theorem mvMap {U V : Type} [DecidableEq U] [DecidableEq V] {S : Finset U} {P Q : Finset (Finset U)}
    {f : U → V} (j : Set.InjOn f S) (s : ∀ b ∈ P, b ⊆ S) (m : Mv P Q) :
    Mv (im f P) (im f Q) := by
  obtain ⟨R,A,B,x,a,b,rfl,rfl⟩ := m
  have u := s (insert x A) (by simp)
  have v := s B (by simp)
  have r := u (Finset.mem_insert_self x A)
  refine ⟨im f R,A.image f,B.image f,f x,?_,?_,?_,?_⟩
  · intro g
    obtain ⟨i,z,e⟩ := Finset.mem_image.mp g
    exact a ((j (u (Finset.mem_insert_of_mem z)) r e) ▸ z)
  · intro g
    obtain ⟨i,z,e⟩ := Finset.mem_image.mp g
    exact b ((j (v z) r e) ▸ z)
  · simp [im]
  · simp [im]

theorem mvIff [NeZero n] {x : Fin n → E d} (j : Function.Injective x) {P Q : Part n} :
    Mv (im x P) (im x Q) ↔ Mv P Q := by
  let y := Function.invFun x
  have l : Function.LeftInverse y x := Function.leftInverse_invFun j
  have e (T : Part n) : im y (im x T) = T := by
    unfold im
    rw [Finset.image_image]
    have t : Finset.image y ∘ Finset.image x = id := by
      ext A
      rw [Function.comp_apply, Finset.image_image,l.id,Finset.image_id]; rfl
    rw [t,Finset.image_id]
  constructor
  · intro t
    rw [← e P, ← e Q]
    apply mvMap (S := Finset.univ.image x) _ _ t
    · rintro _ a _ b eq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp b
      rw [l i,l j] at eq
      rw [eq]
    · intro A h
      obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.image_mono x (Finset.subset_univ _)
  · exact mvMap (S := Finset.univ) j.injOn (fun _ _ => Finset.subset_univ _)
end
end PG.Arith
