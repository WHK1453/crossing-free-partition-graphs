import PartitionGraphs.Patterns
namespace PG.Arith
open SimpleGraph PG.Ra
variable {n d k : ℕ}
instance validDec (r : Pattern n) (k : ℕ) (P : Part n) : Decidable (valid r k P) := by
  unfold valid; infer_instance

abbrev Node (r : Pattern n) (k : ℕ) := {P : Part n // valid r k P}

def indexGraph (r : Pattern n) (k : ℕ) : SimpleGraph (Node r k) where
  Adj P Q := P.val ≠ Q.val ∧ Mv P.val Q.val
  symm := ⟨fun _ _ h => by
    obtain ⟨u,R,A,B,x,a,b,c,e⟩ := h
    exact ⟨u.symm,R,B,A,x,b,a,e.trans (Finset.insert_comm _ _ _),
      c.trans (Finset.insert_comm _ _ _)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance idxAdj (r : Pattern n) (k : ℕ) : DecidableRel (indexGraph r k).Adj := by
  intro P Q
  change Decidable (P.val ≠ Q.val ∧ Mv P.val Q.val)
  unfold Mv
  infer_instance

def finiteCheck {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :=
  decide ((∃ _ : V, True) ∧ ∀ f : V → Bool, (∀ x y, G.Adj x y → f x = f y) → ∀ x y, f x = f y)

theorem finiteCheck_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    finiteCheck G = true ↔ G.Connected := by
  classical
  rw [finiteCheck,decide_eq_true_eq,connected_iff]
  constructor
  · rintro ⟨⟨v,_⟩,h⟩
    refine ⟨fun x y => ?_,⟨v⟩⟩
    let f (z : V) := decide (G.Reachable x z)
    have u (a b) (e : G.Adj a b) : f a = f b := by
      have j : G.Reachable x a ↔ G.Reachable x b :=
        ⟨fun q => q.trans e.reachable, fun q => q.trans e.reachable.symm⟩
      simp [f,j]
    exact of_decide_eq_true ((h f u x y).symm.trans (decide_eq_true (Reachable.refl _)))
  · rintro ⟨h,⟨v⟩⟩
    refine ⟨⟨v,trivial⟩,?_⟩
    intro f e x y
    have u {a b : V} (w : G.Walk a b) : f a = f b := by
      induction w with
      | nil => rfl
      | cons t _ ih => exact (e _ _ t).trans ih
    exact u (h x y).some

theorem iso [NeZero n] (k : ℕ) {r : Pattern n} {x : Fin n → E d} (h : represents r x) :
    Nonempty (indexGraph r k ≃g G (Finset.univ.image x) k) := by
  let f : Node r k → Vx (Finset.univ.image x) k :=
    fun p => ⟨im x p.val,(validity h p.val).mp p.property⟩
  have j : Function.Injective (im x : Part n → _) :=
    Finset.image_injective (Finset.image_injective h.1)
  have b : Function.Bijective f := by
    constructor
    · exact fun p q e => Subtype.ext (j (congrArg Subtype.val e))
    · intro y
      obtain ⟨p,e⟩ := ontoParts y
      exact ⟨⟨p,(validity h p).mpr (e.symm ▸ y.property)⟩,Subtype.ext e⟩
  refine ⟨⟨Equiv.ofBijective f b,?_⟩⟩
  intro a b
  change (im x a.val ≠ im x b.val ∧ Mv (im x a.val) (im x b.val)) ↔
    (a.val ≠ b.val ∧ Mv a.val b.val)
  rw [mvIff h.1,Ne, j.eq_iff]

noncomputable section
def universal (d n k : ℕ) : Bool :=
  decide (∀ r : Pattern n, (patCode d r).test = true → finiteCheck (indexGraph r k) = true)

theorem universal_iff (d n k : ℕ) [NeZero n] :
    universal d n k = true ↔ Al d n k := by
  rw [universal,decide_eq_true_eq]
  constructor
  · intro h S c
    let b := (Fintype.equivFinOfCardEq (show Fintype.card S = n by simpa using c)).symm
    let x : Fin n → E d := fun i => b i
    have j : Function.Injective x := Subtype.val_injective.comp b.injective
    have t : Finset.univ.image x = S := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
        exact (b i).property
      · intro hz
        obtain ⟨i,e⟩ := b.surjective ⟨z,hz⟩
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,congrArg Subtype.val e⟩
    classical
    let r : Pattern n := fun A B => decide (apart x A B)
    have g : represents r x := ⟨j,fun _ _ => by simp [r]⟩
    have q := h r ((realizable d r).mpr ⟨x,g⟩)
    rw [← t]
    exact (iso k g).some.connected_iff.mp ((finiteCheck_iff _).mp q)
  · intro u r p
    obtain ⟨x,h⟩ := (realizable d r).mp p
    exact (finiteCheck_iff _).mpr ((iso k h).some.connected_iff.mpr
      (u _ (by rw [Finset.card_image_of_injective _ h.1, Finset.card_univ,Fintype.card_fin])))
end
end PG.Arith
