import PartitionGraphs.Canonical
namespace PG.Sv
noncomputable section
set_option maxHeartbeats 1000000
abbrev Node := Vx S 6
abbrev Code := (_ : List ℕ) × ℕ

def fiber (r : Bool) (p b : ℕ) : Set (Node × Node) :=
  {z | ∃ f : ℕ → ℕ, (∀ i, f i < 6) ∧ Cn f 13 ∧ Pf (perm r f) = z.1.val ∧
    perm r f p ≠ b ∧ Pf (Function.update (perm r f) p b) = z.2.val}

theorem pf_eq {f h : ℕ → ℕ} (a : ∀ i, i < 13 → f i = h i) : Pf f = Pf h := by
  apply Finset.image_congr
  intro j _
  ext x
  rw [bk,bk,pa_mem,pa_mem]
  exact exists_congr fun i => and_congr_right fun hi => by rw [a i hi]

theorem same {f h : ℕ → ℕ} (r : Bool) (b p : ℕ) (a : ∀ i, i < 13 → f i = h i) :
    Pf (perm r f) = Pf (perm r h) ∧
    Pf (Function.update (perm r f) p b) = Pf (Function.update (perm r h) p b) := by
  refine ⟨pf_eq fun i hi => a _ (sc r hi),pf_eq fun i hi => ?_⟩
  by_cases m : i = p
  · rw [m,Function.update_self,Function.update_self]
  · rw [Function.update_of_ne m,Function.update_of_ne m]
    exact a _ (sc r hi)

theorem fiberCount (r : Bool) (i b : ℕ) (hi : i < 8) (hb : b < 6) :
    (fiber r (swp r (5+i)) b).ncard = (L.map fun l => pc (am r i b l)).sum := by
  classical
  let p := swp r (5+i)
  let N := am r i b
  let F := fun x : Code => de x.1 x.2
  let A := fun x => Pf (perm r (F x))
  let B := fun x => Pf (Function.update (perm r (F x)) p b)
  have k : ∀ x ∈ Tt N, (Cf S 6 (A x) ∧ Cn (F x) 13) ∧ legal p b (perm r (F x)) := by
    intro x hx
    obtain ⟨a,u,v⟩ := Tm.1 hx
    apply (amOk r hi hb (de_h a x.2)).1
    unfold bt
    rw [de_i _ u]
    exact v
  let Z := fun (x : Code) (h : x ∈ Tt N) =>
    ((⟨A x,(k x h).1.1⟩,⟨B x,(k x h).2.2⟩) : Node × Node)
  rw [Tc,← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun x hx => Z x (Finset.mem_coe.1 hx)) ?_ ?_ ?_
  · intro x hx
    have m := Finset.mem_coe.1 hx
    exact ⟨F x,(de_h (Tm.1 m).1 _).a,(k x m).1.2,rfl,(k x m).2.1,rfl⟩
  · rintro ⟨l,j⟩ ⟨l',j'⟩ a a' e
    have u : (⟨l,j⟩ : Code) ∈ Tt N := a
    have v : (⟨l',j'⟩ : Code) ∈ Tt N := a'
    have x := Tm.1 u
    have y := Tm.1 v
    have w := unq r (de_h x.1 j).a (de_h y.1 j').a (k _ u).1.2 (k _ v).1.2
      (k _ u).1.1 (congrArg (fun z : Node × Node => z.1.val) e)
    have el : l = l' := L3' l x.1 l' y.1 fun q hq => by
      have := w q (by omega)
      simpa only [de,ite_eq_left hq] using this
    have ej : j = j' := by
      rw [← de_i l (i := j) x.2.1,← de_i l' (i := j') y.2.1]
      exact ix_e 8 fun q hq => w (5+q) (by omega)
    rw [el,ej]
  · rintro z ⟨f,a,c,e,n,t⟩
    obtain ⟨l,hl,h⟩ := lm a c
    let j := ix (fun q => f (5+q)) 8
    have u : j < 1679616 := ix_l (h := fun q => f (5+q)) (fun q => a _) 8
    have x : bt f (N l) := (amOk r hi hb h).2
      ⟨⟨e.symm ▸ z.1.property,c⟩,n,t.symm ▸ z.2.property⟩
    have y : (⟨l,j⟩ : Code) ∈ Tt N := Tm.2 ⟨hl,u,x⟩
    refine ⟨⟨l,j⟩,Finset.mem_coe.2 y,?_⟩
    have d : ∀ q, q < 13 → de l j q = f q := by
      intro q hq
      unfold de
      split
      · rename_i w; exact (h.b q w).symm
      · unfold j
        rw [ix_b f a 8 (q-5) (by omega), show 5+(q-5) = q by omega]
    exact Prod.ext (Subtype.ext ((same r b p d).1.trans e)) (Subtype.ext ((same r b p d).2.trans t))
end
end PG.Sv
