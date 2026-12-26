import PartitionGraphs.OctOrbit
namespace PG.Oct
open Eight
noncomputable section
set_option maxHeartbeats 1600000
abbrev graph := G S 4
def within (P Q : Node) (k : ℕ) := ∃ w : graph.Walk P Q, w.length ≤ k
theorem succWithin (P Q : Node) (k : ℕ) :
    within P Q (k+1) ↔ within P Q k ∨ ∃ R, graph.Adj P R ∧ within R Q k := by
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | nil => exact Or.inl ⟨.nil,by simp⟩
    | cons a p => exact Or.inr ⟨_,a,p,by simpa using h⟩
  · rintro (⟨p,h⟩|⟨_,a,p,h⟩)
    · exact ⟨p,by omega⟩
    · exact ⟨.cons a p,by simp [h]⟩
theorem ballValid (x : Name) (k : ℕ) {f} (h : Legal f) (a : bt f (ball x.val k)) :
    Cf S 4 (Pf f) := by
  cases k with
  | zero =>
    rw [ball,orbitT x h] at a
    exact a.symm ▸ (unpack x).property
  | succ k => exact ((stepT h _).mp a).1

theorem walkT (x : Name) (k : ℕ) {f} (h : Legal f) (P : Node) (e : Pf f = P.val) :
    bt f (ball x.val k) ↔ within P (unpack x) k := by
  induction k generalizing f P with
  | zero =>
    rw [ball,orbitT x h,e]
    constructor
    · intro g
      have u : P = unpack x := Subtype.ext g
      subst P
      exact ⟨.nil,by simp⟩
    · rintro ⟨p,l⟩
      have t : ∀ Q : Node, ∀ w : graph.Walk P Q, w.length ≤ 0 → P = Q := by
        intro Q w
        cases w <;> simp
      exact congrArg Subtype.val (t _ p l)
  | succ k ih =>
    rw [ball,stepT h,succWithin]
    have c : Cf S 4 (Pf f) := e.symm ▸ P.property
    constructor
    · rintro ⟨_,i,hi,b,hb,t⟩
      have j := ul h i hb
      let R : Node := ⟨_,ballValid x k j t⟩
      have u := (ih j R rfl).mp t
      by_cases a : P.val = R.val
      · exact Or.inl ((show R = P from Subtype.ext a.symm) ▸ u)
      have d : f i ≠ b := by
        intro z
        apply a
        change P.val = Pf (Function.update f i b)
        rw [← z,Function.update_eq_self,e]
      exact Or.inr ⟨R,⟨a,e ▸ forward hi hb h c d⟩,u⟩
    · refine fun q => ⟨c,?_⟩
      rcases q with u | ⟨R,m,v⟩
      · refine ⟨0,by decide,f 0,h 0,?_⟩
        rw [Function.update_eq_self]
        exact (ih h P e).mpr u
      · have a : Mv (Pf f) R.val := by rw [e];exact m.2
        obtain ⟨i,b,hi,hb,_,g⟩ := backward h c R.property a
        exact ⟨i,hi,b,hb,(ih (ul h i hb) R g).mpr v⟩
theorem pathT (x y : Name) (k : ℕ) :
    path x.val k y.val ↔ within (unpack y) (unpack x) k := by
  rw [path_iff,← walkT x k (dl y.val) (unpack y) rfl,bt,enc (small y.property)]
end
end PG.Oct
