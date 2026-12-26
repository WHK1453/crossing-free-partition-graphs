import PartitionGraphs.ArcFiber
namespace PG.Sv
noncomputable section
variable {p q' b d : ℕ} {f h : ℕ → ℕ}

theorem boundedUp (l : ∀ j, f j < 6) (hb : b < 6) :
    ∀ j, Function.update f p b j < 6 := by
  intro j
  by_cases n : j = p
  · rwa [n, Function.update_self]
  rw [Function.update_of_ne n]; exact l j

theorem witnessPair (l : ∀ j, f j < 6) (s : Su f) (_hp : p < 13) (hb : b < 6)
    (n : f p ≠ b) (u : Su (Function.update f p b)) :
    ∃ a t, a < 13 ∧ t < 13 ∧ a ≠ p ∧ t ≠ p ∧ a ≠ t ∧ f a = f p ∧ f t = b := by
  obtain ⟨a,ha,e⟩ := u (f p) (l p)
  obtain ⟨t,ht,j⟩ := s b hb
  have ap : a ≠ p := fun g => n (by rw [g,Function.update_self] at e; exact e.symm)
  rw [Function.update_of_ne ap] at e
  exact ⟨a,t,ha,ht,ap,fun g => n (g ▸ j),fun g => n (e.symm.trans (g.symm ▸ j)),e,j⟩

theorem uniquePoint (l : ∀ j, f j < 6) (m : ∀ j, h j < 6)
    (hp : p < 13) (hb : b < 6) (hd : d < 6) (s : Su f)
    (n : f p ≠ b) (u : Su (Function.update f p b)) (e : Pf f = Pf h)
    (w : Pf (Function.update f p b) = Pf (Function.update h q' d)) : p = q' := by
  obtain ⟨a,t,ha,ht,ap,tp,at',x,y'⟩ := witnessPair l s hp hb n u
  by_contra pq
  have aeq : a = q' := by
    by_contra aq
    have r := kf l e ha hp x
    have z := kf (boundedUp (p := q') m hd) w.symm ha hp (by
      rw [Function.update_of_ne aq,Function.update_of_ne pq,r])
    rw [Function.update_of_ne ap,Function.update_self,x] at z
    exact n z
  have tq : t ≠ q' := fun z => at' (aeq.trans z.symm)
  have z := kf (boundedUp (p := p) l hb) w ht hp (by
    rw [Function.update_of_ne tp,Function.update_self,y'])
  rw [Function.update_of_ne tq,Function.update_of_ne pq] at z
  exact n ((kf m e.symm ht hp z).symm.trans y')

theorem uniqueLabel (l : ∀ j, f j < 6) (_m : ∀ j, h j < 6)
    (hp : p < 13) (hb : b < 6) (s : Su f) (n : f p ≠ b)
    (a : ∀ j, j < 13 → f j = h j) (w : Pf (Function.update f p b) = Pf (Function.update h p d)) :
    b = d := by
  obtain ⟨t,ht,e⟩ := s b hb
  have tp : t ≠ p := fun z => n (z ▸ e)
  have z := kf (boundedUp (p := p) l hb) w ht hp (by
    rw [Function.update_of_ne tp,Function.update_self,e])
  rw [Function.update_of_ne tp,Function.update_self,← a t ht,e] at z
  exact z

def byMove (p b : ℕ) := fiber (decide (p < 5)) p b

theorem uniqueArc {z : Node × Node} (hp : p < 13) (hb : b < 6) (hd : d < 6)
    (x : z ∈ byMove p b) (y' : z ∈ byMove q' d) : p = q' ∧ b = d := by
  obtain ⟨f,l,c,e,n,t⟩ := x
  obtain ⟨h,m,c',e',_,t'⟩ := y'
  have a := e.trans e'.symm
  have w := t.trans t'.symm
  have s := cf_u (show Cf S 6 _ from e.symm ▸ z.1.property)
  have u := cf_u (show Cf S 6 _ from t.symm ▸ z.2.property)
  have v := uniquePoint (fun _ => l _) (fun _ => m _) hp hb hd s n u a w
  subst q'
  have k := unq _ l m c c' (e.symm ▸ z.1.property) a
  exact ⟨rfl,uniqueLabel (fun _ => l _) (fun _ => m _) hp hb s n (fun _ j => k _ (sc _ j)) w⟩

theorem covered (z : Node × Node) : (G S 6).Adj z.1 z.2 ↔
    ∃ p < 13, ∃ b < 6, z ∈ byMove p b := by
  constructor
  · intro g
    obtain ⟨f,l,_,e⟩ := ef z.1.property
    obtain ⟨p,b,hp,hb,n,t⟩ := backward l (e.symm ▸ z.1.property) z.2.property
      (by rw [e]; exact g.2)
    let r := decide (p < 5)
    obtain ⟨h,m,c,e'⟩ := canon r z.1.property
    obtain ⟨q,d,hq,hd,n',t'⟩ := backward (f := perm r h) (fun _ => m _) (e'.symm ▸ z.1.property)
      z.2.property (by rw [e']; exact g.2)
    have v := uniquePoint l (fun _ => m _) hp hb hd (cf_u (e.symm ▸ z.1.property)) n
      (cf_u (t.symm ▸ z.2.property)) (e.trans e'.symm) (t.trans t'.symm)
    subst q
    exact ⟨p,hp,d,hd,h,m,c,e',n',t'⟩
  · rintro ⟨p,hp,b,hb,f,l,_,e,n,t⟩
    let h := perm (decide (p < 5)) f
    have a : ∀ j, h j < 6 := fun _ => l _
    have c : Cf S 6 (Pf h) := e.symm ▸ z.1.property
    change z.1.val ≠ z.2.val ∧ Mv z.1.val z.2.val
    rw [← e,← t]
    refine ⟨fun v => ?_,forward hp hb a c n⟩
    obtain ⟨j,hj,x⟩ := cf_u c b hb
    have y' : j ≠ p := fun u => n ((congrArg h u.symm).trans x)
    have q := kf (boundedUp (p := p) a hb) v.symm hj hp (by
      rw [Function.update_of_ne y',Function.update_self,x])
    exact n (q.symm.trans x)
end
end PG.Sv
