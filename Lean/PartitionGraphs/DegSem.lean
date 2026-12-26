import PartitionGraphs.Pop
import PartitionGraphs.ArcUnique
import PartitionGraphs.Sv15
namespace PG.Sv.Seven
noncomputable section
open Finset
open scoped Classical
variable {f : ℕ → ℕ} {l : List ℕ}
abbrev neighbors (P : Node) := (G S 6).neighborSet P
def moves (f : ℕ → ℕ) :=
  ((range 13) ×ˢ (range 6)).filter fun z => legal z.1 z.2 f

theorem moveCount (P : Node) (y : ∀ i, f i < 6) (e : Pf f = P.val) :
    (neighbors P).ncard = (moves f).card := by
  have c : Cf S 6 (Pf f) := e.symm ▸ P.property
  let T (z : ↥(moves f)) : Node :=
    ⟨_,(mem_filter.mp z.property).2.2⟩
  have m (z : ↥(moves f)) : z.val.1 < 13 ∧ z.val.2 < 6 ∧ f z.val.1 ≠ z.val.2 := by
    obtain ⟨q,n,_⟩ := mem_filter.mp z.property
    exact ⟨mem_range.mp (mem_product.mp q).1,mem_range.mp (mem_product.mp q).2,n⟩
  have inj : Function.Injective T := by
    intro u v g
    obtain ⟨a,b,n⟩ := m u
    have h : Pf (Function.update f u.val.1 u.val.2) = Pf (Function.update f v.val.1 v.val.2) :=
      congrArg Subtype.val g
    have p := uniquePoint y y a b (m v).2.1 (cf_u c) n (cf_u (T u).property) rfl h
    refine Subtype.ext (Prod.ext p ?_)
    rw [← p] at h
    exact uniqueLabel y y a b (cf_u c) n (fun _ _ => rfl) h
  have r : neighbors P = Set.range T := by
    ext Q
    change (P.val ≠ Q.val ∧ Mv P.val Q.val) ↔ _
    rw [← e]
    constructor
    · intro a
      obtain ⟨i,j,hi,hj,n,h⟩ := backward y c Q.property a.2
      exact ⟨⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,
        n,h.symm ▸ Q.property⟩⟩,Subtype.ext h⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨hp,hb,n⟩ := m z
      refine ⟨fun v => ?_,forward hp hb y c n⟩
      obtain ⟨j,hj,x⟩ := cf_u c z.val.2 hb
      have yp : j ≠ z.val.1 := fun u => n ((congrArg f u.symm).trans x)
      have q := kf (boundedUp (p := z.val.1) y hb) v.symm hj hp (by
        rw [Function.update_of_ne yp,Function.update_self,x])
      exact n (q.symm.trans x)
  rw [r,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem flatSum (s : List ℕ) (g : ℕ → List ℕ) : (s.flatMap g).sum = (s.map fun i => (g i).sum).sum := by
  induction s <;> simp_all

theorem readMoves (h : Hy l f) (c : Cf S 6 (Pf f)) (cn : Cn f 13) :
    decode f (countBit (lanes l)) = (moves f).card := by
  rw [dec,lanes,List.map_flatMap,flatSum,moves,card_filter,Finset.sum_product]
  simp only [List.map_map,Function.comp_def,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have u := sound (mem_range.mp hi) (mem_range.mp hj) h
  have w := (cf_b h.a c)
  rw [one] at u
  split
  · exact u.mpr ⟨⟨⟨cf_u c,w⟩,cn⟩,by assumption⟩
  · have := smallBit f (arcs i j l)
    have k : bit f (arcs i j l) ≠ 1 := fun z => by exact (by assumption : ¬legal i j f) (u.mp z).2
    omega

theorem certified (h : Hy l f) (c : Cf S 6 (Pf f)) (cn : Cn f 13)
    (u : fault l = 0) : (¬Pe f → 7 ≤ (moves f).card) ∧ (moves f).card ≤ 64 := by
  have k : ¬ bt f (fault l) := by rw [u];exact t_0
  unfold fault at k
  dsimp only at k
  rw [t_l,c_b h,t_o,t_l,t_n h,p_b h,t_n h,(thresholds f _).1,(thresholds f _).2,
    readMoves h c cn] at k
  have r : (Su f ∧ ¬Bd f) ∧ Cn f 13 := ⟨⟨cf_u c,cf_b h.a c⟩,cn⟩
  exact ⟨fun n => of_not_not fun a => k ⟨r,Or.inl ⟨n,a⟩⟩,
    le_of_not_gt fun a => k ⟨r,Or.inr a⟩⟩
end
end PG.Sv.Seven
