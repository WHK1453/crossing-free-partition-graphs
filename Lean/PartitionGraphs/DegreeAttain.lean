import PartitionGraphs.DegSem
namespace PG.Sv.Seven
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option Elab.async false
variable {f h : ℕ → ℕ}
theorem adjSmall (p : Pe f) (p' : Pe h) (s : Su f) (s' : Su h) (l : ∀ p, f p < 6)
    (c : Cf S 6 (Pf f)) (n : Pf f ≠ Pf h) : Mv (Pf f) (Pf h) := by
  obtain ⟨u, hu, e⟩ := q2 p'
  have u4 := (r2 u hu).2.1
  have k : Pf h = Pf (Function.update f 4 (f u)) := by
    have ha : ∀ i, i < 13 → ∃ t ∈ Rp, h i = h t ∧ Function.update f 4 (f u) i = f t := by
      intro i hi
      by_cases n : i = 4
      · exact ⟨u, hu, by rw [n, e], by rw [n, Function.update_self]⟩
      · exact ⟨ro i, r1 i hi n, q1 p' i hi n, by rw [Function.update_of_ne n]; exact q1 p i hi n⟩
    refine ke (fun j => ?_) s' fun i hi j hj => ?_
    · by_cases n : j = 4
      · rw [n, Function.update_self]
        exact l u
      · rw [Function.update_of_ne n]
        exact l j
    · obtain ⟨t, ht, a1, a2⟩ := ha i hi
      obtain ⟨t', ht', b1, b2⟩ := ha j hj
      rw [a1, a2, b1, b2]
      constructor
      · intro z
        rw [q5 p' s' t ht t' ht' z]
      · intro z
        rw [q5 p s t ht t' ht' z]

  rw [k]
  apply forward (by decide) (l u) l c
  intro z
  rw [← z,Function.update_eq_self] at k
  exact n k.symm

theorem triangle (P : Node) (p : P ∈ A1) : (neighbors P).ncard = 2 := by
  have eq : neighbors P = A1 \ {P} := by
    ext Q
    constructor
    · intro a
      exact ⟨x7 P Q a p,fun z => (show (G S 6).Adj P Q from a).ne (Eq.symm z)⟩
    · rintro ⟨q,n⟩
      obtain ⟨f,l,p,e⟩ := p
      obtain ⟨h,_,q,w⟩ := q
      have a : Cf S 6 (Pf f) := e.symm ▸ P.property
      have b : Cf S 6 (Pf h) := w.symm ▸ Q.property
      have z : P.val ≠ Q.val := fun t => n (Subtype.ext t.symm)
      refine ⟨z,?_⟩
      rw [← e,← w]
      exact adjSmall p q (cf_u a) (cf_u b) l a (by rwa [e,w])
  rw [eq,Set.ncard_sdiff_singleton_of_mem p,x1]

theorem witness {l : List ℕ} {i n : ℕ} (a : i < 6^7)
    (b : ∀ j, j < 6 → g l j < 6) (w : (vc l).testBit i = true)
    (p : (pe l).testBit i = false)
    (t : ((lanes l).map (fun x => (x.testBit i).toNat)).sum = n) :
    ∃ P ∈ A2, (neighbors P).ncard = n := by
  let f (j : ℕ) := if j < 6 then g l j else i / 6^(j-6) % 6
  have m : Hy l f := ⟨fun j => by unfold f;split;exact b _ (by assumption);exact Nat.mod_lt _ (by decide),
    fun _ hj => ite_eq_left hj⟩
  have z : ix (fun j => f (6+j)) 7 = i := by
    have r : (fun j => f (6+j)) = (fun j => i / 6^j % 6) := by
      funext j
      unfold f
      rw [ite_eq_right (by omega),show 6+j-6 = j by omega]
    rw [r,ix_d,Nat.mod_eq_of_lt a]
  obtain ⟨⟨u,v⟩,y⟩ := (c_b m).mp (by rw [bt,z];exact w)
  have c := cf_f m.a u v
  refine ⟨⟨_,c⟩,⟨f,m.a,?_,rfl⟩,?_⟩
  · rw [← p_b m,bt,z,p];decide
  · rw [moveCount _ m.a rfl,← readMoves m c y,dec]
    unfold bit
    rw [z]
    exact t

theorem attain64 : ∃ P ∈ A2, (neighbors P).ncard = 64 := by
  refine witness (l := [0, 1, 0, 1, 2, 3]) (i := 263188) (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro j hj
  interval_cases j <;> decide

theorem attain7 : ∃ P ∈ A2, (neighbors P).ncard = 7 := by
  refine witness (l := [0, 1, 2, 0, 1, 3]) (i := 209869) (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro j hj
  interval_cases j <;> decide

end
end PG.Sv.Seven
