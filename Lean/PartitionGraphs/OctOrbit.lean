import PartitionGraphs.OctStep
namespace PG.Oct
open Eight
set_option maxHeartbeats 3000000
theorem refineEq {f g : ℕ → ℕ} (h : Legal f) (l : Legal g) (s : Su f) (t : Su g)
    (e : ∀ i, i < 8 → ∀ j, j < 8 → f i = f j → g i = g j) : Pf f = Pf g := by
  have ex (a : Fin 4) := s a.val a.isLt
  choose p a b using ex
  let q (x : Fin 4) : Fin 4 := ⟨g (p x),l _⟩
  let u (i : ℕ) : Fin 4 := ⟨f i,h i⟩
  have z (i) (hi : i < 8) : (q (u i)).val = g i := e _ (a _) _ hi (b _)
  have sq : Function.Surjective q := by
    intro y
    obtain ⟨i,r,v⟩ := t y.val y.isLt
    exact ⟨u i,Fin.ext ((z i r).trans v)⟩
  have iq := (Finite.injective_iff_surjective (f := q)).mpr sq
  refine ke l s fun i hi j hj => ⟨e i hi j hj,fun m => ?_⟩
  exact congrArg Fin.val (iq (show q (u i) = q (u j) from
    Fin.ext ((z i hi).trans (m.trans (z j hj).symm))))
def gate (n i j : ℕ) := bif Nat.beq (readAt n i) (readAt n j) then same i j else full
theorem readDec (n i) : readAt n i = dec n i := by
  change (n >>> (2*i)) % 4 = _ 
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  rfl
theorem matchPair : ∀ i, i < 8 → ∀ j, j < 8 → same i j = eqM i j := by decide +kernel
theorem gateT {f} (h : Legal f) (n i j : ℕ) (a : i < 8) (b : j < 8) :
    bt f (gate n i j) ↔ (dec n i = dec n j → f i = f j) := by
  rw [gate,readDec,readDec,matchPair i a j b]
  by_cases e : dec n i = dec n j
  · rw [Sv.e1 e];exact (eqT h a b).trans (by simp [e])
  · simp only [Sv.e0 e, Bool.cond_false];exact iff_of_true (tf h) (fun z => (e z).elim)
def batchMask (n : ℕ) := (Nat.land (Nat.land (Nat.land (Nat.land (gate n 0 1) (Nat.land (gate n 0 2) (gate n 0 3))) (Nat.land (Nat.land (gate n 0 4) (gate n 0 5)) (Nat.land (gate n 0 6) (gate n 0 7)))) (Nat.land (Nat.land (gate n 1 2) (Nat.land (gate n 1 3) (gate n 1 4))) (Nat.land (Nat.land (gate n 1 5) (gate n 1 6)) (Nat.land (gate n 1 7) (gate n 2 3))))) (Nat.land (Nat.land (Nat.land (gate n 2 4) (Nat.land (gate n 2 5) (gate n 2 6))) (Nat.land (Nat.land (gate n 2 7) (gate n 3 4)) (Nat.land (gate n 3 5) (gate n 3 6)))) (Nat.land (Nat.land (gate n 3 7) (Nat.land (gate n 4 5) (gate n 4 6))) (Nat.land (Nat.land (gate n 4 7) (gate n 5 6)) (Nat.land (gate n 5 7) (gate n 6 7))))))

theorem orbitT (x : Name) {f : ℕ → ℕ} (h : Legal f) :
    bt f (orbit x.val) ↔ Pf f = (unpack x).val := by
  change bt f (Nat.land valid (batchMask x.val)) ↔ Pf f = Pf (dec x.val)
  rw [ta,validT h]
  unfold batchMask
  simp only [ta]
  constructor
  · rintro ⟨c,u⟩
    symm
    apply refineEq (dl x.val) h (cf_u (decode_name x).1) (cf_u c)
    rcases u with ⟨⟨⟨⟨h01,⟨h02,h03⟩⟩,⟨⟨h04,h05⟩,⟨h06,h07⟩⟩⟩,⟨⟨h12,⟨h13,h14⟩⟩,⟨⟨h15,h16⟩,⟨h17,h23⟩⟩⟩⟩,⟨⟨⟨h24,⟨h25,h26⟩⟩,⟨⟨h27,h34⟩,⟨h35,h36⟩⟩⟩,⟨⟨h37,⟨h45,h46⟩⟩,⟨⟨h47,h56⟩,⟨h57,h67⟩⟩⟩⟩⟩
    have r : ∀ i, i < 8 → ∀ j, j < 8 → i < j → bt f (gate x.val i j) := by
      intro i hi j hj ij
      interval_cases i <;> interval_cases j <;> assumption
    intro i hi j hj e
    rcases lt_trichotomy i j with o|o|o
    · exact (gateT h _ _ _ hi hj).mp (r _ hi _ hj o) e
    · rw [o]
    · exact ((gateT h _ _ _ hj hi).mp (r _ hj _ hi o) e.symm).symm
  · intro e
    refine ⟨e.symm ▸ (decode_name x).1,?_⟩
    have r (i j) (hi : i < 8) (hj : j < 8) : bt f (gate x.val i j) :=
      (gateT h _ _ _ hi hj).mpr (kf (dl x.val) e.symm hi hj)
    repeat' first | apply And.intro | exact r _ _ (by decide) (by decide)
end PG.Oct
