import PartitionGraphs.EightProof
namespace PG.Eight
set_option maxHeartbeats 2000000
def distributes (f : Nat → Nat) := ∀ z i, (f z).testBit i = true ↔
  ∃ j, z.testBit j = true ∧ (f (2^j)).testBit i = true
theorem identityD : distributes id := by
  intro z i
  simp [Nat.testBit_two_pow]
variable {f g : Nat → Nat}
theorem leftD (w : Nat) (a : distributes f) : distributes (fun z => Nat.shiftLeft (f z) w) := by
  intro z i
  change ((f z <<< w).testBit i = true) ↔ ∃ j, z.testBit j = true ∧ (f (2^j) <<< w).testBit i = true
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  rw [a z]
  exact ⟨fun ⟨h,j,p,q⟩ => ⟨j,p,h,q⟩,fun ⟨j,p,h,q⟩ => ⟨h,j,p,q⟩⟩
theorem rightD (w : Nat) (a : distributes f) : distributes (fun z => Nat.shiftRight (f z) w) := by
  intro z i
  change ((f z >>> w).testBit i = true) ↔ ∃ j, z.testBit j = true ∧ (f (2^j) >>> w).testBit i = true
  simp only [Nat.testBit_shiftRight]
  exact a _ _
theorem andD (m : Nat) (a : distributes f) : distributes (fun z => Nat.land m (f z)) := by
  intro z i
  change (m &&& f z).testBit i = true ↔ ∃ j, z.testBit j = true ∧ (m &&& f (2^j)).testBit i = true
  simp only [Nat.testBit_and,Bool.and_eq_true]
  rw [a z]
  exact ⟨fun ⟨h,j,p,q⟩ => ⟨j,p,h,q⟩,fun ⟨j,p,h,q⟩ => ⟨h,j,p,q⟩⟩
theorem orD (a : distributes f) (b : distributes g) : distributes (fun z => Nat.lor (f z) (g z)) := by
  intro z i
  change (f z ||| g z).testBit i = true ↔ ∃ j, z.testBit j = true ∧ (f (2^j) ||| g (2^j)).testBit i = true
  simp only [Nat.testBit_or,Bool.or_eq_true]
  rw [a z,b z]
  constructor
  · rintro (⟨j,p,q⟩|⟨j,p,q⟩)
    · exact ⟨j,p,.inl q⟩
    · exact ⟨j,p,.inr q⟩
  · rintro ⟨j,p,q|q⟩
    · exact Or.inl ⟨j,p,q⟩
    · exact Or.inr ⟨j,p,q⟩
theorem spreadD (w : Nat) (a : distributes f) : distributes (fun z => spread w (f z)) := by
  have t := andD (Nat.div full (Nat.add (Nat.pow 2 w) 1)) (orD a (rightD w a))
  exact orD t (leftD w t)
theorem stepD : distributes step := by
  unfold step
  apply andD
  exact orD (orD (orD (spreadD 1 (spreadD 2 identityD)) (spreadD 4 (spreadD 8 identityD)))
    (orD (spreadD 16 (spreadD 32 identityD)) (spreadD 64 (spreadD 128 identityD))))
    (orD (orD (spreadD 256 (spreadD 512 identityD)) (spreadD 1024 (spreadD 2048 identityD)))
    (orD (spreadD 4096 (spreadD 8192 identityD)) (spreadD 16384 (spreadD 32768 identityD))))
def move (j i : Nat) := (step (2^j)).testBit i = true
def path (n : Nat) : Nat → Nat → Prop
  | 0,i => (orbit n).testBit i = true
  | k+1,i => ∃ j, path n k j ∧ move j i
theorem path_iff (n k i : Nat) : path n k i ↔ (ball n k).testBit i = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [path,ball,stepD]
    exact exists_congr fun j => and_congr_left' (ih j)
theorem pathDiameter : IsLeast {k | ∀ n, canonical.testBit n = true →
    ∀ i, path n k i ↔ valid.testBit i = true} 6 := by
  have e : ∀ k, (∀ n, canonical.testBit n = true →
      ∀ i, path n k i ↔ valid.testBit i = true) ↔ covers k := by
    intro k
    simp only [path_iff]
    constructor
    · intro h n u
      apply Nat.eq_of_testBit_eq
      intro i
      exact Bool.eq_iff_iff.mpr (h n u i)
    · intro h n u i
      rw [h n u]
  exact ⟨(e 6).mpr exactRadius.1,fun k h => exactRadius.2 ((e k).mp h)⟩
end PG.Eight
