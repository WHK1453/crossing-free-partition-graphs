import PartitionGraphs.FrameTest
namespace PG.Arith
noncomputable section
open MvPolynomial Te
variable {r n q : ℕ} {σ ι κ : Type} [Fintype σ] [Fintype ι] [Fintype κ]
theorem fixedMinor (p : Fin n → Fin r → Expr σ)
    (u : ∀ i j, (p i j).totalDegree ≤ 1)
    (J : ι → Fin (r+1) → Fin n) (K : κ → Fin (r+1) → Fin n) (s : ι → Bool)
    (M : ℕ) (a : Fintype.card ι ≤ M) (b : 1 ≤ M) :
    ∃ h : (barrier (oriented p J s) (fun i => (frame p (K i)).det)).totalDegree < 2*r*M + 4,
    0 < fixedCount _ (fun i => widen (oriented p J s i)) h (by omega) ↔
    ∃ y : σ → ℝ,
      (∀ i, if s i then 0 < (Hm (fun a j => aeval y (p a j)) (J i)).det
                    else (Hm (fun a j => aeval y (p a j)) (J i)).det < 0) ∧
      (∀ i, (Hm (fun a j => aeval y (p a j)) (K i)).det = 0) := by
  obtain ⟨h,e⟩ := determinantCriterion p u J K s M a b
  refine ⟨h,?_⟩
  have g := barrierSetup (oriented p J s) (fun i => (frame p (K i)).det)
    (L := 2*r*M+4) ⟨r*M+2,by ring⟩ (by omega)
  rw [← e, fixedCorrect _ _ _ _ g,wordCorrect _ _ _ _ g]

abbrev Row (r n : ℕ) := Fin (r+1) → Fin n
abbrev Word (r n : ℕ) := Row r n → Option Bool
def dir (x : ℝ) : Option Bool :=
  if 0 < x then some true else if x < 0 then some false else none
def signs (x : Fin n → E r) : Word r n := fun I => dir (Hm x I).det
def rationalSign (v : ℚ) : Option Bool :=
  if 0 < v then some true else if v < 0 then some false else none
theorem rationalSpec (v : ℚ) : rationalSign v = dir (v : ℝ) := by
  simp [dir,rationalSign]
def screen (w : Word r (r+1+q)) : Prop :=
  w (Fin.castAdd q) = rationalSign ((-1:ℚ)^r : ℚ) ∧
  (∀ i j, i ≠ j → ∃ I, w I ≠ none ∧ i ∈ Set.range I ∧ j ∈ Set.range I) ∧
  (∀ I, w I ≠ none → ∀ a, ∃ i, w (Function.update I i a) = w I)

theorem active (x : ℝ) : dir x ≠ none ↔ x ≠ 0 := by
  unfold dir
  split_ifs <;> simp <;> linarith

theorem screenExact (y : Fin q × Fin r → ℝ) :
    screen (signs (chartPoints y)) ↔ Function.Injective (chartPoints y) := by
  have z : (Hm (chartPoints y) (Fin.castAdd q)).det ≠ 0 := by
    rw [frameDet]; exact pow_ne_zero _ (by norm_num)
  rw [pairTest _ z]
  unfold screen signs
  simp only [active,frameDet,rationalSpec]
  push_cast
  refine ⟨fun h => h.2.1,fun h => ⟨rfl,h,?_⟩⟩
  intro I a j
  obtain ⟨i,u⟩ := exchangeSign _ _ j a
  refine ⟨i,?_⟩
  rcases mul_pos_iff.mp u with ⟨v,b⟩|⟨v,b⟩
  · simp [dir,v,b]
  · simp [dir,v,b,v.not_gt,b.not_gt]

abbrev aRows (w : Word r n) := {I : Row r n // w I ≠ none}
abbrev zRows (w : Word r n) := {I : Row r n // w I = none}

def plus (w : Word r n) (i : aRows w) := (w i.val).getD false

theorem matchAll (w : Word r n) (x : Fin n → E r) :
    ((∀ i : aRows w, if plus w i then 0 < (Hm x i.val).det else (Hm x i.val).det < 0) ∧
    (∀ i : zRows w, (Hm x i.val).det = 0)) ↔ signs x = w := by
  constructor
  · rintro ⟨a,b⟩
    funext I
    change dir _ = _
    cases e : w I with
    | none => simp [b ⟨I,e⟩,dir]
    | some v =>
      have h := a ⟨I,by simp [e]⟩
      cases v <;> simp [plus,e] at h
      · simp [dir,h,h.not_gt]
      · simp [dir,h]
  · rintro rfl
    constructor
    · rintro ⟨I,h⟩
      change dir _ ≠ none at h
      simp only [plus,signs]
      unfold dir at *
      split_ifs <;> simp_all <;> linarith
    · rintro ⟨I,h⟩
      exact of_not_not fun ne => (active _).mpr ne h

theorem chartTest (w : Word r (r+1+q)) (M : ℕ) (a : Fintype.card (aRows w) ≤ M) (b : 1 ≤ M) :
    ∃ h : (barrier (oriented (chartP r q) Subtype.val (plus w))
      (fun i : zRows w => (frame (chartP r q) i.val).det)).totalDegree < 2*r*M + 4,
    (screen w ∧ 0 < fixedCount _
      (fun i => widen (oriented (chartP r q) Subtype.val (plus w) i)) h (by omega)) ↔
    ∃ y : Fin q × Fin r → ℝ, Function.Injective (chartPoints y) ∧ signs (chartPoints y) = w := by
  obtain ⟨h,e⟩ := fixedMinor (chartP r q) chartDegree Subtype.val
    (fun i : zRows w => i.val) (plus w) M a b
  refine ⟨h,?_⟩
  rw [e]
  constructor
  · rintro ⟨s,y,v⟩
    have eq := (matchAll w (chartPoints y)).mp v
    exact ⟨y,(screenExact y).mp (eq.symm ▸ s),eq⟩
  · rintro ⟨y,j,rfl⟩
    exact ⟨(screenExact y).mpr j,y,(matchAll _ (chartPoints y)).mpr rfl⟩
end
end PG.Arith
