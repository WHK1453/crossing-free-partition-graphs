import PartitionGraphs.Vi6

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [AddCommGroup I] [Module ℝ I] [DecidableEq I] {d : ℕ} {v : I → E d}

theorem kk {U W : Finset I} (a : ∀ x ∈ U, v x ∈ K v W) : K v U ⊆ K v W := by
  rintro y ⟨w, p, rfl⟩
  exact Finset.sum_induction _ (· ∈ K v W) (fun _ _ => ka) (k0 W) fun x hx => ks (p x) (a x hx)

theorem k1 {z : I} {y : E d} (a : y ∈ K v {z}) : ∃ c : ℝ, 0 ≤ c ∧ y = c • v z := by
  obtain ⟨w, p, rfl⟩ := a
  exact ⟨w z, p z, by simp⟩

theorem k2 {x z : I} {y : E d} (a : y ∈ K v {x, z}) :
    ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ y = b • v x + c • v z := by
  obtain ⟨t, h, b, b0, e⟩ := kn a
  obtain ⟨c, c0, r⟩ := k1 h
  exact ⟨b, c, b0, c0, by rw [e, r, add_comm]⟩

theorem sz {W D : Finset I} {z : I} (s : Sc v W D) (a : v z ∈ K v W) (n : v z ≠ 0) :
    Sc v (insert z W) D := by
  obtain ⟨f, p, q⟩ := s
  refine ⟨f, fun x hx => ?_, q⟩
  rcases Finset.mem_insert.1 hx with r | r
  · rw [r]
    by_contra c
    exact n (kz f p a (not_lt.1 c))
  · exact p x r

theorem s1' {W : Finset I} {w : I} {h : E d →ₗ[ℝ] ℝ} (hW : ∀ x ∈ W, 0 < h (v x))
    (hw : h (v w) ≠ 0) (n : v w ∉ K v W) : Sc v W {w} := by
  rcases lt_or_gt_of_ne hw with p | p
  · refine ⟨h, hW, fun x hx => ?_⟩
    rw [Finset.mem_singleton.1 hx]
    exact p
  · refine al h h hW (fun x hx => ?_) fun y a b => ?_
    · rw [Finset.mem_singleton.1 hx]
      exact p
    · obtain ⟨c, c0, e⟩ := k1 b
      rcases c0.lt_or_eq with q | q
      · exfalso
        apply n
        have := ks (inv_nonneg.2 c0) a
        rw [e, smul_smul, inv_mul_cancel₀ q.ne', one_smul] at this
        exact this
      · rw [e, ← q, zero_smul]

structure Ok (v : I → E d) (S : Finset I) (k : ℕ) (P : Finset (Finset I)) : Prop where
  a : ∀ A ∈ P, A.Nonempty
  b : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Sc v A B
  c : P.biUnion id = S
  d : P.card = k

theorem sj {X Y : Finset I} (h : Sc v X Y) {x : I} (a : x ∈ X) (b : x ∈ Y) : False := by
  obtain ⟨f, p, q⟩ := h
  exact lt_asymm (p x a) (q x b)

theorem mv {S : Finset I} {k : ℕ} {P : Finset (Finset I)} (o : Ok v S k P) {X Y : Finset I}
    (hX : X ∈ P) (hY : Y ∈ P) (n : X ≠ Y) {x : I} (hx : x ∈ X) (e : (X.erase x).Nonempty)
    (s : Sc v (insert x Y) (X.erase x))
    (t : ∀ Z ∈ P, Z ≠ X → Z ≠ Y → Sc v (insert x Y) Z) :
    ∃ Q, Ok v S k Q ∧ Mv P Q ∧
      ∀ Z, Z ∈ Q ↔ Z = X.erase x ∨ Z = insert x Y ∨ (Z ≠ X ∧ Z ≠ Y ∧ Z ∈ P) := by
  have xY : x ∉ Y := fun h => sj (o.b X hX Y hY n) hx h
  have m : ∀ Z, Z ∈ insert (X.erase x) (insert (insert x Y) ((P.erase X).erase Y)) ↔
      Z = X.erase x ∨ Z = insert x Y ∨ (Z ≠ X ∧ Z ≠ Y ∧ Z ∈ P) := by
    intro Z
    simp only [Finset.mem_insert, Finset.mem_erase]
    tauto
  have X1 : ∀ Z ∈ P, Z ≠ X → Sc v (X.erase x) Z := fun Z h n' =>
    (o.b X hX Z h n'.symm).m (Finset.erase_subset _ _) (Finset.Subset.refl _)
  have hY' : Y ∈ P.erase X := Finset.mem_erase.2 ⟨n.symm, hY⟩
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, ⟨(P.erase X).erase Y, X.erase x, Y, x, Finset.notMem_erase x X, xY, ?_, rfl⟩,
    m⟩
  · intro Z hZ
    rcases (m Z).1 hZ with h | h | h
    · rw [h]
      exact e
    · rw [h]
      exact Finset.insert_nonempty _ _
    · exact o.a Z h.2.2
  · intro Z hZ Z' hZ' q
    rcases (m Z).1 hZ with h | h | h <;> rcases (m Z').1 hZ' with h' | h' | h'
    · exact absurd (h.trans h'.symm) q
    · rw [h, h']
      exact s.s
    · rw [h]
      exact X1 _ h'.2.2 h'.1
    · rw [h, h']
      exact s
    · exact absurd (h.trans h'.symm) q
    · rw [h]
      exact t _ h'.2.2 h'.1 h'.2.1
    · rw [h']
      exact (X1 _ h.2.2 h.1).s
    · rw [h']
      exact (t _ h.2.2 h.1 h.2.1).s
    · exact o.b _ h.2.2 _ h'.2.2 q
  · rw [← o.c]
    ext y
    simp only [Finset.mem_biUnion, id]
    constructor
    · rintro ⟨Z, hZ, hy⟩
      rcases (m Z).1 hZ with h | h | h
      · rw [h] at hy
        exact ⟨X, hX, Finset.mem_of_mem_erase hy⟩
      · rw [h] at hy
        rcases Finset.mem_insert.1 hy with r | r
        · exact ⟨X, hX, by rw [r]; exact hx⟩
        · exact ⟨Y, hY, r⟩
      · exact ⟨Z, h.2.2, hy⟩
    · rintro ⟨Z, hZ, hy⟩
      by_cases h : Z = X
      · by_cases r : y = x
        · exact ⟨_, (m _).2 (Or.inr (Or.inl rfl)), by rw [r]; exact Finset.mem_insert_self _ _⟩
        · exact ⟨_, (m _).2 (Or.inl rfl), Finset.mem_erase.2 ⟨r, by rw [← h]; exact hy⟩⟩
      · by_cases h' : Z = Y
        · exact ⟨_, (m _).2 (Or.inr (Or.inl rfl)), Finset.mem_insert_of_mem (by
            rw [← h']
            exact hy)⟩
        · exact ⟨Z, (m _).2 (Or.inr (Or.inr ⟨h, h', hZ⟩)), hy⟩
  · have n1 : insert x Y ∉ (P.erase X).erase Y := fun h => by
      have h := (Finset.mem_erase.1 (Finset.mem_erase.1 h).2)
      exact sj (o.b _ h.2 X hX h.1) (Finset.mem_insert_self x Y) hx
    have n2 : X.erase x ∉ insert (insert x Y) ((P.erase X).erase Y) := fun h => by
      rcases Finset.mem_insert.1 h with r | r
      · exact Finset.notMem_erase x X (by rw [r]; exact Finset.mem_insert_self _ _)
      · have h := (Finset.mem_erase.1 (Finset.mem_erase.1 r).2)
        obtain ⟨y, hy⟩ := e
        exact sj (o.b _ h.2 X hX h.1) hy (Finset.mem_of_mem_erase hy)
    rw [Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1,
      Finset.card_erase_of_mem hY', Finset.card_erase_of_mem hX, ← o.d]
    have := Finset.card_pos.2 ⟨Y, hY'⟩
    rw [Finset.card_erase_of_mem hX] at this
    omega
  · rw [Finset.insert_erase hx, Finset.insert_erase hY', Finset.insert_erase hX]

def Rg (v : I → E d) (S : Finset I) (k : ℕ) : Finset (Finset I) → Finset (Finset I) → Prop :=
  Relation.ReflTransGen fun P Q => Ok v S k P ∧ Ok v S k Q ∧ Mv P Q

end

end PG.Vi
