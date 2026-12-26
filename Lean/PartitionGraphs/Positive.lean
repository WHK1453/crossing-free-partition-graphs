import PartitionGraphs.Whole
namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [AddCommGroup I] [Module ℝ I] [DecidableEq I] {d : ℕ} {v : I → E d}


def MoveAt (x : I) (P Q : Finset (Finset I)) : Prop :=
  ∃ (R : Finset (Finset I)) (A B : Finset I), x ∉ A ∧ x ∉ B ∧
    P = insert (insert x A) (insert B R) ∧ Q = insert A (insert (insert x B) R)

def PositivePath (v : I → E d) (h : E d →ₗ[ℝ] ℝ) (S : Finset I) (k : ℕ) :=
  Relation.ReflTransGen fun P Q => Ok v S k P ∧ Ok v S k Q ∧ ∃ x, 0 < h (v x) ∧ MoveAt x P Q

theorem forget {h : E d →ₗ[ℝ] ℝ} {S : Finset I} {k : ℕ} {P Q : Finset (Finset I)}
    (r : PositivePath v h S k P Q) : Rg v S k P Q := by
  unfold PositivePath at r
  induction r with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨a,b,x,_,R,A,B,m⟩ := e
    exact ih.tail ⟨a,b,R,A,B,x,m⟩

theorem mvAt {S : Finset I} {k : ℕ} {P : Finset (Finset I)} (o : Ok v S k P) {X Y : Finset I}
    (hX : X ∈ P) (hY : Y ∈ P) (n : X ≠ Y) {x : I} (hx : x ∈ X) (e : (X.erase x).Nonempty)
    (s : Sc v (insert x Y) (X.erase x))
    (t : ∀ Z ∈ P, Z ≠ X → Z ≠ Y → Sc v (insert x Y) Z) :
    ∃ Q, Ok v S k Q ∧ MoveAt x P Q ∧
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
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, ⟨(P.erase X).erase Y, X.erase x, Y, Finset.notMem_erase x X, xY, ?_, rfl⟩,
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

theorem chPos {S A : Finset I} {k : ℕ} {h : E d →ₗ[ℝ] ℝ} (nA : A.Nonempty)
    (hA : ∀ x ∈ A, 0 < h (v x)) (h0 : ∀ x ∈ S, h (v x) ≠ 0)
    (np : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ c : ℝ, v x ≠ c • v y) :
    ∀ (n : ℕ) (P : Finset (Finset I)) (B : Finset I) (x : I), Ok v S k P → A ∈ P → B ∈ P →
    B ≠ A → x ∈ B → 1 < B.card → 0 < h (v x) →
    (∀ D ∈ P, D ≠ A → 1 < D.card → Sc v (insert x A) (D.erase x)) →
    (∀ Z : Finset I, (∀ z ∈ Z, {z} ∈ P ∧ {z} ≠ A ∧ v z ∈ K v (insert x A)) → Z.card ≤ n) →
    ∃ (Q : Finset (Finset I)) (y : I), PositivePath v h S k P Q ∧ y ∉ A ∧ 0 < h (v y) ∧ insert y A ∈ Q ∧
      ∀ C ∈ P, (∀ x ∈ C, h (v x) < 0) → C ∈ Q := by
  classical
  intro n
  induction n with
  | zero | succ n ih => ?_
  all_goals
    intro P B x o AP BP BA xB B1 hx cl cn
    have sS : ∀ C ∈ P, ∀ y ∈ C, y ∈ S := fun C hC y hy => by
      rw [← o.c]
      exact Finset.mem_biUnion.2 ⟨C, hC, hy⟩
    have xA : x ∉ A := fun q => sj (o.b B BP A AP BA) xB q
    have hB : ∀ y ∈ insert x A, 0 < h (v y) := fun y hy => by
      rcases Finset.mem_insert.1 hy with r | r
      · rw [r]
        exact hx
      · exact hA y r
    have ne : (B.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem xB]
      omega
    have nx : ∀ D ∈ P, D ≠ B → x ∉ D := fun D hD n q => sj (o.b D hD B BP n) q xB
    have sg : ∀ D ∈ P, ¬1 < D.card → ∃ w, D = {w} := fun D hD c => by
      have := Finset.card_pos.2 (o.a D hD)
      exact Finset.card_eq_one.1 (by omega)
    let Z : Finset I := S.filter fun z => {z} ∈ P ∧ {z} ≠ A ∧ v z ∈ K v (insert x A)
    have mZ : ∀ z, z ∈ Z ↔ {z} ∈ P ∧ {z} ≠ A ∧ v z ∈ K v (insert x A) := fun z =>
      ⟨fun q => (Finset.mem_filter.1 q).2, fun q => Finset.mem_filter.2
        ⟨sS _ q.1 z (Finset.mem_singleton_self z), q⟩⟩
    have cZ := cn Z fun z hz => (mZ z).1 hz
    have base : Z = ∅ → ∃ (Q : Finset (Finset I)) (y : I), PositivePath v h S k P Q ∧ y ∉ A ∧
        0 < h (v y) ∧ insert y A ∈ Q ∧ ∀ C ∈ P, (∀ x ∈ C, h (v x) < 0) → C ∈ Q := by
      intro z0
      obtain ⟨Q, oQ, m, q⟩ := mvAt o BP AP BA xB ne (cl B BP BA B1) fun D hD n1 n2 => by
        by_cases c : 1 < D.card
        · have := cl D hD n2 c
          rw [Finset.erase_eq_of_notMem (nx D hD n1)] at this
          exact this
        · obtain ⟨w, rfl⟩ := sg D hD c
          refine s1' hB (h0 w (sS _ hD w (Finset.mem_singleton_self w))) fun g => ?_
          have := (mZ w).2 ⟨hD, n2, g⟩
          rw [z0] at this
          exact Finset.notMem_empty _ this
      refine ⟨Q, x, .single ⟨o, oQ, x, hx, m⟩, xA, hx, (q _).2 (Or.inr (Or.inl rfl)), fun C hC g => ?_⟩
      refine (q C).2 (Or.inr (Or.inr ⟨fun r => ?_, fun r => ?_, hC⟩))
      · rw [r] at g
        exact lt_asymm (g x xB) hx
      · obtain ⟨a, ha⟩ := nA
        rw [r] at g
        exact lt_asymm (g a ha) (hA a ha)
  · exact base (Finset.card_eq_zero.1 (by omega))
  · by_cases z0 : Z = ∅
    · exact base z0
    obtain ⟨z, hz, mz⟩ := Z.exists_min_image (fun z => (Z.filter fun w => v w ∈ K v {x, z}).card)
      (Finset.ne_empty_iff_nonempty.1 z0)
    obtain ⟨zP, zA, zK⟩ := (mZ z).1 hz
    have zS := sS _ zP z (Finset.mem_singleton_self z)
    have xS := sS _ BP x xB
    have hZ : ∀ w ∈ Z, 0 < h (v w) := fun w hw => by
      obtain ⟨wP, _, wK⟩ := (mZ w).1 hw
      exact lt_of_le_of_ne (kg h (fun y hy => (hB y hy).le) wK)
        (h0 w (sS _ wP w (Finset.mem_singleton_self w))).symm
    have z1 := hZ z hz
    have zn : v z ≠ 0 := fun q => by
      rw [q, map_zero] at z1
      exact lt_irrefl _ z1
    have Bz : B ≠ {z} := fun q => by
      rw [q] at B1
      simp at B1
    have xz : x ≠ z := fun q => nx _ zP Bz.symm (by rw [q]; exact Finset.mem_singleton_self z)
    have s3 : ∀ D ∈ P, D ≠ A → 1 < D.card → Sc v (insert z (insert x A)) (D.erase x) :=
      fun D h1 h2 h3 => sz (cl D h1 h2 h3) zK zn
    have i1 : ({x, z} : Finset I) ⊆ insert z (insert x A) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      tauto
    have i2 : insert z A ⊆ insert z (insert x A) :=
      Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    have zA' : v z ∉ K v A := fun q =>
      zn (sk (o.b _ zP A AP zA) (ki (Finset.mem_singleton_self z)) q)
    have xA' : v x ∉ K v A := fun q => by
      have := sk (o.b _ BP A AP BA) (ki xB) q
      rw [this, map_zero] at hx
      exact lt_irrefl _ hx
    have kx : K v {x, z} ⊆ K v (insert x A) := kk fun y hy => by
      rcases Finset.mem_insert.1 hy with r | r
      · rw [r]
        exact ki (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.1 r]
        exact zK
    have kz' : K v (insert z A) ⊆ K v (insert x A) := kk fun y hy => by
      rcases Finset.mem_insert.1 hy with r | r
      · rw [r]
        exact zK
      · exact ki (Finset.mem_insert_of_mem r)
    obtain ⟨Q, oQ, m, q⟩ := mvAt o BP zP Bz xB ne
      ((s3 B BP BA B1).m i1 (Finset.Subset.refl _)) fun D hD n1 n2 => by
        by_cases r : D = A
        · rw [r]
          exact c1 hA hx z1 zK zA'
        by_cases c : 1 < D.card
        · have := (s3 D hD r c).m i1 (Finset.Subset.refl _)
          rw [Finset.erase_eq_of_notMem (nx D hD n1)] at this
          exact this
        · obtain ⟨w, rfl⟩ := sg D hD c
          have wS := sS _ hD w (Finset.mem_singleton_self w)
          have wz : z ≠ w := fun e => n2 (by rw [e])
          refine s1' (h := h) (fun y hy => ?_) (h0 w wS) fun g => ?_
          · rcases Finset.mem_insert.1 hy with r | r
            · rw [r]
              exact hx
            · rw [Finset.mem_singleton.1 r]
              exact z1
          · have wZ := (mZ w).2 ⟨hD, r, kx g⟩
            refine absurd (mz w wZ) (not_le.2 (Finset.card_lt_card ?_))
            refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun c => ?_⟩
            · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
              refine Finset.mem_filter.2 ⟨a1, kk (fun y hy => ?_) a2⟩
              rcases Finset.mem_insert.1 hy with r | r
              · rw [r]
                exact ki (Finset.mem_insert_self _ _)
              · rw [Finset.mem_singleton.1 r]
                exact g
            · have t : z ∈ Z.filter fun w => v w ∈ K v {x, z} :=
                Finset.mem_filter.2 ⟨hz, ki (by simp)⟩
              rw [← c] at t
              exact c3 h hx z1 g (np z zS x xS xz.symm) (np z zS w wS wz)
                (Finset.mem_filter.1 t).2
    have Q1 : insert x {z} ∈ Q := (q _).2 (Or.inr (Or.inl rfl))
    obtain ⟨Q', y, g1, g2, g3, g4, g5⟩ := ih Q (insert x {z}) z oQ
      ((q A).2 (Or.inr (Or.inr ⟨BA.symm, zA.symm, AP⟩))) Q1
      (fun e => xA (by rw [← e]; exact Finset.mem_insert_self _ _)) (by simp)
      (by rw [Finset.card_pair xz]; norm_num) z1 (fun D hD n1 n2 => by
        rcases (q D).1 hD with r | r | ⟨r1, r2, r3⟩
        · rw [r]
          exact (s3 B BP BA B1).m i2 (Finset.erase_subset _ _)
        · have e : (insert x {z} : Finset I).erase z = {x} := by
            rw [Finset.pair_comm, Finset.erase_insert (by simpa using xz.symm)]
          rw [r, e]
          refine s1' (h := h) (fun y hy => ?_) hx.ne' (c2 hA hx zK xA' (np x xS z zS xz))
          rcases Finset.mem_insert.1 hy with r | r
          · rw [r]
            exact z1
          · exact hA y r
        · have := (s3 D r3 n1 n2).m i2 (Finset.Subset.refl _)
          rw [Finset.erase_eq_of_notMem (nx D r3 r1)] at this
          exact this.m (Finset.Subset.refl _) (Finset.erase_subset _ _))
      (fun W hW => by
        have : W ⊆ Z.erase z := by
          intro w hw
          obtain ⟨w1, w2, w3⟩ := hW w hw
          have w4 := kz' w3
          rcases (q _).1 w1 with r | r | ⟨r1, r2, r3⟩
          · exfalso
            have a : w ∈ B.erase x := by
              rw [← r]
              exact Finset.mem_singleton_self w
            have b := sk (cl B BP BA B1) w4 (ki a)
            apply h0 w (sS _ BP w (Finset.mem_of_mem_erase a))
            rw [b, map_zero]
          · exfalso
            have := congrArg Finset.card r
            rw [Finset.card_singleton, Finset.card_pair xz] at this
            omega
          · exact Finset.mem_erase.2 ⟨fun e => r2 (by rw [e]), (mZ w).2 ⟨r3, w2, w4⟩⟩
        have c := Finset.card_le_card this
        rw [Finset.card_erase_of_mem hz] at c
        omega)
    refine ⟨Q', y, .head ⟨o, oQ, x, hx, m⟩ g1, g2, g3, g4, fun C hC g => g5 C ?_ g⟩
    refine (q C).2 (Or.inr (Or.inr ⟨fun r => ?_, fun r => ?_, hC⟩))
    · rw [r] at g
      exact lt_asymm (g x xB) hx
    · rw [r] at g
      exact lt_asymm (g z (Finset.mem_singleton_self z)) z1

end

end PG.Vi
namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [AddCommGroup I] [Module ℝ I] [DecidableEq I] {v : I → E 3}

theorem coPos {S A : Finset I} {k : ℕ} {h : E 3 →ₗ[ℝ] ℝ} {P : Finset (Finset I)} (o : Ok v S k P)
    (AP : A ∈ P) (hA : ∀ x ∈ A, 0 < h (v x)) (h0 : ∀ x ∈ S, h (v x) ≠ 0)
    (np : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ c : ℝ, v x ≠ c • v y)
    (e : ∃ B ∈ P, B ≠ A ∧ 1 < B.card ∧ ∃ x ∈ B, 0 < h (v x)) :
    ∃ (Q : Finset (Finset I)) (y : I), PositivePath v h S k P Q ∧ y ∉ A ∧ 0 < h (v y) ∧ insert y A ∈ Q ∧
      ∀ C ∈ P, (∀ x ∈ C, h (v x) < 0) → C ∈ Q := by
  classical
  have sS : ∀ C ∈ P, ∀ y ∈ C, y ∈ S := fun C hC y hy => by
    rw [← o.c]
    exact Finset.mem_biUnion.2 ⟨C, hC, hy⟩
  have m : ∀ D, D ∈ (P.filter fun D => D ≠ A ∧ 1 < D.card) ↔ D ∈ P ∧ D ≠ A ∧ 1 < D.card :=
    fun D => Finset.mem_filter
  obtain ⟨B, hB, b1, b2, z, hz, hz'⟩ := e
  obtain ⟨U, hU, x, hx, p, c⟩ := key (v := v) (h := h) (D := P.filter fun D => D ≠ A ∧ 1 < D.card)
    (o.a A AP) hA (fun U hU => o.b A AP U ((m U).1 hU).1 ((m U).1 hU).2.1.symm)
    (fun U hU U' hU' n => o.b U ((m U).1 hU).1 U' ((m U').1 hU').1 n)
    (fun U hU x hx y hy => np x (sS U ((m U).1 hU).1 x hx) y (sS U ((m U).1 hU).1 y hy))
    (fun U hU x hx => h0 x (sS U ((m U).1 hU).1 x hx)) ⟨B, (m B).2 ⟨hB, b1, b2⟩, z, hz, hz'⟩
  obtain ⟨U1, U2, U3⟩ := (m U).1 hU
  refine chPos (o.a A AP) hA h0 np S.card P U x o AP U1 U2 hx U3 p
    (fun D h1 h2 h3 => c D ((m D).2 ⟨h1, h2, h3⟩)) fun Z hZ => Finset.card_le_card fun z hz => ?_
  exact sS _ (hZ z hz).1 z (Finset.mem_singleton_self z)


end
end PG.Vi
namespace PG
def P82Full : Prop :=
  ∀ (S : Finset (E 3)) (k : ℕ) (p : E 3) (h : E 3 →ₗ[ℝ] ℝ) (P : Finset (Finset (E 3)))
    (A : Finset (E 3)), Cf S k P → Rd p P → Gn S p → (∀ x ∈ S, h (x - p) ≠ 0) → A ∈ P →
    (∀ x ∈ A, 0 < h (x - p)) → (∃ B ∈ P, B ≠ A ∧ 1 < B.card ∧ ∃ x ∈ B, 0 < h (x - p)) →
    ∃ (Q : Finset (Finset (E 3))) (y : E 3), Rp S k p P Q ∧ Vi.PositivePath (fun x => x - p) h S k P Q ∧ y ∉ A ∧ 0 < h (y - p) ∧
      insert y A ∈ Q ∧ ∀ C ∈ P, (∀ x ∈ C, h (x - p) < 0) → C ∈ Q

theorem p82Full : P82Full := by
  intro S k p h P A c r g h0 AP hA e
  have o := Vi.o1 c r
  obtain ⟨Q, y, a1, a2⟩ := Vi.coPos o AP hA h0 (Vi.gp g) e
  exact ⟨Q, y, Vi.o3 o (Vi.forget a1), a1, a2⟩

end PG
