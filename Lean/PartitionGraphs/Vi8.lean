import PartitionGraphs.Vi7

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

variable {I : Type*} [AddCommGroup I] [Module ℝ I] [DecidableEq I] {d : ℕ} {v : I → E d}

theorem c1 {A : Finset I} {x z : I} {h : E d →ₗ[ℝ] ℝ} (hA : ∀ x ∈ A, 0 < h (v x))
    (hx : 0 < h (v x)) (hz : 0 < h (v z)) (m : v z ∈ K v (insert x A)) (n : v z ∉ K v A) :
    Sc v {x, z} A := by
  refine al h h (fun y hy => ?_) hA fun y a b => ?_
  · rcases Finset.mem_insert.1 hy with r | r
    · rw [r]
      exact hx
    · rw [Finset.mem_singleton.1 r]
      exact hz
  · obtain ⟨α, β, α0, β0, e⟩ := k2 a
    obtain ⟨c, hc, s, s0, g⟩ := kn m
    rcases α0.lt_or_eq with p | p
    · exfalso
      have q : 0 < α + s * β := add_pos_of_pos_of_nonneg p (mul_nonneg s0 β0)
      have k : v z = (α + s * β)⁻¹ • (α • c + s • y) := by
        rw [eq_inv_smul_iff₀ q.ne', e]
        calc (α + s * β) • v z = α • v z + (s * β) • v z := add_smul _ _ _
          _ = α • (c + s • v x) + (s * β) • v z := by rw [← g]
          _ = _ := by module
      apply n
      rw [k]
      exact ks (inv_nonneg.2 q.le) (ka (ks α0 hc) (ks s0 b))
    · rw [← p, zero_smul, zero_add] at e
      rcases β0.lt_or_eq with q | q
      · exfalso
        apply n
        have := ks (inv_nonneg.2 β0) b
        rw [e, smul_smul, inv_mul_cancel₀ q.ne', one_smul] at this
        exact this
      · rw [e, ← q, zero_smul]

theorem c2 {A : Finset I} {x z : I} {h : E d →ₗ[ℝ] ℝ} (hA : ∀ x ∈ A, 0 < h (v x))
    (hx : 0 < h (v x)) (m : v z ∈ K v (insert x A)) (n : v x ∉ K v A)
    (np : ∀ c : ℝ, v x ≠ c • v z) : v x ∉ K v (insert z A) := by
  intro m'
  obtain ⟨c, hc, s, s0, g⟩ := kn m
  obtain ⟨a, ha, t, t0, e⟩ := kn m'
  have k : (1 - t * s) • v x = a + t • c := by
    calc (1 - t * s) • v x = v x - (t * s) • v x := by module
      _ = a + t • v z - (t * s) • v x := by rw [← e]
      _ = a + t • (c + s • v x) - (t * s) • v x := by rw [← g]
      _ = _ := by module
  have a0 := kg h (fun x hx => (hA x hx).le) ha
  have c0 := kg h (fun x hx => (hA x hx).le) hc
  have q := congrArg h k
  rw [map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul] at q
  have tc := mul_nonneg t0 c0
  by_cases p : 0 < 1 - t * s
  · apply n
    have : v x = (1 - t * s)⁻¹ • (a + t • c) := by rw [eq_inv_smul_iff₀ p.ne', k]
    rw [this]
    exact ks (inv_nonneg.2 p.le) (ka ha (ks t0 hc))
  · have := mul_nonneg (neg_nonneg.2 (not_lt.1 p)) hx.le
    have z := kz h hA ha (by linarith)
    rw [z, zero_add] at e
    exact np t e

theorem c3 {x z w : I} (h : E d →ₗ[ℝ] ℝ) (hx : 0 < h (v x)) (hz : 0 < h (v z))
    (m : v w ∈ K v {x, z}) (n1 : ∀ c : ℝ, v z ≠ c • v x)
    (n2 : ∀ c : ℝ, v z ≠ c • v w) : v z ∉ K v {x, w} := by
  have p : v z ∉ K v {x} := fun m => by
    obtain ⟨c, _, e⟩ := k1 m
    exact n1 c e
  have q := c2 (A := {x}) (x := z) (z := w) (h := h) (fun y hy => by
    rw [Finset.mem_singleton.1 hy]
    exact hx) hz (by rw [Finset.pair_comm]; exact m) p n2
  rw [Finset.pair_comm]
  exact q

theorem ch {S A : Finset I} {k : ℕ} {h : E d →ₗ[ℝ] ℝ} (nA : A.Nonempty)
    (hA : ∀ x ∈ A, 0 < h (v x)) (h0 : ∀ x ∈ S, h (v x) ≠ 0)
    (np : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ c : ℝ, v x ≠ c • v y) :
    ∀ (n : ℕ) (P : Finset (Finset I)) (B : Finset I) (x : I), Ok v S k P → A ∈ P → B ∈ P →
    B ≠ A → x ∈ B → 1 < B.card → 0 < h (v x) →
    (∀ D ∈ P, D ≠ A → 1 < D.card → Sc v (insert x A) (D.erase x)) →
    (∀ Z : Finset I, (∀ z ∈ Z, {z} ∈ P ∧ {z} ≠ A ∧ v z ∈ K v (insert x A)) → Z.card ≤ n) →
    ∃ (Q : Finset (Finset I)) (y : I), Rg v S k P Q ∧ y ∉ A ∧ 0 < h (v y) ∧ insert y A ∈ Q ∧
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
    have base : Z = ∅ → ∃ (Q : Finset (Finset I)) (y : I), Rg v S k P Q ∧ y ∉ A ∧
        0 < h (v y) ∧ insert y A ∈ Q ∧ ∀ C ∈ P, (∀ x ∈ C, h (v x) < 0) → C ∈ Q := by
      intro z0
      obtain ⟨Q, oQ, m, q⟩ := mv o BP AP BA xB ne (cl B BP BA B1) fun D hD n1 n2 => by
        by_cases c : 1 < D.card
        · have := cl D hD n2 c
          rw [Finset.erase_eq_of_notMem (nx D hD n1)] at this
          exact this
        · obtain ⟨w, rfl⟩ := sg D hD c
          refine s1' hB (h0 w (sS _ hD w (Finset.mem_singleton_self w))) fun g => ?_
          have := (mZ w).2 ⟨hD, n2, g⟩
          rw [z0] at this
          exact Finset.notMem_empty _ this
      refine ⟨Q, x, .single ⟨o, oQ, m⟩, xA, hx, (q _).2 (Or.inr (Or.inl rfl)), fun C hC g => ?_⟩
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
    obtain ⟨Q, oQ, m, q⟩ := mv o BP zP Bz xB ne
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
    refine ⟨Q', y, .head ⟨o, oQ, m⟩ g1, g2, g3, g4, fun C hC g => g5 C ?_ g⟩
    refine (q C).2 (Or.inr (Or.inr ⟨fun r => ?_, fun r => ?_, hC⟩))
    · rw [r] at g
      exact lt_asymm (g x xB) hx
    · rw [r] at g
      exact lt_asymm (g z (Finset.mem_singleton_self z)) z1

end

end PG.Vi
