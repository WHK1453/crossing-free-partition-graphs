import PartitionGraphs.Negative
import PartitionGraphs.Small

namespace PG

noncomputable section

variable {d : ℕ}

theorem wk {W : Type*} {K : SimpleGraph W} {T : W → Prop} (h : ∀ u v, K.Adj u v → T u → T v)
    {u v : W} (r : K.Reachable u v) (t : T u) : T v := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact t
  | cons a _ ih => exact ih (h _ _ a t)

theorem at1 {S A B : Finset (E d)} {H : E d → ℝ} {q : E d} (hH : Ae H)
    (h0 : ∀ x ∈ S, H x = 0) (h1 : H q = 1) (a : A ⊆ S) (b : B ⊆ S) (s : Sp A B) :
    Sp (insert q A) B := by
  obtain ⟨F, f1, f2, f3⟩ := sp_o s
  refine sp_i (fun x => 1 * F x + (1 + |F q|) * H x + 0) (ae_c 1 (1 + |F q|) 0 f1 hH)
    (fun x hx => ?_) fun x hx => ?_
  · show 0 < 1 * F x + (1 + |F q|) * H x + 0
    rcases Finset.mem_insert.1 hx with g | g
    · rw [g, h1]
      have := neg_abs_le (F q)
      linarith
    · rw [h0 x (a g)]
      have := f2 x g
      linarith
  · show 1 * F x + (1 + |F q|) * H x + 0 < 0
    rw [h0 x (b hx)]
    have := f3 x hx
    linarith

theorem dl {S : Finset (E d)} {k : ℕ} {Q : Finset (Finset (E d))} {q : E d} (hq : q ∉ S)
    (c : Cf (insert q S) k Q) (h : ∀ Y ∈ Q, (Y.erase q).Nonempty) :
    Cf S k (Q.image fun Y => Y.erase q) := by
  have m : ∀ X ∈ Q.image fun Y => Y.erase q, ∃ Y ∈ Q, Y.erase q = X := fun X hX =>
    Finset.mem_image.1 hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨Y, hY, e⟩ := m X hX
    rw [← e]
    exact h Y hY
  · intro X hX X' hX' n
    obtain ⟨Y, hY, e⟩ := m X hX
    obtain ⟨Y', hY', e'⟩ := m X' hX'
    have u : Y ≠ Y' := by
      intro w
      apply n
      rw [← e, ← e', w]
    rw [← e, ← e']
    exact ((c.b Y hY Y' hY' u).mono_right (hu_mono (Finset.erase_subset _ _))).mono_left
      (hu_mono (Finset.erase_subset _ _))
  · ext y
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨X, hX, hy⟩
      obtain ⟨Y, hY, e⟩ := m X hX
      have hy' : y ∈ X := hy
      rw [← e] at hy'
      have g := Finset.mem_erase.1 hy'
      rcases Finset.mem_insert.1 (cf_s c hY g.2) with l | l
      · exact absurd l g.1
      · exact l
    · intro hy
      obtain ⟨Y, hY, g⟩ := cf_x c (Finset.mem_insert_of_mem hy)
      refine ⟨Y.erase q, Finset.mem_image_of_mem _ hY, ?_⟩
      show y ∈ Y.erase q
      refine Finset.mem_erase.2 ⟨fun l => hq ?_, g⟩
      rw [← l]
      exact hy
  · rw [Finset.card_image_of_injOn, c.d]
    intro Y hY Y' hY' e
    have e' : Y.erase q = Y'.erase q := e
    obtain ⟨y, hy⟩ := h Y (Finset.mem_coe.1 hY)
    have g := Finset.mem_of_mem_erase hy
    rw [e'] at hy
    exact cf_q c (Finset.mem_coe.1 hY) (Finset.mem_coe.1 hY') g (Finset.mem_of_mem_erase hy)

def Tt (P : Finset (Finset (E d))) (q : E d) (Q : Finset (Finset (E d))) : Prop :=
  ∃ A ∈ P, Q = insert (insert q A) (P.erase A)

theorem at2 {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} {H : E d → ℝ} {q : E d}
    (hH : Ae H) (h0 : ∀ x ∈ S, H x = 0) (h1 : H q = 1) (c : Cf S k P) {A : Finset (E d)}
    (a : A ∈ P) : Cf (insert q S) k (insert (insert q A) (P.erase A)) := by
  have qS : q ∉ S := fun h => by
    have := h0 q h
    linarith
  have m : ∀ B ∈ P.erase A, B ≠ A ∧ B ∈ P := fun B b => Finset.mem_erase.1 b
  have s : ∀ B ∈ P.erase A, Sp (insert q A) B := fun B b =>
    at1 hH h0 h1 (cf_s c a) (cf_s c (m B b).2) (cf_p c a (m B b).2 (m B b).1.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.1 hX with g | g
    · rw [g]
      exact Finset.insert_nonempty q A
    · exact c.a X (m X g).2
  · intro X hX Y hY n
    rcases Finset.mem_insert.1 hX with g | g
    · rcases Finset.mem_insert.1 hY with l | l
      · exact absurd (g.trans l.symm) n
      · rw [g]
        exact (s Y l).dj
    · rcases Finset.mem_insert.1 hY with l | l
      · rw [l]
        exact (s X g).symm.dj
      · exact c.b X (m X g).2 Y (m Y l).2 n
  · have e := c.c
    rw [← Finset.insert_erase a, Finset.biUnion_insert] at e
    have e' : A ∪ (P.erase A).biUnion id = S := e
    rw [Finset.biUnion_insert]
    show insert q A ∪ (P.erase A).biUnion id = insert q S
    rw [Finset.insert_union, e']
  · have u : insert q A ∉ P.erase A := fun b =>
      qS (cf_s c (m _ b).2 (Finset.mem_insert_self q A))
    have v := Finset.card_erase_of_mem a
    have w := Finset.card_pos.2 ⟨A, a⟩
    have x := c.d
    rw [Finset.card_insert_of_notMem u]
    omega

theorem cl {S : Finset (E d)} {k : ℕ} {P Q Q' : Finset (Finset (E d))} {q : E d}
    (qS : q ∉ S) (c : Cf S k P)
    (i : ∀ P', Cf S k P' → P ≠ P' → ¬Mv P P') (b : ∀ A ∈ P, 1 < A.card)
    (cQ : Cf (insert q S) k Q) (cQ' : Cf (insert q S) k Q') (m : Mv Q Q') (t : Tt P q Q) :
    Tt P q Q' := by
  obtain ⟨A, a, e⟩ := t
  obtain ⟨R, X, B, x, xX, xB, e1, e2⟩ := m
  have qP : ∀ Y ∈ P, q ∉ Y := fun Y hY h => qS (cf_s c hY h)
  have uQ : insert x X ∈ Q := by
    rw [e1]
    exact Finset.mem_insert_self _ _
  have bQ : B ∈ Q := by
    rw [e1]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have RQ : ∀ Y ∈ R, Y ∈ Q := by
    intro Y hY
    rw [e1]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hY)
  have XQ' : X ∈ Q' := by
    rw [e2]
    exact Finset.mem_insert_self _ _
  have BQ' : insert x B ∈ Q' := by
    rw [e2]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have RQ' : ∀ Y ∈ R, Y ∈ Q' := by
    intro Y hY
    rw [e2]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hY)
  have AQ : insert q A ∈ Q := by
    rw [e]
    exact Finset.mem_insert_self _ _
  by_cases w : x = q
  · rw [w] at xX xB uQ BQ' e1 e2
    have h1 : insert q X = insert q A := cf_q cQ uQ AQ (Finset.mem_insert_self _ _)
      (Finset.mem_insert_self _ _)
    have h2 : X = A := by
      have h := congrArg (fun Y : Finset (E d) => Y.erase q) h1
      have h' : (insert q X).erase q = (insert q A).erase q := h
      rw [Finset.erase_insert xX, Finset.erase_insert (qP A a)] at h'
      exact h'
    rw [← h2] at a e
    have uR : insert q X ∉ R := by
      intro h
      obtain ⟨y, hy⟩ := cQ'.a X XQ'
      have g := cf_q cQ' XQ' (RQ' _ h) hy (Finset.mem_insert_of_mem hy)
      apply xX
      rw [g]
      exact Finset.mem_insert_self _ _
    have uB : insert q X ∉ insert B R := by
      intro h
      rcases Finset.mem_insert.1 h with g | g
      · apply xB
        rw [← g]
        exact Finset.mem_insert_self _ _
      · exact uR g
    have uP : insert q X ∉ P.erase X := fun h =>
      qP _ (Finset.mem_of_mem_erase h) (Finset.mem_insert_self _ _)
    have h3 : insert B R = P.erase X := by
      have h := congrArg (fun Y : Finset (Finset (E d)) => Y.erase (insert q X)) (e1.symm.trans e)
      have h' : (insert (insert q X) (insert B R)).erase (insert q X) =
          (insert (insert q X) (P.erase X)).erase (insert q X) := h
      rw [Finset.erase_insert uB, Finset.erase_insert uP] at h'
      exact h'
    have BP : B ∈ P.erase X := by
      rw [← h3]
      exact Finset.mem_insert_self _ _
    have BP' := Finset.mem_erase.1 BP
    have bR : B ∉ R := by
      intro h
      obtain ⟨y, hy⟩ := cQ.a B bQ
      have g := cf_q cQ' (RQ' B h) BQ' hy (Finset.mem_insert_of_mem hy)
      apply xB
      rw [g]
      exact Finset.mem_insert_self _ _
    refine ⟨B, BP'.2, ?_⟩
    have h4 : P = insert X (insert B R) := by
      rw [h3]
      exact (Finset.insert_erase a).symm
    have h5 : P.erase B = insert X R := by
      rw [h4, Finset.erase_insert_of_ne BP'.1.symm, Finset.erase_insert bR]
    rw [h5, e2]
    exact Finset.insert_comm _ _ _
  · exfalso
    have iA : ∀ Y ∈ P.erase A, Y.erase q = Y := fun Y hY =>
      Finset.erase_eq_of_notMem (qP Y (Finset.mem_of_mem_erase hY))
    have mQ : ∀ Y ∈ Q, Y.erase q ∈ P := by
      intro Y hY
      rw [e] at hY
      rcases Finset.mem_insert.1 hY with g | g
      · rw [g, Finset.erase_insert (qP A a)]
        exact a
      · rw [iA Y g]
        exact Finset.mem_of_mem_erase g
    have g1 : P = Q.image fun Y => Y.erase q := by
      ext Y
      rw [Finset.mem_image]
      constructor
      · intro hY
        by_cases l : Y = A
        · refine ⟨insert q A, AQ, ?_⟩
          show (insert q A).erase q = Y
          rw [Finset.erase_insert (qP A a), l]
        · have hY' : Y ∈ P.erase A := Finset.mem_erase.2 ⟨l, hY⟩
          refine ⟨Y, ?_, iA Y hY'⟩
          rw [e]
          exact Finset.mem_insert_of_mem hY'
      · rintro ⟨Z, hZ, l⟩
        rw [← l]
        exact mQ Z hZ
    have g2 : (insert x X).erase q = insert x (X.erase q) := Finset.erase_insert_of_ne w
    have g3 : (insert x B).erase q = insert x (B.erase q) := Finset.erase_insert_of_ne w
    have xX' : x ∉ X.erase q := fun h => xX (Finset.mem_of_mem_erase h)
    have g4 : (X.erase q).Nonempty := by
      have h := b _ (mQ _ uQ)
      rw [g2] at h
      have h' := Finset.card_insert_le x (X.erase q)
      exact Finset.card_pos.1 (by omega)
    have cf : Cf S k (Q'.image fun Y => Y.erase q) := by
      refine dl qS cQ' fun Y hY => ?_
      rw [e2] at hY
      rcases Finset.mem_insert.1 hY with g | g
      · rw [g]
        exact g4
      · rcases Finset.mem_insert.1 g with g | g
        · rw [g, g3]
          exact Finset.insert_nonempty _ _
        · exact c.a _ (mQ Y (RQ Y g))
    have mv : Mv P (Q'.image fun Y => Y.erase q) := by
      refine ⟨R.image fun Y => Y.erase q, X.erase q, B.erase q, x, xX',
        fun h => xB (Finset.mem_of_mem_erase h), ?_, ?_⟩
      · rw [g1, e1, Finset.image_insert, Finset.image_insert, g2]
      · rw [e2, Finset.image_insert, Finset.image_insert, g3]
    refine i _ cf (fun l => ?_) mv
    have k1 : X.erase q ∈ P := by
      rw [l]
      exact Finset.mem_image_of_mem _ XQ'
    have k2 : insert x (X.erase q) ∈ P := by
      rw [← g2]
      exact mQ _ uQ
    obtain ⟨y, hy⟩ := g4
    have k3 := cf_q c k1 k2 hy (Finset.mem_insert_of_mem hy)
    apply xX'
    rw [k3]
    exact Finset.mem_insert_self _ _

theorem ni {S : Finset (E d)} {k : ℕ} {H : E d → ℝ} {q : E d} (hH : Ae H)
    (h0 : ∀ x ∈ S, H x = 0) (h1 : H q = 1) (k2 : 2 ≤ k) (kS : k < S.card)
    {Q : Finset (Finset (E d))} (c : Cf (insert q S) k Q) :
    ∃ Q', Cf (insert q S) k Q' ∧ Q ≠ Q' ∧ Mv Q Q' := by
  have qS : q ∉ S := fun h => by
    have := h0 q h
    linarith
  obtain ⟨X, hX, qX⟩ := cf_x c (Finset.mem_insert_self q S)
  have os : ∀ Y ∈ Q, Y ≠ X → Y ⊆ S := by
    intro Y hY n y hy
    rcases Finset.mem_insert.1 (cf_s c hY hy) with g | g
    · rw [g] at hy
      exact absurd (cf_q c hY hX hy qX) n
    · exact g
  by_cases s : X = {q}
  · obtain ⟨Y, hY, n, hc⟩ : ∃ Y ∈ Q, Y ≠ X ∧ 1 < Y.card := by
      by_contra g
      have g' : ∀ Y ∈ Q, Y.card ≤ 1 := by
        intro Y hY
        by_cases l : Y = X
        · rw [l, s, Finset.card_singleton]
        · by_contra l'
          exact g ⟨Y, hY, l, by omega⟩
      have u : (Q.biUnion id).card ≤ Q.card * 1 := Finset.card_biUnion_le_card_mul Q id 1 g'
      rw [c.c, c.d, Finset.card_insert_of_notMem qS] at u
      omega
    obtain ⟨R, r, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ds c hY hX n
    have YS := os Y hY n
    have Yn : Y.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, e⟩ := ex_p Yn
    obtain ⟨pY, J, j1, j2, j3⟩ := e
    have t1 : Sp {p} (Y.erase p) := sp_i J j1
      (fun x hx => by
        rw [Finset.mem_singleton.1 hx]
        exact j2)
      fun x hx => j3 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
    have pS : ({p} : Finset (E d)) ⊆ S := Finset.singleton_subset_iff.2 (YS pY)
    have eS : Y.erase p ⊆ S := (Finset.erase_subset _ _).trans YS
    have CS : ∀ C ∈ R, C ⊆ S := by
      intro C hC
      refine os C ?_ fun l => r2 (by rw [← l]; exact hC)
      rw [r]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC)
    have pc : (insert q {p} : Finset (E d)) = insert p X := by
      rw [s]
      exact Finset.pair_comm q p
    have t2 : Sp (insert p X) (Y.erase p) := by
      rw [← pc]
      exact at1 hH h0 h1 pS eS t1
    have t3 : ∀ C ∈ R, Sp C (insert p X) := by
      intro C hC
      have v := sp_m (r5 C hC) (Finset.Subset.refl _) (Finset.singleton_subset_iff.2 pY)
      rw [← pc]
      exact (at1 hH h0 h1 pS (CS C hC) v.symm).symm
    have en : (Y.erase p).Nonempty := by
      have v := Finset.card_erase_of_mem pY
      exact Finset.card_pos.1 (by omega)
    have pX : p ∉ X := by
      intro h
      rw [s] at h
      apply qS
      rw [← Finset.mem_singleton.1 h]
      exact YS pY
    have s' : insert q S = Y.erase p ∪ (insert p X ∪ R.biUnion id) := by
      rw [r8]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (u | u | u)
        · by_cases l : y = p
          · exact Or.inr (Or.inl (Or.inl l))
          · exact Or.inl ⟨l, u⟩
        · exact Or.inr (Or.inl (Or.inr u))
        · exact Or.inr (Or.inr u)
      · rintro (⟨_, u⟩ | (u | u) | u)
        · exact Or.inl u
        · rw [u]
          exact Or.inl pY
        · exact Or.inr (Or.inl u)
        · exact Or.inr (Or.inr u)
    have cf := mk2 en (Finset.insert_nonempty p X) t2.symm r4
      (fun C hC => sp_m (r5 C hC) (Finset.Subset.refl _) (Finset.erase_subset _ _)) t3 r7 s' r3
    refine ⟨_, cf, fun l => ?_, ⟨R, Y.erase p, X, p, Finset.notMem_erase p Y, pX, ?_, rfl⟩⟩
    · have v : Y.erase p ∈ Q := by
        rw [l]
        exact Finset.mem_insert_self _ _
      obtain ⟨y, hy⟩ := en
      have w := cf_q c v hY hy (Finset.mem_of_mem_erase hy)
      apply Finset.notMem_erase p Y
      rw [w]
      exact pY
    · rw [r, Finset.insert_erase pY]
  · obtain ⟨Y, y1⟩ : ∃ Y, Y ∈ Q.erase X := by
      have t := Finset.card_erase_of_mem hX
      have u := c.d
      exact Finset.card_pos.1 (by omega)
    have hY := Finset.mem_erase.1 y1
    obtain ⟨R, r, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ds c hX hY.2 hY.1.symm
    have YS := os Y hY.2 hY.1
    have eS : X.erase q ⊆ S := by
      intro y hy
      have g := Finset.mem_erase.1 hy
      rcases Finset.mem_insert.1 (cf_s c hX g.2) with l | l
      · exact absurd l g.1
      · exact l
    have CS : ∀ C ∈ R, C ⊆ S := by
      intro C hC
      refine os C ?_ fun l => r1 (by rw [← l]; exact hC)
      rw [r]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC)
    have xy := cf_p c hX hY.2 hY.1.symm
    have t2 : Sp (insert q Y) (X.erase q) :=
      at1 hH h0 h1 YS eS (sp_m xy.symm (Finset.Subset.refl _) (Finset.erase_subset _ _))
    have en : (X.erase q).Nonempty := by
      by_contra g
      apply s
      have g' := Finset.not_nonempty_iff_eq_empty.1 g
      rw [← Finset.insert_erase qX, g'] <;> simp
    have qY : q ∉ Y := fun h => qS (YS h)
    have s' : insert q S = X.erase q ∪ (insert q Y ∪ R.biUnion id) := by
      rw [r8]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (u | u | u)
        · by_cases l : y = q
          · exact Or.inr (Or.inl (Or.inl l))
          · exact Or.inl ⟨l, u⟩
        · exact Or.inr (Or.inl (Or.inr u))
        · exact Or.inr (Or.inr u)
      · rintro (⟨_, u⟩ | (u | u) | u)
        · exact Or.inl u
        · rw [u]
          exact Or.inl qX
        · exact Or.inr (Or.inl u)
        · exact Or.inr (Or.inr u)
    have cf := mk2 en (Finset.insert_nonempty q Y) t2.symm r4
      (fun C hC => sp_m (r5 C hC) (Finset.Subset.refl _) (Finset.erase_subset _ _))
      (fun C hC => (at1 hH h0 h1 YS (CS C hC) (r6 C hC).symm).symm) r7 s' r3
    refine ⟨_, cf, fun l => ?_, ⟨R, X.erase q, Y, q, Finset.notMem_erase q X, qY, ?_, rfl⟩⟩
    · have v : X.erase q ∈ Q := by
        rw [l]
        exact Finset.mem_insert_self _ _
      obtain ⟨y, hy⟩ := en
      have w := cf_q c v hX hy (Finset.mem_of_mem_erase hy)
      apply Finset.notMem_erase q X
      rw [w]
      exact qX
    · rw [r, Finset.insert_erase qX]

theorem lf {S : Finset (E d)} {k : ℕ} {H : E d → ℝ} {q : E d} (hH : Ae H)
    (h0 : ∀ x ∈ S, H x = 0) (h1 : H q = 1) (k2 : 2 ≤ k) (kS : k < S.card) (P : Vx S k)
    (i : (G S k).IsIsolated P) (b : ∀ A ∈ P.1, 1 < A.card) :
    ¬(G (insert q S) k).Connected ∧ ∀ Q, ¬(G (insert q S) k).IsIsolated Q := by
  have qS : q ∉ S := fun h => by
    have := h0 q h
    linarith
  have c := P.2
  constructor
  · intro cn
    obtain ⟨A, a⟩ : P.1.Nonempty := by
      have := c.d
      exact Finset.card_pos.1 (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨⟨N, n⟩⟩ := ex S m (by omega) (by omega)
    have cf := cf_j (ae_c 1 0 (-(1 / 2)) hH hH)
      (fun x hx => by
        show 1 * H x + 0 * H x + -(1 / 2) < 0
        rw [h0 x hx]
        norm_num)
      (fun x hx => by
        show 0 < 1 * H x + 0 * H x + -(1 / 2)
        rw [Finset.mem_singleton.1 hx, h1]
        norm_num) n (one {q} (Finset.singleton_nonempty q))
    rw [Finset.union_comm S {q}, ← Finset.insert_eq] at cf
    let u : Vx (insert q S) (m + 1) := ⟨_, at2 hH h0 h1 c a⟩
    let v : Vx (insert q S) (m + 1) := ⟨_, cf⟩
    have t : Tt P.1 q v.1 := by
      refine wk (K := G (insert q S) (m + 1)) (T := fun w => Tt P.1 q w.1)
        (fun w w' g l => ?_) (cn.preconnected u v) ⟨A, a, rfl⟩
      have g' : w.1 ≠ w'.1 ∧ Mv w.1 w'.1 := g
      refine cl qS c (fun P' p' ne mv => ?_) b w.2 w'.2 g'.2 l
      have i' : ∀ w, ¬(G S (m + 1)).Adj P w := i
      exact i' ⟨P', p'⟩ ⟨ne, mv⟩
    obtain ⟨B, hB, e⟩ := t
    have e' : N ∪ {{q}} = insert (insert q B) (P.1.erase B) := e
    have z : ({q} : Finset (E d)) ∈ insert (insert q B) (P.1.erase B) := by
      rw [← e']
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.1 z with g | g
    · obtain ⟨x, hx⟩ := c.a B hB
      have g' : x ∈ ({q} : Finset (E d)) := by
        rw [g]
        exact Finset.mem_insert_of_mem hx
      apply qS
      rw [← Finset.mem_singleton.1 g']
      exact cf_s c hB hx
    · exact qS (cf_s c (Finset.mem_of_mem_erase g) (Finset.mem_singleton_self q))
  · intro Q j
    obtain ⟨Q', cf, ne, mv⟩ := ni hH h0 h1 k2 kS Q.2
    have j' : ∀ w, ¬(G (insert q S) k).Adj Q w := j
    exact j' ⟨Q', cf⟩ ⟨ne, mv⟩

theorem p71 (k : ℕ) (S : Finset (E d)) (q : E d) (P : Vx S k) (k2 : 2 ≤ k) (kS : k < S.card)
    (i : (G S k).IsIsolated P) (b : ∀ A ∈ P.1, 2 ≤ A.card)
    (n : q ∉ affineSpan ℝ (S : Set (E d))) :
    ¬(G (insert q S) k).Connected ∧ ∀ Q, ¬(G (insert q S) k).IsIsolated Q := by
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have s' : s ∈ affineSpan ℝ (S : Set (E d)) := subset_affineSpan ℝ _ (Finset.mem_coe.2 hs)
  have n' : q -ᵥ s ∉ (affineSpan ℝ (S : Set (E d))).direction := fun h =>
    n ((AffineSubspace.vsub_right_mem_direction_iff_mem s' q).1 h)
  obtain ⟨f, f0, fl⟩ := Submodule.exists_le_ker_of_notMem n'
  have f0' : f (q - s) ≠ 0 := f0
  have fx : ∀ x ∈ S, f (x - s) = 0 := by
    intro x hx
    have t : x -ᵥ s ∈ (affineSpan ℝ (S : Set (E d))).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (Finset.mem_coe.2 hx)) s'
    exact LinearMap.mem_ker.1 (fl t)
  have hH : Ae fun x : E d => f (x - s) / f (q - s) := by
    refine ⟨(1 / f (q - s)) • f, f s / f (q - s), fun x => ?_⟩
    show f (x - s) / f (q - s) = _
    rw [LinearMap.smul_apply, smul_eq_mul, map_sub f x s]
    ring
  exact lf hH (fun x hx => by
    show f (x - s) / f (q - s) = 0
    rw [fx x hx, zero_div]) (div_self f0') k2 kS P i b

def cc (m n k : ℕ) (q : ℕ → ℕ → ℤ) (c : ℕ → ℕ) : Bool :=
  (List.range k).all fun a => (List.range n).any fun i => (List.range n).any fun j =>
    tw m n q c a i j

theorem ta {m n k : ℕ} {q : ℕ → ℕ → ℤ} {c : ℕ → ℕ} {W : List Rw} {N : List Sr} (l : m < d)
    (hk : 1 < k) (h0 : ∀ i t, m ≤ t → q i t = 0) (h : ck m n k q c W N = true)
    (h' : cc m n k q c = true) : ∃ S : Finset (E d), k < S.card ∧ ¬(G S k).Connected ∧
      ∀ Q, ¬(G S k).IsIsolated Q := by
  have l' : m ≤ d := l.le
  obtain ⟨a, b, e⟩ := ck_s (d := d) l' h0 h
  have g : ∀ x, x < k → 1 < (pa d n q c x).card := by
    intro x hx
    simp only [cc, List.all_eq_true, List.any_eq_true, List.mem_range] at h'
    obtain ⟨i, _, j, _, t⟩ := h' x hx
    exact tw_s l' t
  obtain ⟨s, P, _, eP, _, i, _⟩ := iso' k (Fintype.card_fin k) (fun x : Fin k => pa d n q c x.1)
    (fun x => e x.1 x.2)
    (fun x y g => b x.1 x.2 y.1 y.2 fun z => g (Fin.ext z))
    (by
      intro x y g z hz _
      obtain ⟨i, i1, i2, rfl⟩ := pa_mem.1 hz
      obtain ⟨o, o1, o2, o3⟩ := a i i1 y.1 y.2 fun z => g (Fin.ext (i2.symm.trans z))
      exact ⟨⟨o, o1⟩, fun z => o2 (congrArg Fin.val z), o3⟩)
    ⟨⟨0, by omega⟩, ⟨1, hk⟩, fun z => Nat.zero_ne_one (congrArg Fin.val z),
      g 0 (by omega), g 1 hk⟩
  have hH : Ae fun x : E d => x ⟨m, l⟩ :=
    ⟨LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (⟨m, l⟩ : Fin d), 0,
      fun x => (sub_zero (x ⟨m, l⟩)).symm⟩
  have t := lf (q := Pi.single ⟨m, l⟩ 1) hH
    (fun x hx => by
      obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.1 hx
      exact pa_0 h0 hy ⟨m, l⟩ le_rfl)
    (by simp) hk s P i
    (fun A hA => by
      rw [eP] at hA
      obtain ⟨x, _, hx⟩ := Finset.mem_image.1 hA
      rw [← hx]
      exact g x.1 x.2)
  refine ⟨_, ?_, t.1, t.2⟩
  exact lt_of_lt_of_le s (Finset.card_le_card (Finset.subset_insert _ _))

set_option maxRecDepth 100000

theorem g4 : cc 4 26 4 (tb 4 T4) (gc C4) = true := by decide +kernel

theorem g5 : cc 3 40 5 (tb 3 T5) (gc C5) = true := by decide +kernel

theorem g6 : cc 3 18 6 (tb 3 T6) (gc C6) = true := by decide +kernel

theorem w1 (d k : ℕ) (h : (4 ≤ d ∧ (k = 5 ∨ k = 6)) ∨ (5 ≤ d ∧ k = 4)) :
    ∃ S : Finset (E d), k < S.card ∧ ¬(G S k).Connected ∧ ∀ Q, ¬(G S k).IsIsolated Q := by
  rcases h with ⟨a, b | b⟩ | ⟨a, b⟩
  · rw [b]
    exact ta (m := 3) (by omega) (by norm_num) (tb0 3 T5) a5 g5
  · rw [b]
    exact ta (m := 3) (by omega) (by norm_num) (tb0 3 T6) a6 g6
  · rw [b]
    exact ta (m := 4) (by omega) (by norm_num) (tb0 4 T4) a4 g4

end

end PG
