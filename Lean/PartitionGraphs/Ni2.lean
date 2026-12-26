import PartitionGraphs.Ni1

namespace PG.Ni

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

def Om (S : Finset (E d)) (P : Finset (Finset (E d))) (B K : Finset (E d)) : Finset (E d) :=
  by classical exact S.filter fun z => {z} ∈ P ∧ {z} ≠ B ∧ z ∈ hu K

theorem om {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf S k P)
    {B K : Finset (E d)} {z : E d} : z ∈ Om S P B K ↔ {z} ∈ P ∧ {z} ≠ B ∧ z ∈ hu K := by
  classical
  unfold Om
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨cf_s c h.1 (Finset.mem_singleton_self z), h⟩⟩

theorem c1 {C : Finset (E d)} (h : C.Nonempty) (n : ¬1 < C.card) : ∃ z, C = {z} := by
  have := Finset.card_pos.2 h
  exact Finset.card_eq_one.1 (by omega)

theorem h2 {K : Finset (E d)} {x z : E d} (a : x ∈ hu K) (b : z ∈ hu K) :
    hu (insert x {z}) ⊆ hu K := by
  refine hm fun y hy => ?_
  rcases Finset.mem_insert.1 hy with e | e
  · rw [e]
    exact a
  · rw [Finset.mem_singleton.1 e]
    exact b

theorem pk {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))} (c : Cf S k P)
    {B : Finset (E d)} {x : E d} (nx : {x} ∉ P) (n : (Om S P B (insert x B)).Nonempty) :
    ∃ z ∈ Om S P B (insert x B), ∀ w, {w} ∈ P → {w} ≠ B → w ∈ hu (insert x {z}) → w = z := by
  obtain ⟨z, hz, m⟩ := Finset.exists_min_image (Om S P B (insert x B))
    (fun z => (Om S P B (insert x {z})).card) n
  refine ⟨z, hz, fun w w1 w2 w3 => ?_⟩
  have z1 := (om c).1 hz
  have xK : x ∈ hu (insert x B) := hu_sub (Finset.mem_insert_self x B)
  have wK : w ∈ Om S P B (insert x B) := (om c).2 ⟨w1, w2, h2 xK z1.2.2 w3⟩
  by_contra q
  have zx : z ∉ hu ({x} : Finset (E d)) := by
    rw [h1, Set.mem_singleton_iff]
    intro e
    apply nx
    rw [← e]
    exact z1.1
  have zw : z ∉ hu (insert x {w}) := by
    intro t
    refine q (as (Finset.singleton_nonempty x) (x := z) (z := w) ?_ ?_ zx)
    · rw [Finset.pair_comm z x]
      exact w3
    · rw [Finset.pair_comm w x]
      exact t
  have l : Om S P B (insert x {w}) ⊂ Om S P B (insert x {z}) := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun v hv => ?_, fun e => zw ?_⟩
    · have v1 := (om c).1 hv
      exact (om c).2 ⟨v1.1, v1.2.1, h2 (hu_sub (Finset.mem_insert_self _ _)) w3 v1.2.2⟩
    · have : z ∈ Om S P B (insert x {z}) := (om c).2 ⟨z1.1, z1.2.1,
        hu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))⟩
      rw [← e] at this
      exact ((om c).1 this).2.2
  have := Finset.card_lt_card l
  have := m w wK
  omega

theorem rcf {S : Finset (E d)} {k : ℕ} {P Q : Finset (Finset (E d))} (h : Rb S k P Q) :
    Cf S k Q := by
  obtain ⟨_, q, _⟩ := h
  exact q

theorem t1 : ∀ (n : ℕ) {S : Finset (E d)} {k : ℕ} {P : Finset (Finset (E d))}
    {A B : Finset (E d)} {x : E d}, (Om S P B (insert x B)).card ≤ n → Cf S k P → A ∈ P →
    B ∈ P → A ≠ B → x ∈ A → (A.erase x).Nonempty →
    Disjoint (hu (A.erase x)) (hu (insert x B)) →
    (∀ C ∈ P, 1 < C.card → C ≠ A → C ≠ B → Disjoint (hu C) (hu (insert x B))) →
    ∃ Q B', Rb S k P Q ∧ A.erase x ∈ Q ∧ B' ∈ Q ∧ hu B' ⊆ hu (insert x B) ∧
      (∀ C ∈ P, C ≠ A → C ≠ B → Disjoint (hu C) (hu (insert x B)) → C ∈ Q) ∧
      ∀ C ∈ Q, 1 < C.card → C = A.erase x ∨ C = B' ∨ (C ∈ P ∧ C ≠ A ∧ C ≠ B) := by
  intro n
  induction n with
  | zero =>
    intro S k P A B x o c a b ab hx e h r
    have r' : ∀ C ∈ P, C ≠ A → C ≠ B → Disjoint (hu C) (hu (insert x B)) := by
      intro C hC u v
      by_cases g : 1 < C.card
      · exact r C hC g u v
      · obtain ⟨z, rfl⟩ := c1 (c.a C hC) g
        rw [h1, Set.disjoint_singleton_left]
        intro t
        have : z ∈ Om S P B (insert x B) := (om c).2 ⟨hC, v, t⟩
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 o)] at this
        exact Finset.notMem_empty z this
    obtain ⟨Q, q, m⟩ := st c a b ab hx e h r'
    exact ⟨Q, insert x B, q, (m _).2 (Or.inl rfl), (m _).2 (Or.inr (Or.inl rfl)),
      Set.Subset.refl _, fun C hC u v _ => (m C).2 (Or.inr (Or.inr ⟨hC, u, v⟩)),
      fun C hC _ => (m C).1 hC⟩
  | succ n ih =>
    intro S k P A B x o c a b ab hx e h r
    by_cases ne : (Om S P B (insert x B)).Nonempty
    swap
    · refine ih ?_ c a b ab hx e h r
      rw [Finset.not_nonempty_iff_eq_empty.1 ne]
      simp
    obtain ⟨y, hy⟩ := e
    have yx : y ≠ x := Finset.ne_of_mem_erase hy
    have nx : {x} ∉ P := by
      intro t
      have := cf_q c a t hx (Finset.mem_singleton_self x)
      rw [this] at hy
      simp at hy
    obtain ⟨z, hz, m⟩ := pk c nx ne
    obtain ⟨z1, z2, zK⟩ := (om c).1 hz
    have xK : x ∈ hu (insert x B) := hu_sub (Finset.mem_insert_self x B)
    have yK : y ∉ hu (insert x B) := fun t => Set.disjoint_left.1 h (hu_sub hy) t
    have sK := h2 xK zK
    have xz : x ≠ z := fun t => nx (by rw [t]; exact z1)
    have Bn := c.a B b
    have zB : z ∉ hu B := fun t =>
      Set.disjoint_left.1 (c.b _ z1 B b z2) (hu_sub (Finset.mem_singleton_self z)) t
    have xB : x ∉ hu B := fun t => Set.disjoint_left.1 (c.b A a B b ab) (hu_sub hx) t
    have Az : A ≠ {z} := by
      intro t
      rw [t] at hx
      exact xz (Finset.mem_singleton.1 hx)
    obtain ⟨P', p, mp⟩ := st c a z1 Az hx ⟨y, hy⟩ (h.mono_right sK) (by
      intro C hC u v
      by_cases w : C = B
      · rw [w]
        exact bs Bn zK zB
      · by_cases g : 1 < C.card
        · exact (r C hC g u w).mono_right sK
        · obtain ⟨t, rfl⟩ := c1 (c.a C hC) g
          rw [h1, Set.disjoint_singleton_left]
          intro t1
          exact v (by rw [m t hC w t1]))
    have c' := rcf p
    have xe : (insert x {z} : Finset (E d)).erase z = {x} := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, v | v⟩
        · exact v
        · exact absurd v u
      · intro u
        exact ⟨fun v => xz (u.symm.trans v), Or.inl u⟩
    have zx : z ∈ (insert x {z} : Finset (E d)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    have xx : x ∈ (insert x {z} : Finset (E d)) := Finset.mem_insert_self _ _
    have xz2 : (insert x {z} : Finset (E d)).card = 2 := Finset.card_pair xz
    have zBK : hu (insert z B) ⊆ hu (insert x B) := hs zK (Finset.subset_insert x B)
    have xzB : x ∉ hu (insert z B) := fun t => xz (as Bn zK t xB).symm
    have nzP : {z} ∉ P' := by
      intro t
      rcases (mp _).1 t with u | u | u
      · have : z ∈ A.erase x := by
          rw [← u]
          exact Finset.mem_singleton_self z
        exact Set.disjoint_left.1 h (hu_sub this) zK
      · rw [← u] at xx
        exact xz (Finset.mem_singleton.1 xx)
      · exact u.2.2 rfl
    have bP : B ∈ P' := (mp B).2 (Or.inr (Or.inr ⟨b, ab.symm, z2.symm⟩))
    have aP : insert x {z} ∈ P' := (mp _).2 (Or.inr (Or.inl rfl))
    have nB : (insert x {z} : Finset (E d)) ≠ B := by
      intro t
      rw [t] at xx
      exact xB (hu_sub xx)
    have o' : (Om S P' B (insert z B)).card ≤ n := by
      have l : Om S P' B (insert z B) ⊂ Om S P B (insert x B) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun w hw => ?_, fun t => ?_⟩
        · obtain ⟨w1, w2, w3⟩ := (om c').1 hw
          refine (om c).2 ⟨?_, w2, zBK w3⟩
          rcases (mp _).1 w1 with u | u | u
          · exfalso
            have : w ∈ A.erase x := by
              rw [← u]
              exact Finset.mem_singleton_self w
            exact Set.disjoint_left.1 h (hu_sub this) (zBK w3)
          · rw [← u, Finset.card_singleton] at xz2
            omega
          · exact u.1
        · rw [← t] at hz
          exact nzP ((om c').1 hz).1
      have := Finset.card_lt_card l
      omega
    obtain ⟨Q, B', q1, q2, q3, q4, q5, q6⟩ := ih o' c' aP bP nB zx
      (by rw [xe]; exact Finset.singleton_nonempty x)
      (by
        rw [xe, h1, Set.disjoint_singleton_left]
        exact xzB)
      (by
        intro C hC g u v
        rcases (mp C).1 hC with w | w | w
        · rw [w]
          exact h.mono_right zBK
        · exact absurd w u
        · exact (r C w.1 g w.2.1 v).mono_right zBK)
    refine ⟨Q, B', p.t q1, ?_, q3, q4.trans zBK, ?_, ?_⟩
    · refine q5 _ ((mp _).2 (Or.inl rfl)) ?_ ?_ (h.mono_right zBK)
      · intro t
        rw [← t] at xx
        exact Finset.notMem_erase x A xx
      · intro t
        rw [t] at hy
        exact yK (hu_sub (Finset.mem_insert_of_mem hy))
    · intro C hC u v w
      refine q5 C ((mp C).2 (Or.inr (Or.inr ⟨hC, u, ?_⟩))) ?_ v (w.mono_right zBK)
      · intro t
        rw [t] at w
        exact Set.disjoint_left.1 w (hu_sub (Finset.mem_singleton_self z)) zK
      · intro t
        rw [t] at w
        exact Set.disjoint_left.1 w (hu_sub xx) xK
    · intro C hC g
      rcases q6 C hC g with u | u | ⟨u, v, w⟩
      · rw [u, xe, Finset.card_singleton] at g
        omega
      · exact Or.inr (Or.inl u)
      · rcases (mp C).1 u with t | t | t
        · exact Or.inl t
        · exact absurd t v
        · exact Or.inr (Or.inr ⟨t.1, t.2.1, w⟩)

end

end PG.Ni
