import PartitionGraphs.Com

namespace PG.Re

open Finset

def Se (A B : Finset ℕ) : Prop := (∀ a ∈ A, ∀ b ∈ B, a < b) ∨ ∀ a ∈ A, ∀ b ∈ B, b < a

structure Iv (k n : ℕ) (P : Finset (Finset ℕ)) : Prop where
  a : ∀ A ∈ P, A.Nonempty
  b : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Se A B
  c : ∀ t, t < n ↔ ∃ A ∈ P, t ∈ A
  d : P.card = k

theorem Iv.q {k n : ℕ} {P : Finset (Finset ℕ)} (h : Iv k n P) {A B : Finset ℕ} (a : A ∈ P)
    (b : B ∈ P) {t : ℕ} (x : t ∈ A) (y : t ∈ B) : A = B := by
  by_contra n
  rcases h.b A a B b n with g | g <;> exact lt_irrefl _ (g t x t y)

theorem Iv.l {k n : ℕ} {P : Finset (Finset ℕ)} (h : Iv (k + 1) n P) :
    ∃ m, m < n ∧ Iv k m (P.erase (Ico m n)) ∧ Ico m n ∈ P := by
  obtain ⟨A0, a0⟩ : P.Nonempty := card_pos.1 (by rw [h.d]; omega)
  obtain ⟨t0, ht⟩ := h.a A0 a0
  have n0 : 0 < n := (Nat.zero_le _).trans_lt ((h.c t0).2 ⟨A0, a0, ht⟩)
  obtain ⟨L, l, hL⟩ := (h.c (n - 1)).1 (by omega)
  obtain ⟨m, hm, mm⟩ := exists_min_image L id ⟨_, hL⟩
  have mn : m < n := (h.c m).2 ⟨L, l, hm⟩
  have o : ∀ C ∈ P, C ≠ L → ∀ x ∈ C, x < m := by
    intro C hC g x hx
    rcases h.b C hC L l g with q | q
    · exact q x hx m hm
    · have := q x hx _ hL
      have := (h.c x).2 ⟨C, hC, hx⟩
      omega
  have e : L = Ico m n := by
    ext x
    rw [mem_Ico]
    constructor
    · intro hx
      exact ⟨mm x hx, (h.c x).2 ⟨L, l, hx⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨C, c, g⟩ := (h.c x).1 h2
      by_cases q : C = L
      · rwa [q] at g
      · have := o C c q x g
        omega
  rw [e] at l o
  refine ⟨m, mn, ⟨fun A a => h.a A (mem_of_mem_erase a), fun A a B b =>
    h.b A (mem_of_mem_erase a) B (mem_of_mem_erase b), fun t => ⟨fun g => ?_, ?_⟩, ?_⟩, l⟩
  · obtain ⟨C, c, q⟩ := (h.c t).1 (g.trans mn)
    refine ⟨C, mem_erase.2 ⟨fun u => ?_, c⟩, q⟩
    rw [u, mem_Ico] at q
    omega
  · rintro ⟨C, c, q⟩
    exact o C (mem_of_mem_erase c) (ne_of_mem_erase c) t q
  · rw [card_erase_of_mem l, h.d]
    rfl

def Pc (n a b c : ℕ) : Finset (Finset ℕ) := {Ico 0 a, Ico a b, Ico b c, Ico c n}

theorem Iv.s {n : ℕ} {P : Finset (Finset ℕ)} (h : Iv 4 n P) :
    ∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ c < n ∧ P = Pc n a b c := by
  obtain ⟨c, c1, h3, m3⟩ := h.l
  obtain ⟨b, b1, h2, m2⟩ := h3.l
  obtain ⟨a, a1, h1, m1⟩ := h2.l
  obtain ⟨z, z1, h0, m0⟩ := h1.l
  have e := card_eq_zero.1 h0.d
  have z0 : z = 0 := by
    by_contra g
    obtain ⟨A, l, _⟩ := (h0.c 0).1 (by omega)
    rw [e] at l
    exact notMem_empty _ l
  subst z0
  refine ⟨a, b, c, z1, a1, b1, c1, ?_⟩
  rw [← insert_erase m3, ← insert_erase m2, ← insert_erase m1, ← insert_erase m0, e, Pc]
  ext X
  simp only [mem_insert, mem_singleton, notMem_empty, or_false]
  tauto

theorem se_i {a b c d : ℕ} (h : b ≤ c) : Se (Ico a b) (Ico c d) := by
  refine Or.inl fun x hx y hy => ?_
  rw [mem_Ico] at hx hy
  omega

theorem Se.s {A B : Finset ℕ} (h : Se A B) : Se B A := by
  rcases h with h | h
  · exact Or.inr fun a ha b hb => h b hb a ha
  · exact Or.inl fun a ha b hb => h b hb a ha

theorem ic {a b c d : ℕ} (h : a < b) (g : a < c) : Ico a b ≠ Ico c d := by
  intro e
  have : a ∈ Ico c d := by
    rw [← e, mem_Ico]
    omega
  rw [mem_Ico] at this
  omega

theorem pcv {n a b c : ℕ} (h0 : 0 < a) (h1 : a < b) (h2 : b < c) (h3 : c < n) :
    Iv 4 n (Pc n a b c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    simp only [Pc, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> rw [nonempty_Ico] <;> assumption
  · intro A hA B hB m
    simp only [Pc, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl m
      | exact se_i (by omega)
      | exact (se_i (by omega)).s
  · intro t
    simp only [Pc, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, mem_Ico]
    omega
  · rw [Pc, card_insert_of_notMem, card_insert_of_notMem, card_pair (ic h2 h2)]
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ic h1 h1, ic h1 (h1.trans h2)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ic h0 h0, ic h0 (h0.trans h1), ic h0 (h0.trans (h1.trans h2))⟩

noncomputable def mi (A : Finset ℕ) : ℕ := sInf (A : Set ℕ)

theorem mi_m {A : Finset ℕ} (h : A.Nonempty) : mi A ∈ A := mem_coe.1 (Nat.sInf_mem (coe_nonempty.2 h))

theorem mi_l {A : Finset ℕ} {x : ℕ} (h : x ∈ A) : mi A ≤ x := Nat.sInf_le (mem_coe.2 h)

theorem mi_e {A : Finset ℕ} {x : ℕ} (h : x ∈ A) (g : ∀ y ∈ A, x ≤ y) : mi A = x :=
  le_antisymm (mi_l h) (g _ (mi_m ⟨x, h⟩))

noncomputable def ph (P : Finset (Finset ℕ)) : ℕ := ∑ A ∈ P, mi A

theorem mi_i {a b : ℕ} (h : a < b) : mi (Ico a b) = a :=
  mi_e (mem_Ico.2 ⟨le_rfl, h⟩) fun _ hy => (mem_Ico.1 hy).1

theorem ph_c {n a b c : ℕ} (h0 : 0 < a) (h1 : a < b) (h2 : b < c) (h3 : c < n) :
    ph (Pc n a b c) = a + b + c := by
  rw [ph, Pc, sum_insert, sum_insert, sum_pair (ic h2 h2), mi_i h0, mi_i h1, mi_i h2, mi_i h3]
  · omega
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ic h1 h1, ic h1 (h1.trans h2)⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ic h0 h0, ic h0 (h0.trans h1), ic h0 (h0.trans (h1.trans h2))⟩

theorem mi_n {A : Finset ℕ} (h : A.Nonempty) (x : ℕ) : mi (insert x A) = min x (mi A) := by
  refine mi_e ?_ ?_
  · rcases min_choice x (mi A) with g | g <;> rw [g]
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mi_m h)
  · intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (mi_l hy)

theorem st {n : ℕ} {P Q R : Finset (Finset ℕ)} {A B : Finset ℕ} {x : ℕ} (p : Iv 4 n P)
    (q : Iv 4 n Q) (xB : x ∉ B) (e1 : P = insert (insert x A) (insert B R))
    (e2 : Q = insert A (insert (insert x B) R)) (a : A.Nonempty) (b : B.Nonempty)
    (h : x < mi A) : mi A = x + 1 ∧ mi B ≤ x := by
  have p1 : insert x A ∈ P := by simp [e1]
  have p2 : B ∈ P := by simp [e1]
  have q1 : A ∈ Q := by simp [e2]
  have q2 : insert x B ∈ Q := by simp [e2]
  have r1 : ∀ C ∈ R, C ∈ P := fun C c => by simp [e1, c]
  have hA := mi_m a
  have hB := mi_m b
  have xx := mem_insert_self x A
  have xy := mem_insert_self x B
  have n1 : insert x A ≠ B := fun e => xB (by rw [← e]; exact xx)
  have n2 : A ≠ insert x B := fun e => by
    have := mi_l (by rw [e]; exact xy : x ∈ A)
    omega
  have s1 : ∀ y ∈ B, y < mi A := by
    intro y hy
    rcases q.b _ q1 _ q2 n2 with g | g
    · have := g _ hA _ xy
      omega
    · exact g _ hA _ (mem_insert_of_mem hy)
  have s2 : ∀ y ∈ B, y < x := by
    intro y hy
    rcases p.b _ p1 _ p2 n1 with g | g
    · have := g _ (mem_insert_of_mem hA) _ hy
      have := s1 y hy
      omega
    · exact g _ xx _ hy
  refine ⟨le_antisymm ?_ h, (s2 _ hB).le⟩
  have l : x + 1 < n := by
    have := (q.c (mi A)).2 ⟨A, q1, hA⟩
    omega
  obtain ⟨C, c, g⟩ := (q.c _).1 l
  rw [e2, mem_insert, mem_insert] at c
  rcases c with rfl | rfl | c
  · exact mi_l g
  · rcases mem_insert.1 g with g | g
    · omega
    · have := s2 _ g
      omega
  · by_cases w : insert x A = C
    · rw [← w] at g
      rcases mem_insert.1 g with g | g
      · omega
      · exact mi_l g
    · rcases p.b _ p1 _ (r1 C c) w with t | t
      · exact (t _ (mem_insert_of_mem hA) _ g).le
      · have := t _ xx _ g
        omega

theorem lp {n : ℕ} {P Q : Finset (Finset ℕ)} (p : Iv 4 n P) (q : Iv 4 n Q) (m : Mv P Q) :
    ph P ≤ ph Q + 1 := by
  obtain ⟨R, A, B, x, xA, xB, e1, e2⟩ := m
  have p1 : insert x A ∈ P := by simp [e1]
  have p2 : B ∈ P := by simp [e1]
  have q1 : A ∈ Q := by simp [e2]
  have q2 : insert x B ∈ Q := by simp [e2]
  have r1 : ∀ C ∈ R, C ∈ P := fun C c => by simp [e1, c]
  have r2 : ∀ C ∈ R, C ∈ Q := fun C c => by simp [e2, c]
  have a := q.a A q1
  have b := p.a B p2
  have xx := mem_insert_self x A
  have xy := mem_insert_self x B
  have hA := mi_m a
  have hB := mi_m b
  have n1 : insert x A ∉ insert B R := by
    rw [mem_insert]
    rintro (e | e)
    · exact xB (by rw [← e]; exact xx)
    · apply xA
      rw [q.q q1 (r2 _ e) hA (mem_insert_of_mem hA)]
      exact xx
  have n2 : B ∉ R := by
    intro e
    apply xB
    rw [q.q (r2 _ e) q2 hB (mem_insert_of_mem hB)]
    exact xy
  have n3 : A ∉ insert (insert x B) R := by
    rw [mem_insert]
    rintro (e | e)
    · exact xA (by rw [e]; exact xy)
    · apply xA
      rw [p.q (r1 _ e) p1 hA (mem_insert_of_mem hA)]
      exact xx
  have n4 : insert x B ∉ R := by
    intro e
    apply xB
    rw [p.q p2 (r1 _ e) hB (mem_insert_of_mem hB)]
    exact xy
  have h1 : ph P = mi (insert x A) + (mi B + ph R) := by
    rw [ph, e1, sum_insert n1, sum_insert n2, ph]
  have h2 : ph Q = mi A + (mi (insert x B) + ph R) := by
    rw [ph, e2, sum_insert n3, sum_insert n4, ph]
  rw [h1, h2, mi_n a, mi_n b]
  by_cases w : x < mi B
  · have := st (R := R) q p xA (by rw [e2, insert_comm]) (by rw [e1, insert_comm]) b a w
    omega
  · omega

end PG.Re
