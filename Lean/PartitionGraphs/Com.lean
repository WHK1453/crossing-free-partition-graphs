import PartitionGraphs.Final

namespace PG

noncomputable section

section A

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

def Rl (S : Finset V) (k n : ℕ) (P Q : Finset (Finset V)) : Prop :=
  ∃ (p : Cf S k P) (q : Cf S k Q) (w : (G S k).Walk ⟨P, p⟩ ⟨Q, q⟩), w.length ≤ n

theorem rl_r {S : Finset V} {k : ℕ} (n : ℕ) {P : Finset (Finset V)} (p : Cf S k P) :
    Rl S k n P P := ⟨p, p, SimpleGraph.Walk.nil, Nat.zero_le _⟩

theorem Rl.t {S : Finset V} {k m n : ℕ} {P Q R : Finset (Finset V)} (h : Rl S k m P Q)
    (h' : Rl S k n Q R) : Rl S k (m + n) P R := by
  obtain ⟨p, q, w, a⟩ := h
  obtain ⟨_, r, w', b⟩ := h'
  exact ⟨p, r, w.append w', by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem Rl.s {S : Finset V} {k n : ℕ} {P Q : Finset (Finset V)} (h : Rl S k n P Q) :
    Rl S k n Q P := by
  obtain ⟨p, q, w, a⟩ := h
  exact ⟨q, p, w.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact a⟩

theorem Rl.w {S : Finset V} {k m n : ℕ} {P Q : Finset (Finset V)} (h : Rl S k m P Q)
    (l : m ≤ n) : Rl S k n P Q := by
  obtain ⟨p, q, w, a⟩ := h
  exact ⟨p, q, w, a.trans l⟩

theorem Rl.b {S : Finset V} {k n : ℕ} {P Q : Finset (Finset V)} (h : Rl S k n P Q) :
    Rb S k P Q := by
  obtain ⟨p, q, w, _⟩ := h
  exact ⟨p, q, ⟨w⟩⟩

theorem rl_m {S : Finset V} {k : ℕ} {P Q : Finset (Finset V)} (p : Cf S k P) (q : Cf S k Q)
    (m : Mv P Q) : Rl S k 1 P Q := by
  by_cases e : P = Q
  · subst e
    exact rl_r 1 p
  · have a : (G S k).Adj ⟨P, p⟩ ⟨Q, q⟩ := ⟨e, m⟩
    exact ⟨p, q, a.toWalk, by simp⟩

def Rp (S : Finset V) (k : ℕ) (p : V) (P Q : Finset (Finset V)) : Prop :=
  ∃ (a : Cf S k P) (b : Cf S k Q) (c : Rd p P) (e : Rd p Q),
    (Gp S k p).Reachable ⟨⟨P, a⟩, c⟩ ⟨⟨Q, b⟩, e⟩

theorem rp_r {S : Finset V} {k : ℕ} {p : V} {P : Finset (Finset V)} (a : Cf S k P)
    (c : Rd p P) : Rp S k p P P := ⟨a, a, c, c, SimpleGraph.Reachable.refl _⟩

theorem Rp.t {S : Finset V} {k : ℕ} {p : V} {P Q R : Finset (Finset V)} (h : Rp S k p P Q)
    (h' : Rp S k p Q R) : Rp S k p P R := by
  obtain ⟨a, _, c, _, w⟩ := h
  obtain ⟨_, b, _, e, w'⟩ := h'
  exact ⟨a, b, c, e, w.trans w'⟩

theorem Rp.s {S : Finset V} {k : ℕ} {p : V} {P Q : Finset (Finset V)} (h : Rp S k p P Q) :
    Rp S k p Q P := by
  obtain ⟨a, b, c, e, w⟩ := h
  exact ⟨b, a, e, c, w.symm⟩

theorem rp_m {S : Finset V} {k : ℕ} {p : V} {P Q : Finset (Finset V)} (a : Cf S k P)
    (b : Cf S k Q) (c : Rd p P) (e : Rd p Q) (m : Mv P Q) : Rp S k p P Q := by
  by_cases h : P = Q
  · subst h
    exact rp_r a c
  · have t : (Gp S k p).Adj ⟨⟨P, a⟩, c⟩ ⟨⟨Q, b⟩, e⟩ := ⟨h, m⟩
    exact ⟨a, b, c, e, t.reachable⟩

end A

def P33q : Prop :=
  ∀ (S : Finset (E 3)) (P : Finset (Finset (E 3))), Cf S 4 P →
    ∃ Q, Rl S 4 (4 * (S.card - 4)) P Q ∧ Ed Q

def P82 : Prop :=
  ∀ (S : Finset (E 3)) (k : ℕ) (p : E 3) (h : E 3 →ₗ[ℝ] ℝ) (P : Finset (Finset (E 3)))
    (A : Finset (E 3)), Cf S k P → Rd p P → Gn S p → (∀ x ∈ S, h (x - p) ≠ 0) → A ∈ P →
    (∀ x ∈ A, 0 < h (x - p)) → (∃ B ∈ P, B ≠ A ∧ 1 < B.card ∧ ∃ x ∈ B, 0 < h (x - p)) →
    ∃ (Q : Finset (Finset (E 3))) (y : E 3), Rp S k p P Q ∧ y ∉ A ∧ 0 < h (y - p) ∧
      insert y A ∈ Q ∧ ∀ C ∈ P, (∀ x ∈ C, h (x - p) < 0) → C ∈ Q

def P86 : Prop :=
  ∀ (S : Finset (E 4)) (p : E 4) (P : Finset (Finset (E 4))), Cf S 4 P → Rd p P → Gn S p →
    ∃ Q, Rp S 4 p P Q ∧ ((∃ x, {x} ∈ Q) ∨
      (∃ A ∈ Q, ∃ B ∈ Q, ∃ C ∈ Q, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ ∃ f : E 4 →ₗ[ℝ] ℝ,
        (∀ x ∈ A, 0 < f (x - p)) ∧ (∀ x ∈ B, f (x - p) < 0) ∧ ∀ x ∈ C, f (x - p) < 0) ∨
      ∃ a : Finset (E 4) → (E 4 →ₗ[ℝ] ℝ), ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → ∀ x ∈ A,
        a B (x - p) < a A (x - p))

def Psc : Prop :=
  ∀ (d : ℕ) (S T : Finset (E d)) (p : E d), Gn S p → p ∉ S → T ⊆ S → T.Nonempty →
    ∃ P, Cf S T.card P ∧ Rd p P ∧ ∀ A ∈ P, ∀ x ∈ T, ∀ y ∈ T, x ∈ A → y ∈ A → x = y

def P41 : Prop :=
  ∀ (W : Type) (_ : AddCommGroup W) (_ : Module ℝ W) (L : Fin 4 → Fin 4 → W),
    Module.finrank ℝ W = 4 → (∀ i j, L j i = -L i j) →
    (∀ s : Fin 4 → Fin 4 × Fin 4, (∀ t, (s t).1 < (s t).2) → Function.Injective s →
      LinearIndependent ℝ fun t => L (s t).1 (s t).2) →
    (∀ i j a b : Fin 4, i ≠ j → a ≠ i → a ≠ j → b ≠ i → b ≠ j → a ≠ b → ∀ c : Fin 4 → ℝ,
      L i j = c 0 • L i a + c 1 • L i b + c 2 • L a j + c 3 • L b j →
      (Finset.univ.filter fun t => 0 < c t).card ≠ 1 ∧
      (Finset.univ.filter fun t => 0 < c t).card ≠ 2) →
    ∀ i j a b : Fin 4, i ≠ j → a ≠ i → a ≠ j → b ≠ i → b ≠ j → a ≠ b → ∀ c : Fin 4 → ℝ,
      L i j = c 0 • L i a + c 1 • L i b + c 2 • L a j + c 3 • L b j →
      (Finset.univ.filter fun t => 0 < c t).card = 3

def P811a : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℝ)), 2 ≤ d → 3 ≤ S.card →
    (∀ p, Gn S p → (Gp S (S.card - 1) p).Connected) ∧ (Gr S (S.card - 1)).Connected

structure Ws (d n k : ℕ) (x : Fin n → E d) (c : Fin n → Fin k) : Prop where
  a : Function.Surjective c
  b : ∀ i j, i ≠ j → ∃ (f : E d →ₗ[ℝ] ℝ) (r : ℝ), (∀ t, c t = i → f (x t) < r) ∧
    ∀ t, c t = j → r < f (x t)
  c : ∀ t j, c t ≠ j → (∃ s, s ≠ t ∧ c s = c t) → ∃ (b : Fin k) (u v : Fin n → ℝ), b ≠ j ∧
    (∀ s, 0 ≤ u s) ∧ (∀ s, 0 ≤ v s) ∧ (∀ s, u s ≠ 0 → s = t ∨ c s = j) ∧
    (∀ s, v s ≠ 0 → s ≠ t ∧ c s = b) ∧ ∑ s, u s = 1 ∧ ∑ s, v s = 1 ∧
    ∑ s, u s • x s = ∑ s, v s • x s ∧
    affineSpan ℝ (x '' {s | u s ≠ 0 ∨ v s ≠ 0}) = ⊤

def Lz (d n k : ℕ) (x : Fin n → E d) (c : Fin n → Fin k) : Prop :=
  ∃ e : E d, e ≠ 0 ∧ ∀ i j, i ≠ j → ∃ (f : E d →ₗ[ℝ] ℝ) (r : ℝ), f e = 0 ∧
    (∀ t, c t = i → f (x t) < r) ∧ ∀ t, c t = j → r < f (x t)

def Pg1 : Prop :=
  ∀ (d n k N : ℕ) (x : Fin n → E d) (c : Fin n → Fin k), 1 ≤ d → 2 ≤ k → k < n → n ≤ N →
    Ws d n k x c → ∃ S : Finset (E d), S.card = N ∧ Gq S ∧ Iz S ∧ ¬(G S k).Connected ∧
      ∃ P, (G S k).IsIsolated P ∧ (P.1.filter fun A => A.card = 1).card =
        (Finset.univ.filter fun i => (Finset.univ.filter fun t => c t = i).card = 1).card

def Pg2 : Prop :=
  ∀ (d n k N : ℕ) (x : Fin n → E d) (c : Fin n → Fin k), 2 ≤ d → 2 ≤ k → k < n → n ≤ N →
    Ws d n k x c → Lz d n k x c →
    ∃ (S : Finset (E d)) (p : E d), S.card = N ∧ Gq S ∧ Gn S p ∧
      ((∃ P, (Gp S k p).IsIsolated P) ∧ ¬(Gp S k p).Connected) ∧
      (∃ P, (Gr S k).IsIsolated P) ∧ ¬(Gr S k).Connected

def Pc4 : Prop :=
  ∀ d, 4 ≤ d → ∃ (n : ℕ) (x : Fin n → E d) (c : Fin n → Fin 4), 4 < n ∧ n ≤ 6 * (d + 1) ∧
    (d = 4 → n = 26) ∧ Ws d n 4 x c ∧ (5 ≤ d → Lz d n 4 x c)

def Pc5 : Prop :=
  ∀ d, 3 ≤ d → ∃ (n : ℕ) (x : Fin n → E d) (c : Fin n → Fin 5), 5 < n ∧ n ≤ 10 * (d + 1) ∧
    Ws d n 5 x c ∧ (4 ≤ d → Lz d n 5 x c)

def Pc6 : Prop :=
  ∀ d k, 3 ≤ d → 6 ≤ k → ∃ (x : Fin (2 * k + (d - 3) / 2 + (k - 1) * ((d - 2) / 2)) → E d)
    (c : Fin (2 * k + (d - 3) / 2 + (k - 1) * ((d - 2) / 2)) → Fin k),
    Ws d _ k x c ∧ (4 ≤ d → Lz d _ k x c)

def Pc7 : Prop :=
  ∀ d k, 3 ≤ d → 7 ≤ k → ∃ (x : Fin (k + 6 * (d - 1)) → E d)
    (c : Fin (k + 6 * (d - 1)) → Fin k), Ws d _ k x c ∧
    (Finset.univ.filter fun i => (Finset.univ.filter fun t => c t = i).card = 1).card = k - 6

end

end PG
