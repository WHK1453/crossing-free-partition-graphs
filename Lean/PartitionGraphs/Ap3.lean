import PartitionGraphs.Ap2

namespace PG.Ap

def me (x : ℕ) (L : List ℕ) : Bool := L.any fun s => Nat.beq s x

def cz (c : ℕ → ℕ) : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], L => L
  | e :: l, L => if (!me e.2 L && (me e.1 L && L.any fun s => !Nat.beq s e.1 &&
      Nat.beq (c s) (c e.1))) = true then cz c l (e.2 :: L) else cz c l L

def mp (x y : ℕ) (L : List (ℕ × ℕ)) : Bool := L.any fun p => Nat.beq p.1 x && Nat.beq p.2 y

structure Se where
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  l : List (ℕ × ℕ)

def ch (c : ℕ → ℕ) (B : List (ℕ × ℕ)) : List Se → List (ℕ × ℕ) → Bool
  | [], _ => true
  | e :: l, P => (e.l.all (fun f => mp f.1 f.2 B) && (mp e.u e.v P &&
      (me e.u (cz c e.l [e.x, e.y]) && me e.v (cz c e.l [e.x, e.y])))) && ch c B l ((e.x, e.y) :: P)

def cy (n : ℕ) (c : ℕ → ℕ) (D : List ℕ) (B : List (ℕ × ℕ)) (x y : ℕ) (l : List (ℕ × ℕ))
    (S : List Se) : Bool :=
  (l.all (fun f => mp f.1 f.2 B) &&
    (List.range n).all fun i => me i D || me i (cz c l [x, y])) &&
  (ch c B S [(x, y)] && (List.range n).all fun a => (List.range a).all fun b =>
    !Nat.beq (c a) (c b) || mp b a ((x, y) :: S.map fun e => (e.x, e.y)))

theorem me_s {x : ℕ} {L : List ℕ} : me x L = true ↔ x ∈ L := by
  unfold me
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, h, e⟩
    rw [← Nat.eq_of_beq_eq_true e]
    exact h
  · intro h
    exact ⟨x, h, Nat.beq_refl x⟩

theorem cz_s {c : ℕ → ℕ} {U : Finset ℕ} : ∀ (l : List (ℕ × ℕ)) (L : List ℕ),
    (∀ e ∈ l, e.1 ∈ U → (∃ s ∈ U, s ≠ e.1 ∧ c s = c e.1) → e.2 ∈ U) →
    (∀ i ∈ L, i ∈ U) → ∀ i ∈ cz c l L, i ∈ U := by
  intro l
  induction l with
  | nil => exact fun m _ h => h
  | cons e l ih =>
    intro m a h
    have a' := fun f hf => a f (List.mem_cons_of_mem _ hf)
    unfold cz
    split_ifs with g
    · refine ih _ a' fun i hi => ?_
      rcases List.mem_cons.1 hi with hi | hi
      · rw [hi]
        rw [Bool.and_eq_true, Bool.and_eq_true, me_s, List.any_eq_true] at g
        obtain ⟨_, g1, s, g2, g3⟩ := g
        rw [Bool.and_eq_true] at g3
        refine a e List.mem_cons_self (h _ g1) ⟨s, h _ g2, ?_, Nat.eq_of_beq_eq_true g3.2⟩
        intro z
        rw [z, Nat.beq_refl] at g3
        exact absurd g3.1 (by decide)
      · exact h i hi
    · exact ih _ a' h

theorem mp_s {x y : ℕ} {L : List (ℕ × ℕ)} (h : mp x y L = true) : (x, y) ∈ L := by
  unfold mp at h
  obtain ⟨p, a, b⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at b
  rw [← Nat.eq_of_beq_eq_true b.1, ← Nat.eq_of_beq_eq_true b.2]
  exact a

theorem c2 {c : ℕ → ℕ} {U : Finset ℕ} {B l : List (ℕ × ℕ)} {x y : ℕ}
    (a : ∀ e ∈ B, e.1 ∈ U → (∃ s ∈ U, s ≠ e.1 ∧ c s = c e.1) → e.2 ∈ U)
    (h : (l.all fun f => mp f.1 f.2 B) = true) (hx : x ∈ U) (hy : y ∈ U) :
    ∀ i ∈ cz c l [x, y], i ∈ U := by
  refine cz_s l _ (fun e he => a e (mp_s (List.all_eq_true.1 h e he))) fun v hv => ?_
  rcases List.mem_cons.1 hv with hv | hv
  · rw [hv]
    exact hx
  · rw [List.mem_singleton.1 hv]
    exact hy

theorem ch_s {c : ℕ → ℕ} {U : Finset ℕ} {B : List (ℕ × ℕ)} {F : Prop}
    (a : ∀ e ∈ B, e.1 ∈ U → (∃ s ∈ U, s ≠ e.1 ∧ c s = c e.1) → e.2 ∈ U) :
    ∀ (S : List Se) (P : List (ℕ × ℕ)), ch c B S P = true →
      (∀ p ∈ P, p.1 ∈ U → p.2 ∈ U → F) → ∀ e ∈ S, e.x ∈ U → e.y ∈ U → F := by
  intro S
  induction S with
  | nil => exact fun _ _ _ e he => absurd he List.not_mem_nil
  | cons e l ih =>
    intro P h g
    unfold ch at h
    simp only [Bool.and_eq_true, me_s] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    have t : e.x ∈ U → e.y ∈ U → F := fun hx hy =>
      g _ (mp_s h2) (c2 a h1 hx hy _ h3) (c2 a h1 hx hy _ h4)
    intro f hf
    rcases List.mem_cons.1 hf with hf | hf
    · rw [hf]
      exact t
    · refine ih _ h5 (fun p hp => ?_) f hf
      rcases List.mem_cons.1 hp with hp | hp
      · rw [hp]
        exact t
      · exact g p hp

theorem cy_s {n k : ℕ} {c : ℕ → ℕ} {U : Finset ℕ} {D : List ℕ} {B l : List (ℕ × ℕ)} {x0 y0 : ℕ}
    {S : List Se} (h : cy n c D B x0 y0 l S = true) (u : U ⊆ Finset.range n)
    (ck : ∀ i, i < n → c i < k)
    (a : ∀ e ∈ B, e.1 ∈ U → (∃ s ∈ U, s ≠ e.1 ∧ c s = c e.1) → e.2 ∈ U) (g : k < U.card) :
    ∀ i, i < n → i ∉ D → i ∈ U := by
  unfold cy at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, me_s] at h2 h4
  have t0 : x0 ∈ U → y0 ∈ U → ∀ i, i < n → i ∉ D → i ∈ U := fun hx hy i hi j =>
    c2 a h1 hx hy i ((h2 i hi).resolve_left j)
  have t1 := ch_s a S _ h3 fun p hp => by
    rw [List.mem_singleton.1 hp]
    exact t0
  have z : ∀ a b, a ∈ U → b ∈ U → b < a → c a = c b → ∀ i, i < n → i ∉ D → i ∈ U := by
    intro x y hx hy r e
    have f : (!Nat.beq (c x) (c y)) ≠ true := by
      rw [e, Nat.beq_refl]
      decide
    rcases List.mem_cons.1 (mp_s ((h4 x (Finset.mem_range.1 (u hx)) y r).resolve_left f)) with o | o
    · obtain ⟨o1, o2⟩ := Prod.mk.inj o
      exact t0 (by rw [← o1]; exact hy) (by rw [← o2]; exact hx)
    · obtain ⟨p, hp, o⟩ := List.mem_map.1 o
      obtain ⟨o1, o2⟩ := Prod.mk.inj o
      exact t1 p hp (by rw [o1]; exact hy) (by rw [o2]; exact hx)
  obtain ⟨x, hx, y, hy, n', e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.range k) (f := c) (by rw [Finset.card_range]; exact g)
    (fun i hi => Finset.mem_coe.2
      (Finset.mem_range.2 (ck i (Finset.mem_range.1 (u (Finset.mem_coe.1 hi))))))
  rcases Nat.lt_or_gt_of_ne n' with r | r
  · exact z y x hy hx r e.symm
  · exact z x y hx hy r e

end PG.Ap
