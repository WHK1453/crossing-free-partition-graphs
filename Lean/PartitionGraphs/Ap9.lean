import PartitionGraphs.Ap8

namespace PG.Ap

def co (L : List (ℤ × List ℕ)) (j : ℕ) : ℤ := (L.map fun e => e.1 * ((e.2.getD j 0 : ℕ) : ℤ)).sum

def Wf (r : ℕ) (u : List ℕ) : Prop := u.length = r ∧ ∀ j, u.getD j 0 < 524287

def Go (f : List (List ℕ) → Bool) (r : ℕ) : Prop :=
  ∀ l, f l = true → (∀ u ∈ l, Wf r u) → ∀ L : List (ℤ × List ℕ), (L.map Prod.snd).Sublist l →
    L.length = r → (∀ j, j < r → (524287 : ℤ) ∣ co L j) → ∀ e ∈ L, (524287 : ℤ) ∣ e.1

theorem hd_g (u : List ℕ) : hd u = u.getD 0 0 := by
  cases u <;> rfl

theorem rx_g (a b : ℕ) : ∀ (u v : List ℕ), u.length = v.length → (rx a b u v).length = u.length ∧
    ∀ j, (rx a b u v).getD j 0 = (a * u.getD j 0 + b * v.getD j 0) % 524287 := by
  intro u
  induction u with
  | nil =>
    intro v h
    have h' : v = [] := List.length_eq_zero_iff.1 h.symm
    rw [h']
    exact ⟨rfl, fun j => by simp [rx]⟩
  | cons x u ih =>
    intro v h
    cases v with
    | nil => simp at h
    | cons y v =>
      obtain ⟨i1, i2⟩ := ih v (by simpa using h)
      refine ⟨by simp [rx, i1], fun j => ?_⟩
      cases j with
      | zero => simp [rx]
      | succ j => simpa [rx] using i2 j

theorem rr_g {r : ℕ} {u v : List ℕ} (hu : Wf (r + 1) u) (hv : Wf (r + 1) v) : Wf r (rr v u) ∧
    ∀ j, (rr v u).getD j 0 =
      (v.getD 0 0 * u.getD (j + 1) 0 + (524287 - u.getD 0 0) * v.getD (j + 1) 0) % 524287 := by
  have e : ∀ (w : List ℕ) (j : ℕ), w.tail.getD j 0 = w.getD (j + 1) 0 := by
    intro w j
    cases w <;> simp
  obtain ⟨a, b⟩ := rx_g (hd v) (524287 - hd u) u.tail v.tail
    (by rw [List.length_tail, List.length_tail, hu.1, hv.1])
  have b' : ∀ j, (rr v u).getD j 0 =
      (v.getD 0 0 * u.getD (j + 1) 0 + (524287 - u.getD 0 0) * v.getD (j + 1) 0) % 524287 := by
    intro j
    rw [← e, ← e, ← hd_g, ← hd_g]
    exact b j
  refine ⟨⟨?_, fun j => ?_⟩, b'⟩
  · unfold rr
    rw [a, List.length_tail, hu.1, Nat.add_sub_cancel]
  · rw [b' j]
    exact Nat.mod_lt _ (by norm_num)

theorem p5 {a b : ℤ} (h : (524287 : ℤ) ∣ a * b) : (524287 : ℤ) ∣ a ∨ (524287 : ℤ) ∣ b := by
  have p : Nat.Prime 524287 := by norm_num
  have e : (524287 : ℤ) = ((524287 : ℕ) : ℤ) := rfl
  rw [e, Int.natCast_dvd] at h ⊢
  rw [Int.natCast_dvd]
  rw [Int.natAbs_mul] at h
  exact (Nat.Prime.dvd_mul p).1 h

theorem co_r {r : ℕ} {v : List ℕ} (hv : Wf (r + 1) v) (j : ℕ) : ∀ L : List (ℤ × List ℕ),
    (∀ e ∈ L, Wf (r + 1) e.2) → (524287 : ℤ) ∣ co (L.map fun e => (e.1, rr v e.2)) j -
      ((v.getD 0 0 : ℕ) * co L (j + 1) - (v.getD (j + 1) 0 : ℕ) * co L 0) := by
  intro L
  induction L with
  | nil =>
    intro _
    simp [co]
  | cons e L ih =>
    intro h
    obtain ⟨x, hx⟩ := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    have he := h e List.mem_cons_self
    have g := (rr_g he hv).2 j
    have l := he.2 0
    have c1 : ∀ (a : ℤ) (w : List ℕ) (i : ℕ),
        co ((a, w) :: L) i = a * ((w.getD i 0 : ℕ) : ℤ) + co L i := fun a w i => by simp [co]
    have c2 : co ((e :: L).map fun e => (e.1, rr v e.2)) j =
        e.1 * (((rr v e.2).getD j 0 : ℕ) : ℤ) + co (L.map fun e => (e.1, rr v e.2)) j := by
      simp [co]
    have m := Nat.div_add_mod (v.getD 0 0 * e.2.getD (j + 1) 0 +
      (524287 - e.2.getD 0 0) * v.getD (j + 1) 0) 524287
    rw [← g] at m
    have m' := congrArg (Nat.cast : ℕ → ℤ) m
    push_cast [Nat.cast_sub l.le] at m'
    rw [c2, show e :: L = (e.1, e.2) :: L from rfl, c1, c1]
    refine ⟨x + e.1 * ((v.getD (j + 1) 0 : ℕ) : ℤ) - e.1 * (((v.getD 0 0 * e.2.getD (j + 1) 0 +
      (524287 - e.2.getD 0 0) * v.getD (j + 1) 0) / 524287 : ℕ) : ℤ), ?_⟩
    push_cast [Nat.cast_sub l.le]
    linear_combination hx + e.1 * m'

theorem st_s {f : List (List ℕ) → Bool} {r : ℕ} (g : Go f r) {l : List (List ℕ)} {v : List ℕ}
    (hv : Wf (r + 1) v) (w : ∀ u ∈ l, Wf (r + 1) u) (n : hd v ≠ 0) (h : f (l.map (rr v)) = true)
    (c : ℤ) (L : List (ℤ × List ℕ)) (s : (L.map Prod.snd).Sublist l) (e : L.length = r)
    (z : ∀ j, j < r + 1 → (524287 : ℤ) ∣ co ((c, v) :: L) j) :
    ∀ e ∈ (c, v) :: L, (524287 : ℤ) ∣ e.1 := by
  have wL : ∀ e ∈ L, Wf (r + 1) e.2 := fun e he =>
    w _ (s.subset (List.mem_map.2 ⟨e, he, rfl⟩))
  have c1 : ∀ i, co ((c, v) :: L) i = c * ((v.getD i 0 : ℕ) : ℤ) + co L i := fun i => by simp [co]
  have t := g _ h (fun u hu => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      exact (rr_g (w x hx) hv).1) (L.map fun e => (e.1, rr v e.2))
    (by
      have s' := s.map (rr v)
      rw [List.map_map] at s' ⊢
      exact s') (by rw [List.length_map, e]) (fun j hj => by
      have a := z 0 (by omega)
      have b := z (j + 1) (by omega)
      rw [c1] at a b
      have q := co_r hv j L wL
      rw [← sub_add_cancel (co (L.map fun e => (e.1, rr v e.2)) j)
        (((v.getD 0 0 : ℕ) : ℤ) * co L (j + 1) - (v.getD (j + 1) 0 : ℕ) * co L 0)]
      refine dvd_add q ?_
      have : ((v.getD 0 0 : ℕ) : ℤ) * co L (j + 1) - (v.getD (j + 1) 0 : ℕ) * co L 0 =
          ((v.getD 0 0 : ℕ) : ℤ) * (c * ((v.getD (j + 1) 0 : ℕ) : ℤ) + co L (j + 1)) -
          (v.getD (j + 1) 0 : ℕ) * (c * ((v.getD 0 0 : ℕ) : ℤ) + co L 0) := by ring
      rw [this]
      exact dvd_sub (b.mul_left _) (a.mul_left _))
  have t' : ∀ e ∈ L, (524287 : ℤ) ∣ e.1 := fun e he =>
    t (e.1, rr v e.2) (List.mem_map.2 ⟨e, he, rfl⟩)
  intro x hx
  rcases List.mem_cons.1 hx with hx | hx
  · rw [hx]
    have a := z 0 (by omega)
    rw [c1] at a
    have b : (524287 : ℤ) ∣ co L 0 := by
      apply List.dvd_sum
      intro y hy
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy
      exact (t' o ho).mul_right _
    have q := (dvd_add_left b).1 a
    rcases p5 q with q | q
    · exact q
    · exfalso
      rw [hd_g] at n
      have q' : (524287 : ℕ) ∣ v.getD 0 0 := by exact_mod_cast q
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero n) q') (not_le.2 (hv.2 0))
  · exact t' x hx

theorem ds_s {f : List (List ℕ) → Bool} {r : ℕ} (g : Go f r) : Go (ds f) (r + 1) := by
  intro l
  induction l with
  | nil =>
    intro _ _ L s e
    have t := List.length_eq_zero_iff.2 (List.sublist_nil.1 s)
    rw [List.length_map] at t
    omega
  | cons v l ih =>
    intro h w L s e z
    unfold ds at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    have w' : ∀ u ∈ l, Wf (r + 1) u := fun u hu => w u (List.mem_cons_of_mem _ hu)
    cases s' : L.map Prod.snd with
    | nil =>
      have t := congrArg List.length s'
      rw [List.length_map, List.length_nil] at t
      omega
    | cons a M =>
      rw [s'] at s
      cases s with
      | cons _ s => exact ih h3 w' L (by rw [s']; exact s) e z
      | cons_cons _ s =>
        obtain ⟨⟨c, a'⟩, L', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 s'
        refine st_s g (w _ List.mem_cons_self) w' ?_ h2 c L' s (by simpa using e) z
        intro n
        rw [n] at h1
        exact absurd h1 (by decide)

end PG.Ap
