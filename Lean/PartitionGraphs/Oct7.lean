import PartitionGraphs.Oct0
import PartitionGraphs.Cert

set_option Elab.async false

namespace PG.Oct

theorem co_s (a b c d e : ℕ) : co a b c d e 0 + co a b c d e 1 + co a b c d e 2 +
    co a b c d e 3 + co a b c d e 4 = 0 := by
  simp only [co, dd]
  ring

theorem co_t (a b c d e t : ℕ) (h : t < 3) : co a b c d e 0 * q a t + co a b c d e 1 * q b t +
    co a b c d e 2 * q c t + co a b c d e 3 * q d t + co a b c d e 4 * q e t = 0 := by
  simp only [co, dd]
  interval_cases t <;> ring

def vs (s : ℕ → ℤ) (e : It) : Prop :=
  0 < s e.a * s e.b ∧ 0 < s e.a * s e.c ∧ 0 < s e.x * s e.y ∧ s e.z * s e.a < 0

theorem qa_s {s : ℕ → ℤ} {a b c : ℕ} : ∀ {q : Q}, qa s a q = true →
    ∃ e ∈ fq a b c q, 0 < s e.x * s e.y ∧ s e.z * s a < 0 := by
  intro q
  induction q with
  | n =>
    intro h
    simp [qa] at h
  | c x y z t ih =>
    intro h
    simp only [qa, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨⟨a, b, c, x, y, z⟩, by simp [fq], h⟩
    · obtain ⟨e, u, v⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem _ u, v⟩

theorem ra_s {s : ℕ → ℤ} {i j k : ℕ} : ∀ {r : R}, ra s i j k r = true → ∃ e ∈ fr r, vs s e := by
  intro r
  induction r with
  | n =>
    intro h
    simp [ra] at h
  | c a b c q t ih =>
    intro h
    rw [ra] at h
    cases o : (Nat.beq a i && (Nat.beq b j && Nat.beq c k)) with
    | true =>
      rw [o, Bool.cond_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨e, u, v⟩ := qa_s (b := b) (c := c) h.2.2
      obtain ⟨o1, o2, o3⟩ := fq_a u
      refine ⟨e, List.mem_append_left _ u, ?_⟩
      unfold vs
      rw [o1, o2, o3]
      exact ⟨h.1, h.2.1, v⟩
    | false =>
      rw [o, Bool.cond_false] at h
      obtain ⟨e, u, v⟩ := ih h
      exact ⟨e, List.mem_append_right _ u, v⟩

theorem rb_s {s : ℕ → ℤ} : ∀ {m : List ℕ}, rb s m = true → ∃ e ∈ F, vs s e
  | [], h => by simp [rb] at h
  | [_], h => by simp [rb] at h
  | [_, _], h => by simp [rb] at h
  | _ :: _ :: _ :: _, h => by
    obtain ⟨r, a, b⟩ := List.any_eq_true.1 h
    obtain ⟨e, u, v⟩ := ra_s b
    exact ⟨e, List.mem_flatMap.2 ⟨r, a, u⟩, v⟩

theorem z4s {a b c d : ℕ} (h : a < 8) (h1 : b < a) (h2 : c < b) (h3 : d < c) :
    dd a b c d ≠ 0 := by
  have t := z4t
  simp only [z4, List.all_eq_true, List.mem_range, decide_eq_true_eq] at t
  exact t a h b h1 c h2 d h3

theorem z5s {a b c d e : ℕ} (h : a < 8) (h1 : b < a) (h2 : c < b) (h3 : d < c) (h4 : e < d) :
    ∃ o ∈ F, vs (sg a b c d e) o := by
  have t := z5t
  simp only [z5, List.all_eq_true, List.mem_range, Bool.or_eq_true] at t
  rcases t a h b h1 c h2 d h3 e h4 with u | u
  · exact rb_s u
  · exact rb_s u

end PG.Oct
