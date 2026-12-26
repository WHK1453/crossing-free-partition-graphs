import PartitionGraphs.Vi9

namespace PG.Vi

set_option linter.unusedSectionVars false

noncomputable section

def j : E 2 →ₗ[ℝ] E 3 :=
  LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, 0]

def l : E 3 →ₗ[ℝ] E 2 := LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1]

def J (x : E 2) : E 3 := j x + ![0, 0, 1]

theorem lj (x : E 2) : l (J x) = x := by
  ext i
  fin_cases i
  · show x 0 + 0 = x 0
    exact add_zero _
  · show x 1 + 0 = x 1
    exact add_zero _

theorem j2 (x : E 2) : J x 2 = 1 := by simp [J, j]

theorem hm {F : E 2 → ℝ} (a : Ae F) : ∃ f : E 3 →ₗ[ℝ] ℝ, ∀ x, f (J x) = F x := by
  obtain ⟨φ, r, e⟩ := a
  refine ⟨φ.comp l - r • LinearMap.proj 2, fun x => ?_⟩
  rw [LinearMap.sub_apply, LinearMap.comp_apply, lj, LinearMap.smul_apply, LinearMap.proj_apply,
    j2, e, smul_eq_mul, mul_one]

variable {S : Finset (E 2)} {k : ℕ} {P Q : Finset (Finset (E 2))}

theorem q1 (c : Cf S k P) : Ok J S k P := by
  refine ⟨c.a, fun A a B b n => ?_, c.c, c.d⟩
  obtain ⟨F, hF, u, w⟩ := sp_o (cf_p c a b n)
  obtain ⟨f, e⟩ := hm hF
  exact ⟨f, fun x hx => by rw [e]; exact u x hx, fun x hx => by rw [e]; exact w x hx⟩

theorem q2 (o : Ok J S k P) : Cf S k P := by
  refine ⟨o.a, fun A a B b n => ?_, o.c, o.d⟩
  obtain ⟨f, u, w⟩ := o.b A a B b n
  refine (sp_i (fun x => f (J x)) ⟨f.comp j, -f ![0, 0, 1], fun x => ?_⟩ u w).dj
  show f (j x + ![0, 0, 1]) = f (j x) - -f ![0, 0, 1]
  rw [map_add, sub_neg_eq_add]

theorem q3 (o : Ok J S k P) (r : Rg J S k P Q) : Rb S k P Q := by
  unfold Rg at r
  induction r with
  | refl => exact rb_r (q2 o)
  | tail _ e ih => exact ih.t (rb_m (q2 e.1) (q2 e.2.1) e.2.2)

theorem q4 (x y : E 2) (n : x ≠ y) (c : ℝ) : J x ≠ c • J y := by
  intro e
  have h := congrFun e 2
  rw [Pi.smul_apply, j2, j2, smul_eq_mul, mul_one] at h
  rw [← h, one_smul] at e
  apply n
  rw [← lj x, e, lj]

theorem q5 {p : E 2} {h : E 3 →ₗ[ℝ] ℝ} (hp : p ∈ S) (h1 : h (J p) < 0)
    (h2 : ∀ x ∈ S, x ≠ p → 0 < h (J x)) : ∀ (n : ℕ) (P : Finset (Finset (E 2)))
    (A : Finset (E 2)), Ok J S k P → A ∈ P → p ∉ A → (S \ A).card ≤ n →
    ∃ Q, Rg J S k P Q ∧ {p} ∈ Q := by
  intro n
  induction n with
  | zero | succ n ih => ?_
  all_goals
    intro P A o AP pA hn
    have sS : ∀ {P}, Ok J S k P → ∀ C ∈ P, ∀ y ∈ C, y ∈ S := fun o C hC y hy => by
      rw [← o.c]
      exact Finset.mem_biUnion.2 ⟨C, hC, hy⟩
    have t := hp
    rw [← o.c] at t
    obtain ⟨B, BP, pB⟩ := Finset.mem_biUnion.1 t
    have pB : p ∈ B := pB
    by_cases c : 1 < B.card
    swap
    · obtain ⟨w, e⟩ := Finset.card_eq_one.1
        (le_antisymm (not_lt.1 c) (Finset.card_pos.2 (o.a B BP)))
      rw [e, Finset.mem_singleton] at pB
      exact ⟨P, .refl, by rw [pB, ← e]; exact BP⟩
    obtain ⟨x, xB, xp⟩ := Finset.exists_mem_ne c p
    obtain ⟨Q, y, r, yA, y0, yQ, _⟩ := co (h := h) o AP
      (fun x hx => h2 x (sS o A AP x hx) fun e => pA (by rw [← e]; exact hx))
      (fun x hx => by
        by_cases e : x = p
        · rw [e]
          exact h1.ne
        · exact (h2 x hx e).ne') (fun x _ y _ => q4 x y)
      ⟨B, BP, fun e => pA (by rw [← e]; exact pB), c, x, xB, h2 x (sS o B BP x xB) xp⟩
    have oQ := ro o r
    have yS := sS oQ _ yQ y (Finset.mem_insert_self _ _)
    have m : y ∈ S \ A := Finset.mem_sdiff.2 ⟨yS, yA⟩
  · have := Finset.card_pos.2 ⟨y, m⟩
    omega
  · obtain ⟨Q', r', z⟩ := ih Q (insert y A) oQ yQ (fun e => by
      rcases Finset.mem_insert.1 e with e | e
      · rw [e] at h1
        exact lt_asymm h1 y0
      · exact pA e) (by
        have e : S \ insert y A = (S \ A).erase y := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [e, Finset.card_erase_of_mem m]
        omega)
    exact ⟨Q', r.trans r', z⟩

end

end PG.Vi

namespace PG

theorem p81 : P81 := by
  intro k S P k4 c
  have n : S.Nonempty := Finset.card_pos.1 (by have := cf_c c; omega)
  obtain ⟨p, e⟩ := ex_p n
  obtain ⟨hp, H, aH, H1, H2⟩ := id e
  obtain ⟨h, eh⟩ := Vi.hm (ae_n aH)
  obtain ⟨B, BP, pB⟩ := cf_x c hp
  obtain ⟨A, hA⟩ : (P.erase B).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem BP, c.d]
    omega
  obtain ⟨AB, AP⟩ := Finset.mem_erase.1 hA
  have o := Vi.q1 c
  obtain ⟨Q, r, q⟩ := Vi.q5 (h := h) hp (by rw [eh]; linarith)
    (fun x hx n => by rw [eh]; linarith [H2 x hx n]) (S \ A).card P A o AP
    (fun pA => AB (cf_q c AP BP pA pB)) le_rfl
  exact ⟨Q, p, Vi.q3 o r, e, q⟩

end PG
