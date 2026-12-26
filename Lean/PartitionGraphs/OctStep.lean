import PartitionGraphs.OctSpread
namespace PG.Oct
open Eight
variable {f : ℕ → ℕ} {i : ℕ}
set_option maxHeartbeats 1800000
def layer (i z : ℕ) := spread (4^i) (spread (2*4^i) z)
theorem ex4 (p : ℕ → Prop) : (∃ b, b < 4 ∧ p b) ↔ (p 0 ∨ p 2) ∨ (p 1 ∨ p 3) := by
  constructor
  · rintro ⟨b,l,u⟩
    interval_cases b <;> tauto
  · rintro ((a|a)|(a|a))
    · exact ⟨0,by decide,a⟩
    · exact ⟨2,by decide,a⟩
    · exact ⟨1,by decide,a⟩
    · exact ⟨3,by decide,a⟩
theorem layerT (h : Legal f) (hi : i < 8) (z : ℕ) :
    bt f (layer i z) ↔ ∃ b, b < 4 ∧ bt (Function.update f i b) z := by
  obtain ⟨a,b,c,d⟩ := tables i hi
  have l (g) (u : Legal g) : bt g (low (1*4^i)) ↔ g i = 0 ∨ g i = 2 := by
    rw [one_mul,a,to',tagT u hi (by decide),tagT u hi (by decide)]
  have r (g) (u : Legal g) : bt g (low (2*4^i)) ↔ g i = 0 ∨ g i = 1 := by
    rw [b,to',tagT u hi (by decide),tagT u hi (by decide)]
  have t (j : ℕ) (hj : j ≤ 1) :
      bt (Function.update f i j) (spread (2*4^i) z) ↔
        bt (Function.update f i j) z ∨ bt (Function.update f i (j+2)) z := by
    have w := two (ul h i (show j < 4 by omega)) hi z j (j+2) 2 (by omega) rfl
      (fun g u e => (r g u).mpr (by omega)) (fun g u e => mt (r g u).mp (by omega)) d
      (Or.inl (Function.update_self ..))
    simpa only [Function.update_idem] using w
  rw [ex4]
  have e : (f i = 0 ∨ f i = 1) ∨ (f i = 2 ∨ f i = 3) := by have := h i;omega
  unfold layer
  rcases e with q|q
  · have w := two h hi (spread (2*4^i) z) 0 1 1 (by decide) rfl
      (fun g u e => (l g u).mpr (by omega)) (fun g u e => mt (l g u).mp (by omega))
      (by simpa only [one_mul] using c) q
    rw [one_mul,t 0 (by decide),t 1 (by decide)] at w
    exact w
  · have w := two h hi (spread (2*4^i) z) 2 3 1 (by decide) rfl
      (fun g u e => (l g u).mpr (by omega)) (fun g u e => mt (l g u).mp (by omega))
      (by simpa only [one_mul] using c) q
    have v (j : ℕ) (hj : j ≤ 1) :
        bt (Function.update f i (j+2)) (spread (2*4^i) z) ↔
          bt (Function.update f i j) z ∨ bt (Function.update f i (j+2)) z := by
      have k := two (ul h i (show j+2 < 4 by omega)) hi z j (j+2) 2 (by omega) rfl
        (fun g u e => (r g u).mpr (by omega)) (fun g u e => mt (r g u).mp (by omega)) d
        (Or.inr (Function.update_self ..))
      simpa only [Function.update_idem] using k
    rw [one_mul] at w
    exact w.trans (or_congr (v 0 (by decide)) (v 1 (by decide)))
theorem stepT (h : Legal f) (z : ℕ) : bt f (step z) ↔ Cf S 4 (Pf f) ∧
    ∃ i, i < 8 ∧ ∃ b, b < 4 ∧ bt (Function.update f i b) z := by
  unfold step
  rw [ta,validT h]
  apply and_congr_right'
  simp only [to']
  suffices k : ∀ p : ℕ → Prop,
      (((p 0 ∨ p 1) ∨ (p 2 ∨ p 3)) ∨ ((p 4 ∨ p 5) ∨ (p 6 ∨ p 7))) ↔
      ∃ i, i < 8 ∧ p i by
    apply (k (fun i => bt f (layer i z))).trans
    exact exists_congr fun i => and_congr_right fun hi => layerT h hi z
  intro p
  constructor
  · rintro (((a|a)|(a|a))|((a|a)|(a|a)))
    · exact ⟨0,by decide,a⟩
    · exact ⟨1,by decide,a⟩
    · exact ⟨2,by decide,a⟩
    · exact ⟨3,by decide,a⟩
    · exact ⟨4,by decide,a⟩
    · exact ⟨5,by decide,a⟩
    · exact ⟨6,by decide,a⟩
    · exact ⟨7,by decide,a⟩
  · rintro ⟨i,m,a⟩
    interval_cases i <;> tauto
end PG.Oct
