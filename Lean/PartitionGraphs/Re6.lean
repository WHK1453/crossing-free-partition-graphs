import PartitionGraphs.Whole

namespace PG.Re

noncomputable section

open Finset

theorem ws3 (n : ℕ) : ∃ (N : ℕ) (x : Fin N → E 3) (c : Fin N → Fin (6 + n)), 6 + n < N ∧
    Ws 3 N (6 + n) x c ∧ ∀ i, 1 < (univ.filter fun t => c t = i).card := by
  classical
  have cF : Fintype.card (Gc.K7 n) = 6 + n := by simp
  let F := Fintype.equivFinOfCardEq cF
  let c : Gc.K7 n → ℝ := fun i => ((F i).1 : ℝ)
  let r : Gc.K7 n → ℕ := fun _ => 0
  have hc : Function.Injective c := fun i j h => F.injective (Fin.ext (Nat.cast_injective h))
  obtain ⟨x, h, _⟩ := Gc.as (Λ := fun i => Option (Option (Fin (r i))))
    (Gc.x6 (q := 0) (p := 0) c r (fun _ => 1, fun _ => 1))
    (fun i j l h _ => Gc.y6 le_rfl c r hc (fun _ => Or.inr rfl) i j l h)
  have cE : Fintype.card (Σ i, Option (Option (Fin (r i)))) = 2 * (6 + n) := by
    rw [Fintype.card_sigma]
    simp [r]
    ring
  let E := Fintype.equivFinOfCardEq cE
  refine ⟨_, _, _, by omega, Gc.tr h E F (Gc.lf _ 0 0 (by omega)), fun i => ?_⟩
  rw [Gc.fc E F i]
  simp [r]

theorem em {m d k : ℕ} {S : Finset (E m)} (φ : E m →ₗ[ℝ] E d) (ψ : E d →ₗ[ℝ] E m)
    (h : ∀ x, ψ (φ x) = x) (P : Vx S k) (i : (G S k).IsIsolated P) :
    ∃ P' : Vx (S.image φ) k, (G (S.image φ) k).IsIsolated P' ∧
      P'.1 = P.1.image fun A => A.image φ := by
  have hφ : Function.Injective φ := fun x y e => by rw [← h x, ← h y, e]
  have hl : ∀ A : Finset (E m), (A.image φ).image ψ = A := by
    intro A
    rw [image_image]
    exact (image_congr fun x _ => h x).trans image_id
  have c := (Ni.l5 P.2 φ ⊤ 0 (fun _ _ => trivial) fun x _ e => hφ (e.trans (map_zero φ).symm)).1
  refine ⟨⟨_, c⟩, ?_, rfl⟩
  show ∀ w, ¬(G (S.image φ) k).Adj _ w
  rintro ⟨Q', c'⟩ ⟨ne, T, A, B, x, xA, xB, e1, e2⟩
  have e1' : (P.1.image fun A => A.image φ) = insert (insert x A) (insert B T) := e1
  have e2' : Q' = insert A (insert (insert x B) T) := e2
  have rg : ∀ y ∈ S.image φ, y ∈ LinearMap.range φ := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := mem_image.1 hy
    exact ⟨z, rfl⟩
  have b := (Ni.l5 c' ψ (LinearMap.range φ) 0 (fun y hy => by
      rw [sub_zero]
      exact rg y hy) fun y hy e => by
    obtain ⟨z, rfl⟩ := hy
    rw [h] at e
    rw [e, map_zero]).1
  rw [hl] at b
  have ps : (P.1.image fun A => A.image φ).image (fun A => A.image ψ) = P.1 := by
    rw [image_image]
    exact (image_congr fun A _ => hl A).trans image_id
  have m0 : insert x A ∈ P.1.image fun A => A.image φ := by
    rw [e1']
    exact mem_insert_self _ _
  have m1 : B ∈ P.1.image fun A => A.image φ := by
    rw [e1']
    exact mem_insert_of_mem (mem_insert_self _ _)
  have ij : ∀ C : Finset (E d), (∀ y ∈ C, y ∈ S.image φ) → x ∈ S.image φ → x ∉ C →
      ψ x ∉ C.image ψ := by
    intro C hC hx n g
    obtain ⟨y, hy, e⟩ := mem_image.1 g
    obtain ⟨z, rfl⟩ := rg _ (hC y hy)
    obtain ⟨w, rfl⟩ := rg _ hx
    rw [h, h] at e
    rw [e] at hy
    exact n hy
  have xS := cf_s c m0 (mem_insert_self x A)
  have mv : Mv P.1 (Q'.image fun A => A.image ψ) := by
    refine ⟨T.image fun A => A.image ψ, A.image ψ, B.image ψ, ψ x,
      ij A (fun y hy => cf_s c m0 (mem_insert_of_mem hy)) xS xA,
      ij B (fun y hy => cf_s c m1 hy) xS xB, ?_, ?_⟩
    · rw [← ps, e1']
      simp only [image_insert]
    · rw [e2']
      simp only [image_insert]
  have i' : ∀ w, ¬(G S k).Adj P w := i
  refine i' ⟨_, b⟩ ⟨fun e => ?_, mv⟩
  have e' : P.1 = Q'.image fun A => A.image ψ := e
  have aQ : A.image ψ ∈ P.1 := by
    rw [e', e2']
    exact mem_image_of_mem _ (mem_insert_self _ _)
  have aP : insert (ψ x) (A.image ψ) ∈ P.1 := by
    rw [← ps, e1', ← image_insert]
    exact mem_image_of_mem _ (mem_insert_self _ _)
  have An : A.Nonempty := c'.a A (by
    rw [e2']
    exact mem_insert_self _ _)
  obtain ⟨y, hy⟩ := An.image ψ
  have g := cf_q P.2 aQ aP hy (mem_insert_of_mem hy)
  refine ij A (fun y hy => cf_s c m0 (mem_insert_of_mem hy)) xS xA ?_
  rw [g]
  exact mem_insert_self _ _

def up (d : ℕ) : E 3 →ₗ[ℝ] E d :=
  LinearMap.pi fun i => if h : i.1 < 3 then LinearMap.proj ⟨i.1, h⟩ else 0

def dn {d : ℕ} (h : 3 ≤ d) : E d →ₗ[ℝ] E 3 :=
  LinearMap.pi fun i => LinearMap.proj ⟨i.1, i.2.trans_le h⟩

theorem du {d : ℕ} (h : 3 ≤ d) (x : E 3) : dn h (up d x) = x := by
  ext i
  simp [up, dn]

theorem e7 (d k : ℕ) (h : (k = 4 ∧ 5 ≤ d) ∨ (5 ≤ k ∧ 4 ≤ d)) :
    ∃ S : Finset (Fin d → ℝ), k < S.card ∧ ¬(G S k).Connected ∧
      ∀ Q, ¬(G S k).IsIsolated Q := by
  classical
  by_cases h' : k ≤ 5
  · exact w1 d k (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, k = 6 + n := Nat.exists_eq_add_of_le (by omega)
  have d4 : 4 ≤ d := by omega
  have d3 : 3 ≤ d := by omega
  obtain ⟨N, x, c, kN, w, o⟩ := ws3 n
  obtain ⟨S, s1, _, _, _, P, iP, sP⟩ :=
    pg1 3 N (6 + n) N x c (by norm_num) (by omega) kN le_rfl w
  have z : (univ.filter fun i => (univ.filter fun t => c t = i).card = 1).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _
    exact (o i).ne'
  rw [z, card_eq_zero, filter_eq_empty_iff] at sP
  have hφ : Function.Injective (up d) := fun x y e => by rw [← du d3 x, ← du d3 y, e]
  obtain ⟨P', iP', eP⟩ := em (up d) (dn d3) (du d3) P iP
  have ca : (S.image (up d)).card = S.card := card_image_of_injective _ hφ
  have q : (Pi.single ⟨3, d4⟩ 1 : E d) ∉ affineSpan ℝ ((S.image (up d) : Finset (E d)) : Set (E d)) := by
    intro m
    have g : affineSpan ℝ ((S.image (up d) : Finset (E d)) : Set (E d)) ≤
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) ⟨3, d4⟩)).toAffineSubspace := by
      rw [affineSpan_le]
      intro y hy
      obtain ⟨p, _, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      show (up d p) ⟨3, d4⟩ = 0
      simp [up]
    have t : (Pi.single ⟨3, d4⟩ 1 : E d) ⟨3, d4⟩ = 0 := g m
    simp at t
  have t := p71 (6 + n) (S.image (up d)) _ P' (by omega) (by omega) iP' (fun A hA => by
    rw [eP] at hA
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hA
    show 2 ≤ (X.image (up d)).card
    rw [card_image_of_injective _ hφ]
    have := card_pos.2 (P.2.a X hX)
    have := sP hX
    omega) q
  refine ⟨_, ?_, t.1, t.2⟩
  have := card_le_card (subset_insert (Pi.single ⟨3, d4⟩ 1 : E d) (S.image (up d)))
  omega

end

end PG.Re
