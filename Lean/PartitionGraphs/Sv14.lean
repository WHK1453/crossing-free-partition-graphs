import PartitionGraphs.Sv2
import PartitionGraphs.Sv3
import PartitionGraphs.Sv6
import PartitionGraphs.Sv13

namespace PG.Sv

noncomputable section

def L : List (List ℕ) := (W0 ++ W1).map fun e => e.1

theorem L1 : L.Nodup := by decide +kernel

theorem L2 : ∀ l ∈ L, ∀ p, p < 5 → g l p < 6 := by decide +kernel

theorem L3' : ∀ l ∈ L, ∀ l' ∈ L, (∀ p, p < 5 → g l p = g l' p) → l = l' := by decide +kernel

theorem L4 : ((W0 ++ W1).map fun e => e.2.1).sum = 3 := by decide +kernel

theorem L5 : ((W0 ++ W1).map fun e => e.2.2).sum = 3217256 := by decide +kernel

theorem cb {a b : Bool} (h : (bif a then b else false) = true) : a = true ∧ b = true := by
  cases a
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

theorem ck_s {l : List ℕ} {a b : ℕ} (h : ck l a b = true) :
    Nat.land (va l) (nt (Nat.lor (go l) (pe l))) = 0 ∧ pc (Nat.land (vc l) (pe l)) = a ∧
      pc (Nat.land (vc l) (nt (pe l))) = b := by
  unfold ck at h
  obtain ⟨u, v⟩ := cb h
  obtain ⟨v, w⟩ := cb v
  exact ⟨Nat.eq_of_beq_eq_true u, Nat.eq_of_beq_eq_true v, Nat.eq_of_beq_eq_true w⟩

theorem wa : ∀ e ∈ W0 ++ W1, ck e.1 e.2.1 e.2.2 = true := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact w0 e h
  · exact w1 e h

variable {f h : ℕ → ℕ}

theorem lm (l : ∀ p, f p < 6) (c : Cn f 13) : ∃ m ∈ L, Hy m f := by
  have c0 : f 0 = 0 := by
    by_contra n
    obtain ⟨q, hq, _⟩ := c 0 (by omega) (f 0 - 1) (by omega)
    omega
  have c1 : f 1 = 0 ∨ f 1 = f 0 + 1 := by
    by_cases n : f 1 = 0
    · exact Or.inl n
    · obtain ⟨q, hq, e⟩ := c 1 (by omega) (f 1 - 1) (by omega)
      have : q = 0 := by omega
      rw [this] at e
      omega
  have c2 : f 2 = 0 ∨ f 2 = f 0 + 1 ∨ f 2 = f 1 + 1 := by
    by_cases n : f 2 = 0
    · exact Or.inl n
    · obtain ⟨q, hq, e⟩ := c 2 (by omega) (f 2 - 1) (by omega)
      have : q = 0 ∨ q = 1 := by omega
      rcases this with r | r <;> rw [r] at e <;> omega
  have c3 : f 3 = 0 ∨ f 3 = f 0 + 1 ∨ f 3 = f 1 + 1 ∨ f 3 = f 2 + 1 := by
    by_cases n : f 3 = 0
    · exact Or.inl n
    · obtain ⟨q, hq, e⟩ := c 3 (by omega) (f 3 - 1) (by omega)
      have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases this with r | r | r <;> rw [r] at e <;> omega
  have c4 : f 4 = 0 ∨ f 4 = f 0 + 1 ∨ f 4 = f 1 + 1 ∨ f 4 = f 2 + 1 ∨ f 4 = f 3 + 1 := by
    by_cases n : f 4 = 0
    · exact Or.inl n
    · obtain ⟨q, hq, e⟩ := c 4 (by omega) (f 4 - 1) (by omega)
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases this with r | r | r | r <;> rw [r] at e <;> omega
  refine ⟨[f 0, f 1, f 2, f 3, f 4], ?_, l, fun p hp => ?_⟩
  · clear c
    rw [c0] at c1 c2 c3 c4 ⊢
    rcases c1 with c1 | c1 <;> rw [c1] at c2 c3 c4 ⊢ <;>
    rcases c2 with c2 | c2 | c2 <;> rw [c2] at c3 c4 ⊢ <;>
    rcases c3 with c3 | c3 | c3 | c3 <;> rw [c3] at c4 ⊢ <;>
    rcases c4 with c4 | c4 | c4 | c4 | c4 <;> rw [c4] <;> decide +kernel
  · interval_cases p <;> rfl

def Gd (f : ℕ → ℕ) : Prop := ∃ Q, Ni.Nt Q ∧ Rb S 6 (Pf f) Q

theorem gv (l : ∀ p, f p < 6) (c : Cn f 13) (s : Su f) (n : ¬Bd f) (np : ¬Pe f) : Gd f := by
  obtain ⟨m, hm, y⟩ := lm l c
  obtain ⟨e, he, r⟩ := List.mem_map.1 hm
  have z := (ck_s (wa e he)).1
  rw [r] at z
  have a : ¬bt f (Nat.land (va m) (nt (Nat.lor (go m) (pe m)))) := by
    rw [z]
    exact t_0
  rw [t_l, v_b y, t_n y, t_o, p_b y] at a
  have b : bt f (go m) := by
    by_contra k
    exact a ⟨⟨s, n⟩, fun u => u.elim k np⟩
  refine (t_g (l := m) Gd ?_ ?_ 8 le_rfl f y b).2
  · intro f y u v
    obtain ⟨s, n⟩ := (v_b y).1 u
    exact ⟨Pf f, tn (t_L y v), rb_r (cf_f y.a s n)⟩
  · intro f p b y hp hb u v y' k
    obtain ⟨s, n⟩ := (v_b y).1 u
    obtain ⟨s', n'⟩ := (v_b y').1 v
    obtain ⟨Q, k1, k2⟩ := k
    exact ⟨Q, k1, (mv hp hb y.a (cf_f y.a s n) (cf_f y'.a s' n')).t k2⟩

def de (l : List ℕ) (i p : ℕ) : ℕ := if p < 5 then g l p else i / 6 ^ (p - 5) % 6

theorem ix_d (i : ℕ) : ∀ m, ix (fun j => i / 6 ^ j % 6) m = i % 6 ^ m := by
  intro m
  induction m with
  | zero => simp [ix, Nat.mod_one]
  | succ m ih => rw [ix, ih, Nat.mod_pow_succ, mul_comm]

theorem de_i (l : List ℕ) {i : ℕ} (h : i < 1679616) :
    ix (fun j => de l i (5 + j)) 8 = i := by
  have a : (fun j => de l i (5 + j)) = fun j => i / 6 ^ j % 6 := by
    funext j
    unfold de
    rw [ite_eq_right (by omega), show 5 + j - 5 = j by omega]
  rw [a, ix_d]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_eq h (by norm_num))

theorem de_h {l : List ℕ} (hl : l ∈ L) (i : ℕ) : Hy l (de l i) := by
  refine ⟨fun p => ?_, fun p hp => ite_eq_left hp⟩
  unfold de
  split
  · rename_i h
    exact L2 l hl p h
  · exact Nat.mod_lt _ (by omega)

theorem ix_b (f : ℕ → ℕ) (l : ∀ p, f p < 6) : ∀ m j, j < m →
    ix (fun i => f (5 + i)) m / 6 ^ j % 6 = f (5 + j) := by
  intro m
  induction m with
  | zero =>
    intro j h
    omega
  | succ m ih =>
    intro j h
    have a := ix_l (h := fun i => f (5 + i)) (fun i => l _) m
    rw [ix]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with e | e
    · obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - j - 1, by omega⟩
      rw [show f (5 + (j + 1 + d)) * 6 ^ (j + 1 + d) =
        6 ^ j * (6 * (f (5 + (j + 1 + d)) * 6 ^ d)) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih j e
    · rw [e, mul_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a, zero_add,
        Nat.mod_eq_of_lt (l _)]

def Tt (N : List ℕ → ℕ) : Finset ((_ : List ℕ) × ℕ) :=
  L.toFinset.sigma fun l => (Finset.range 1679616).filter fun i => (N l).testBit i = true

theorem Tm {N : List ℕ → ℕ} {x : (_ : List ℕ) × ℕ} :
    x ∈ Tt N ↔ x.1 ∈ L ∧ x.2 < 1679616 ∧ (N x.1).testBit x.2 = true := by
  unfold Tt
  rw [Finset.mem_sigma, List.mem_toFinset, Finset.mem_filter, Finset.mem_range]

theorem Tc (N : List ℕ → ℕ) : (L.map fun l => pc (N l)).sum = (Tt N).card := by
  unfold Tt
  rw [Finset.card_sigma, ← List.sum_toFinset _ L1]
  exact Finset.sum_congr rfl fun l _ => pc_c _

attribute [irreducible] Tt

theorem nu (H : (ℕ → ℕ) → Prop) (N : List ℕ → ℕ)
    (hN : ∀ l f, Hy l f → (bt f (N l) ↔ ((Su f ∧ ¬Bd f) ∧ Cn f 13) ∧ H f))
    (hH : ∀ f h : ℕ → ℕ, (∀ p, f p < 6) → (∀ p, h p < 6) → Pf f = Pf h → H f → H h)
    (A : Set (Vx S 6)) (hA : ∀ P, P ∈ A ↔ ∃ f : ℕ → ℕ, (∀ p, f p < 6) ∧ H f ∧ Pf f = P.1) :
    A.ncard = (L.map fun l => pc (N l)).sum := by
  classical
  have k : ∀ x : (_ : List ℕ) × ℕ, x.1 ∈ L ∧ x.2 < 1679616 ∧ (N x.1).testBit x.2 = true →
      ((Su (de x.1 x.2) ∧ ¬Bd (de x.1 x.2)) ∧ Cn (de x.1 x.2) 13) ∧ H (de x.1 x.2) := by
    rintro x ⟨x1, x2, x3⟩
    refine (hN x.1 _ (de_h x1 x.2)).1 ?_
    unfold bt
    rw [de_i _ x2]
    exact x3
  rw [Tc, ← Set.ncard_image_of_injective A Subtype.val_injective]
  rw [← Finset.card_image_of_injOn (f := fun x : (_ : List ℕ) × ℕ => Pf (de x.1 x.2)),
    ← Set.ncard_coe_finset]
  · refine congrArg Set.ncard (Set.ext fun P => ?_)
    rw [Finset.coe_image]
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨f, f1, f2, f3⟩ := (hA P).1 hP
      obtain ⟨h, h1, h2, h3⟩ := ef P.2
      have c : Cf S 6 (Pf h) := by
        rw [h3]
        exact P.2
      have h4 := hH f h f1 h1 (f3.trans h3.symm) f2
      obtain ⟨l, hl, y⟩ := lm h1 h2
      have b := (hN l h y).2 ⟨⟨⟨cf_u c, cf_b h1 c⟩, h2⟩, h4⟩
      have i6 := ix_l (h := fun i => h (5 + i)) (fun i => h1 _) 8
      refine ⟨⟨l, ix (fun i => h (5 + i)) 8⟩, Finset.mem_coe.2 (Tm.2 ⟨hl, ?_, b⟩), ?_⟩
      · exact lt_of_lt_of_eq i6 (by norm_num)
      · show Pf (de l (ix (fun i => h (5 + i)) 8)) = P.1
        rw [← h3]
        have e : ∀ p, p < 13 → de l (ix (fun i => h (5 + i)) 8) p = h p := by
          intro p hp
          unfold de
          split
          · rename_i z
            exact (y.b p z).symm
          · rw [ix_b h h1 8 (p - 5) (by omega), show 5 + (p - 5) = p by omega]
        refine (ke (de_h hl _).a (cf_u c) fun i hi j hj => ?_).symm
        rw [e i hi, e j hj]
    · rintro ⟨x, hx, rfl⟩
      have x0 : x ∈ Tt N := by
        rw [Finset.mem_coe] at hx
        exact hx
      have x' := (Tm (N := N) (x := x)).1 x0
      obtain ⟨⟨⟨u1, u2⟩, _⟩, u4⟩ := k x x'
      have y := de_h x'.1 x.2
      exact ⟨⟨Pf (de x.1 x.2), cf_f y.a u1 u2⟩, (hA _).2 ⟨_, y.a, u4, rfl⟩, rfl⟩
  · rintro ⟨l, i⟩ hx ⟨l', i'⟩ hx' e
    have x0 : (⟨l, i⟩ : (_ : List ℕ) × ℕ) ∈ Tt N := by
      rw [Finset.mem_coe] at hx
      exact hx
    have x0' : (⟨l', i'⟩ : (_ : List ℕ) × ℕ) ∈ Tt N := by
      rw [Finset.mem_coe] at hx'
      exact hx'
    have x := (Tm (N := N) (x := ⟨l, i⟩)).1 x0
    have x' := (Tm (N := N) (x := ⟨l', i'⟩)).1 x0'
    have w := uq (de_h x.1 i).a (de_h x'.1 i').a (k ⟨l, i⟩ x).1.2 (k ⟨l', i'⟩ x').1.2 e
    have el : l = l' := L3' l x.1 l' x'.1 fun p hp => by
      have := w p (by omega)
      simp only [de, ite_eq_left hp] at this
      exact this
    have ei : i = i' := by
      rw [← de_i l (i := i) x.2.1, ← de_i l' (i := i') x'.2.1]
      exact ix_e 8 fun j hj => w (5 + j) (by omega)
    rw [el, ei]

end

end PG.Sv
