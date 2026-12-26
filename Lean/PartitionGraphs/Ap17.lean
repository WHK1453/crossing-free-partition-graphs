import PartitionGraphs.Ap7
import PartitionGraphs.Ap14
import PartitionGraphs.Ap16

set_option maxRecDepth 100000

namespace PG.Ap

def tc : Bool := Ix.all fun i => Ix.all fun j => decide (i = j) || Ix.all fun l =>
  decide (l = i) || decide (l = j) || decide ((tb 4 T1 j 0 - tb 4 T1 i 0) *
    (tb 4 T1 l 1 - tb 4 T1 i 1) - (tb 4 T1 j 1 - tb 4 T1 i 1) *
    (tb 4 T1 l 0 - tb 4 T1 i 0) ≠ 0)

theorem t4 : tc = true := by decide +kernel

noncomputable section

theorem ix_i {i : ℕ} : i ∈ Ix ↔ i ∈ I6 := by
  rw [← ix_m, List.mem_toFinset]

theorem xi : ∀ i ∈ I6, ∀ j ∈ I6, Xp T1 4 i = Xp T1 4 j → i = j := by
  rw [xp_pt]
  exact ij_s i1 Finset.sdiff_subset

theorem x3 : ∀ x ∈ I6.image (Xp T1 4), ∀ y ∈ I6.image (Xp T1 4), ∀ z ∈ I6.image (Xp T1 4),
    x ≠ y → z ≠ x → z ≠ y → Disjoint (hu {x, y}) (hu {z}) := by
  intro x hx y hy z hz n1 n2 n3
  rw [xp_pt] at hx hy hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hz
  have t := t4
  simp only [tc, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  have t := (t i (ix_i.2 hi) j (ix_i.2 hj)).resolve_left fun h => n1 (by rw [h])
  have t := (t l (ix_i.2 hl)).resolve_left fun h => h.elim (fun h => n2 (by rw [h]))
    fun h => n3 (by rw [h])
  unfold hu
  rw [Finset.coe_singleton, convexHull_singleton, Set.disjoint_singleton_right, Finset.coe_insert,
    Finset.coe_singleton, convexHull_pair]
  rintro ⟨a, b, _, _, ab, e⟩
  have e0 : a * ((tb 4 T1 i 0 : ℤ) : ℝ) + b * ((tb 4 T1 j 0 : ℤ) : ℝ) = ((tb 4 T1 l 0 : ℤ) : ℝ) :=
    congrFun e 0
  have e1 : a * ((tb 4 T1 i 1 : ℤ) : ℝ) + b * ((tb 4 T1 j 1 : ℤ) : ℝ) = ((tb 4 T1 l 1 : ℤ) : ℝ) :=
    congrFun e 1
  apply t
  have h : a = 1 - b := by linarith
  subst h
  have g : (((tb 4 T1 j 0 - tb 4 T1 i 0) * (tb 4 T1 l 1 - tb 4 T1 i 1) -
      (tb 4 T1 j 1 - tb 4 T1 i 1) * (tb 4 T1 l 0 - tb 4 T1 i 0) : ℤ) : ℝ) = 0 := by
    push_cast
    rw [← e0, ← e1]
    ring
  exact_mod_cast g

open Classical in
def wg (x : E 4) : ℝ := if h : ∃ i ∈ I6, Xp T1 4 i = x then ((h.choose + 1 : ℕ) : ℝ) else 1

theorem wg_p (x : E 4) : 0 < wg x := by
  unfold wg
  split_ifs
  · exact Nat.cast_pos.2 (Nat.succ_pos _)
  · exact one_pos

theorem wg_i {i : ℕ} (hi : i ∈ I6) : up wg (Xp T1 4 i) = Yp i := by
  have h : ∃ j ∈ I6, Xp T1 4 j = Xp T1 4 i := ⟨i, hi, rfl⟩
  have e : h.choose = i := xi _ h.choose_spec.1 _ hi h.choose_spec.2
  have w : wg (Xp T1 4 i) = ((i + 1 : ℕ) : ℝ) := by
    unfold wg
    rw [dite_eq_left h, e]
  funext t
  unfold up Yp
  rw [w]
  congr 1

theorem im_u {J : Finset ℕ} (s : J ⊆ I6) : (J.image (Xp T1 4)).image (up wg) = J.image Yp := by
  rw [Finset.image_image]
  exact Finset.image_congr fun i hi => wg_i (s hi)

theorem yi : ∀ i ∈ I6, ∀ j ∈ I6, Yp i = Yp j → i = j := by
  intro i hi j hj h
  rw [← wg_i hi, ← wg_i hj] at h
  have t := congrArg dn h
  rw [dn_u wg_p, dn_u wg_p] at t
  exact xi i hi j hj t

theorem g0 : Gn (I6.image Yp) 0 := by
  intro x hx y hy n h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨t, e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  rw [AffineMap.lineMap_apply_module] at e
  have a4 : (1 - t) * ((i + 1 : ℕ) : ℝ) + t * ((j + 1 : ℕ) : ℝ) = 0 := by
    have a := congrFun e 4
    simpa [Yp] using a
  have ai : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have aj : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  by_cases z : 1 - t = 0
  · rw [z, zero_mul, zero_add] at a4
    have : t = 1 := by linarith
    rw [this, one_mul] at a4
    exact aj a4
  · apply n
    rw [xi i hi j hj ?_]
    funext s
    have a : (1 - t) * (((i + 1 : ℕ) : ℝ) * Xp T1 4 i s) + t * (((j + 1 : ℕ) : ℝ) * Xp T1 4 j s) =
        0 := by
      have a := congrFun e s.castSucc
      have g : s.castSucc.1 < 4 := s.2
      have y : ∀ l, Yp l s.castSucc = ((l + 1 : ℕ) : ℝ) * Xp T1 4 l s := by
        intro l
        unfold Yp
        rw [ite_eq_left g]
        rfl
      rw [← y, ← y]
      exact a
    have b : ((1 - t) * ((i + 1 : ℕ) : ℝ)) * (Xp T1 4 i s - Xp T1 4 j s) = 0 := by
      linear_combination a - Xp T1 4 j s * a4
    exact sub_eq_zero.1 ((mul_eq_zero.1 b).resolve_left (mul_ne_zero z ai))

theorem t5 : ∃ P : Vx (I6.image (Xp T1 4)) 4, P.1 = (Finset.range 4).image (Pt T1 C1 4 I6) ∧
    (G (I6.image (Xp T1 4)) 4).IsIsolated P ∧ ∃ Q, P ≠ Q := t3

theorem i6c : I6.card = 26 := by decide +kernel

theorem gy (k : ℕ) : ∃ F : Gp (I6.image Yp) k 0 ≃g G (I6.image (Xp T1 4)) k,
    ∀ P, (F.symm P).1.1 = im (up wg) P.1 := by
  rw [← im_u (Finset.Subset.refl I6)]
  exact gi wg_p _ k

end

end PG.Ap

namespace PG

open Ap

theorem a2 : (I6.image Yp).card = 26 ∧ Iz (I6.image Yp) ∧ Gq (I6.image Yp) ∧
    Gn (I6.image Yp) 0 ∧
    (∀ k, Nonempty (Gp (I6.image Yp) k 0 ≃g G (I6.image (Xp T1 4)) k)) ∧
    (∃ P, P.1.1 = (Finset.range 4).image
        (fun a => (I6.filter fun i => C1.getD i 0 = a).image Yp) ∧
      (Gp (I6.image Yp) 4 0).IsIsolated P) ∧
    ¬(Gp (I6.image Yp) 4 0).Connected ∧
    Nat.card {P : Vx (I6.image Yp) 25 | Rd 0 P.1} = 325 ∧
    Nat.card (Gp (I6.image Yp) 25 0).edgeSet = 7800 := by
  have c : (I6.image (Xp T1 4)).card = 26 := by
    rw [Finset.card_image_of_injOn, i6c]
    exact fun i hi j hj h => xi i hi j hj h
  obtain ⟨F, hF⟩ := gy 4
  obtain ⟨P, p1, p2, Q, p3⟩ := t5
  have q : (Gp (I6.image Yp) 4 0).IsIsolated (F.symm P) := by
    have p2' : ∀ w, ¬(G (I6.image (Xp T1 4)) 4).Adj P w := p2
    show ∀ w, ¬(Gp (I6.image Yp) 4 0).Adj (F.symm P) w
    intro w a
    have b := F.map_rel_iff.2 a
    have b' : (G (I6.image (Xp T1 4)) 4).Adj (F (F.symm P)) (F w) := b
    rw [F.apply_symm_apply] at b'
    exact p2' _ b'
  obtain ⟨u, v⟩ := pc (fp_c x3) (by rw [c]; norm_num)
  rw [c] at u v
  obtain ⟨H, _⟩ := gy 25
  refine ⟨?_, ?_, gq5, g0, fun k => ⟨(gy k).choose⟩, ⟨F.symm P, ?_, q⟩,
    nc q (Q := F.symm Q) fun h => p3 (F.symm.injective h), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, i6c]
    exact fun i hi j hj h => yi i hi j hj h
  · intro x hx t
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, yp i t⟩
  · rw [hF, p1]
    unfold im
    rw [Finset.image_image]
    exact Finset.image_congr fun a _ => im_u (Finset.filter_subset _ _)
  · exact (Nat.card_congr H.toEquiv).trans u
  · have w : Nat.card (Gp (I6.image Yp) 25 0).edgeSet =
        Nat.card (G (I6.image (Xp T1 4)) 25).edgeSet := Nat.card_congr H.mapEdgeSet
    have v' : 2 * Nat.card (G (I6.image (Xp T1 4)) 25).edgeSet = 15600 := v
    omega

end PG
