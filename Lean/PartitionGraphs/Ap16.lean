import PartitionGraphs.Hy2
import PartitionGraphs.Ap15

namespace PG.Ap

noncomputable section

set_option linter.unusedSectionVars false

open Classical in
theorem ec {W : Type*} [Fintype W] (K : SimpleGraph W) :
    2 * Nat.card K.edgeSet = ∑ a : W, (Finset.univ.filter fun b => K.Adj a b).card := by
  have h1 : (Finset.univ.filter fun p : W × W => K.Adj p.1 p.2).card =
      ∑ a : W, (Finset.univ.filter fun b => K.Adj a b).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have h2 : Nat.card K.edgeSet = (Finset.univ.filter fun e : Sym2 W => e ∈ K.edgeSet).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← h1, h2, Finset.card_eq_sum_card_fiberwise (f := fun p : W × W => s(p.1, p.2))
    (t := Finset.univ.filter fun e : Sym2 W => e ∈ K.edgeSet)]
  · rw [Finset.sum_const_nat (m := 2), mul_comm]
    intro e he
    have he' := (Finset.mem_filter.1 he).2
    induction e using Sym2.ind with
    | mk a b =>
      have ab : K.Adj a b := he'
      have t : ((Finset.univ.filter fun p : W × W => K.Adj p.1 p.2).filter
          fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
        constructor
        · exact fun h => h.2
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨ab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨ab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [t]
      exact Finset.card_pair fun z => ab.ne (Prod.mk.inj z).1
  · intro p hp
    have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'⟩)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

def fp (S s : Finset V) : Finset (Finset V) := insert s ((S \ s).image fun z => {z})

theorem fp_2 {S s A : Finset V} (h : A ∈ fp S s) (c : 1 < A.card) : A = s := by
  rcases Finset.mem_insert.1 h with h | h
  · exact h
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 h
    simp at c

theorem fp_a {S s t : Finset V} (hs : s ∈ S.powersetCard 2) (ht : t ∈ S.powersetCard 2)
    (cs : Cf S (S.card - 1) (fp S s)) (ct : Cf S (S.card - 1) (fp S t)) :
    (G S (S.card - 1)).Adj ⟨_, cs⟩ ⟨_, ct⟩ ↔ t ≠ s ∧ ¬Disjoint s t := by
  obtain ⟨s1, s2⟩ := Finset.mem_powersetCard.1 hs
  obtain ⟨t1, t2⟩ := Finset.mem_powersetCard.1 ht
  constructor
  · rintro ⟨n, R, A, B, x, xA, xB, e1, e2⟩
    have e1' : fp S s = insert (insert x A) (insert B R) := e1
    have e2' : fp S t = insert A (insert (insert x B) R) := e2
    have aA := ct.a A (by rw [e2']; exact Finset.mem_insert_self _ _)
    have aB := cs.a B (by rw [e1']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have u1 : insert x A = s := fp_2 (S := S) (by rw [e1']; exact Finset.mem_insert_self _ _) (by
      rw [Finset.card_insert_of_notMem xA]
      have := Finset.card_pos.2 aA
      omega)
    have u2 : insert x B = t := fp_2 (S := S) (by
      rw [e2']
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (by
      rw [Finset.card_insert_of_notMem xB]
      have := Finset.card_pos.2 aB
      omega)
    refine ⟨fun z => n ?_, fun d => ?_⟩
    · show fp S s = fp S t
      rw [z]
    · exact Finset.disjoint_left.1 d (by rw [← u1]; exact Finset.mem_insert_self _ _)
        (by rw [← u2]; exact Finset.mem_insert_self _ _)
  · rintro ⟨n, d⟩
    obtain ⟨x, xs, xt⟩ := Finset.not_disjoint_iff.1 d
    have o : ∀ u : Finset V, u.card = 2 → x ∈ u → ∃ y, y ≠ x ∧ u = {x, y} := by
      intro u h hx
      have a : (u.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx, h]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 a
      refine ⟨y, ?_, ?_⟩
      · have : y ∈ u.erase x := by
          rw [hy]
          exact Finset.mem_singleton_self y
        exact (Finset.mem_erase.1 this).1
      · rw [← Finset.insert_erase hx, hy]
    obtain ⟨y, yx, hy⟩ := o s s2 xs
    obtain ⟨z, zx, hz⟩ := o t t2 xt
    have yz : y ≠ z := fun q => n (by rw [hy, hz, q])
    have m := Hy.mv (S := S) (x := x) (s1 (by rw [hy]; simp)) (t1 (by rw [hz]; simp))
      yx.symm zx.symm yz
    have m' : Mv (fp S s) (fp S t) := by
      rw [hy, hz]
      exact m
    refine ⟨fun q => n ?_, m'⟩
    have q' : fp S s = fp S t := q
    exact fp_2 (S := S) (by rw [q']; exact Finset.mem_insert_self _ _) (by omega)

open Classical in
theorem pc {S : Finset V} (h : ∀ s ∈ S.powersetCard 2, Cf S (S.card - 1) (fp S s))
    (l : 2 ≤ S.card) : Nat.card (Vx S (S.card - 1)) = S.card.choose 2 ∧
    2 * Nat.card (G S (S.card - 1)).edgeSet =
      S.card.choose 2 * (S.card.choose 2 - (S.card - 2).choose 2 - 1) := by
  let f : {s // s ∈ S.powersetCard 2} → Vx S (S.card - 1) := fun s => ⟨_, h s.1 s.2⟩
  have fi : Function.Injective f := by
    intro s t z
    have z' : fp S s.1 = fp S t.1 := congrArg Subtype.val z
    exact Subtype.ext (fp_2 (S := S) (by rw [← z']; exact Finset.mem_insert_self _ _)
      (by rw [(Finset.mem_powersetCard.1 s.2).2]; norm_num))
  have fs : Function.Surjective f := by
    intro P
    obtain ⟨x, hx, y, hy, n, e⟩ := Hy.cl l P.2
    refine ⟨⟨{x, y}, Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair n⟩⟩, Subtype.ext e.symm⟩
    exact Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)
  let e := Equiv.ofBijective f ⟨fi, fs⟩
  have : Fintype (Vx S (S.card - 1)) := Fintype.ofEquiv _ e
  have c1 : Nat.card (Vx S (S.card - 1)) = S.card.choose 2 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  refine ⟨c1, ?_⟩
  rw [ec, Finset.sum_const_nat (m := S.card.choose 2 - (S.card - 2).choose 2 - 1),
    Finset.card_univ, ← Nat.card_eq_fintype_card, c1]
  intro P _
  obtain ⟨s, rfl⟩ := fs P
  obtain ⟨s1, s2⟩ := Finset.mem_powersetCard.1 s.2
  have a1 : (Finset.univ.filter fun Q => (G S (S.card - 1)).Adj (f s) Q).card =
      ((S.powersetCard 2).filter fun t => t ≠ s.1 ∧ ¬Disjoint s.1 t).card := by
    symm
    refine Finset.card_bij (fun t ht => f ⟨t, (Finset.mem_filter.1 ht).1⟩) ?_ ?_ ?_
    · intro t ht
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (fp_a s.2 t1 _ _).2 t2⟩
    · intro t _ t' _ z
      exact congrArg Subtype.val (fi z)
    · intro Q hQ
      obtain ⟨t, rfl⟩ := fs Q
      have a := (fp_a s.2 t.2 _ _).1 (Finset.mem_filter.1 hQ).2
      exact ⟨t.1, Finset.mem_filter.2 ⟨t.2, a⟩, rfl⟩
  have a2 : ((S.powersetCard 2).filter fun t => t ≠ s.1 ∧ ¬Disjoint s.1 t) =
      ((S.powersetCard 2) \ ((S \ s.1).powersetCard 2)).erase s.1 := by
    ext t
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_powersetCard,
      Finset.mem_powersetCard, Finset.subset_sdiff]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨b, a, fun d => c d.1.2.symm⟩
    · rintro ⟨b, a, c⟩
      exact ⟨a, b, fun d => c ⟨⟨a.1, d.symm⟩, a.2⟩⟩
  have a3 : (S \ s.1).powersetCard 2 ⊆ S.powersetCard 2 :=
    Finset.powersetCard_mono Finset.sdiff_subset
  rw [a1, a2, Finset.card_erase_of_mem, Finset.card_sdiff_of_subset a3, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_sdiff_of_subset s1, s2]
  rw [Finset.mem_sdiff]
  refine ⟨s.2, fun d => ?_⟩
  obtain ⟨d1, _⟩ := Finset.mem_powersetCard.1 d
  have d2 := (Finset.subset_sdiff.1 d1).2
  rw [disjoint_self, Finset.bot_eq_empty] at d2
  rw [d2] at s2
  simp at s2

theorem fp_c {S : Finset V} (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → z ≠ x → z ≠ y →
    Disjoint (hu {x, y}) (hu {z})) : ∀ s ∈ S.powersetCard 2, Cf S (S.card - 1) (fp S s) := by
  intro s hs
  obtain ⟨s1, s2⟩ := Finset.mem_powersetCard.1 hs
  obtain ⟨x, y, n, rfl⟩ := Finset.card_eq_two.1 s2
  have hx := s1 (Finset.mem_insert_self _ _)
  have hy := s1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  show Cf S (S.card - 1) (Hy.Pt S x y)
  refine ⟨fun A a => ?_, fun A a B b m => ?_, ?_, Hy.pt_c hx hy n⟩
  · rcases Hy.pt_m.1 a with a | ⟨u, _, _, _, a⟩ <;> rw [a]
    · exact ⟨x, by simp⟩
    · exact ⟨u, by simp⟩
  · rcases Hy.pt_m.1 a with a | ⟨u, hu', ux, uy, a⟩ <;>
      rcases Hy.pt_m.1 b with b | ⟨v, hv, vx, vy, b⟩
    · exact absurd (a.trans b.symm) m
    · rw [a, b]
      exact h x hx y hy v hv n vx vy
    · rw [a, b]
      exact (h x hx y hy u hu' n ux uy).symm
    · rw [a, b]
      unfold hu
      rw [Finset.coe_singleton, Finset.coe_singleton, convexHull_singleton, convexHull_singleton]
      exact Set.disjoint_singleton.2 fun z => m (by rw [a, b, z])
  · ext w
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨A, a, hw⟩
      change w ∈ A at hw
      rcases Hy.pt_m.1 a with a | ⟨u, hu', _, _, a⟩
      · rw [a] at hw
        exact s1 hw
      · rw [a, Finset.mem_singleton] at hw
        rw [hw]
        exact hu'
    · intro hw
      by_cases q : w = x ∨ w = y
      · exact ⟨{x, y}, Hy.pt_m.2 (Or.inl rfl), by simpa using q⟩
      · exact ⟨{w}, Hy.pt_m.2 (Or.inr ⟨w, hw, fun e => q (Or.inl e), fun e => q (Or.inr e), rfl⟩),
          by simp⟩

end

end PG.Ap
