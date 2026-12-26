import PartitionGraphs.Whole
namespace PG
variable {d k : ℕ} {S : Finset (E d)} {P : Finset (Finset (E d))} {p : E d}
theorem p23Full : ∀ d k, 2 ≤ k → k ≤ 3 → Un d k := by
  intro d k a b
  have h : k = 2 ∨ k = 3 := by omega
  rcases h with h | h
  · rw [h]
    exact cn_u (by norm_num) cn2
  · rw [h]
    exact cn_u (by norm_num) cn3
theorem uniqueFull (s : k = S.card) (h : Cf S k P) : P = S.image fun x => {x} := by
  have w : ∀ A ∈ P, A.card = 1 := by
    have pd : ((P : Finset (Finset (E d))) : Set (Finset (E d))).PairwiseDisjoint id := by
      intro A a B b n
      show Disjoint A B
      exact Finset.disjoint_left.2 fun x x1 x2 =>
        n (cf_q h (Finset.mem_coe.1 a) (Finset.mem_coe.1 b) x1 x2)
    have a := Finset.card_biUnion pd
    rw [h.c, ← s, ← h.d, Finset.card_eq_sum_ones] at a
    have b := (Finset.sum_eq_sum_iff_of_le (s := P) (f := fun _ => 1) (g := fun A => (id A).card)
      fun A hA => Finset.card_pos.2 (h.a A hA)).1 a
    exact fun A hA => (b A hA).symm
  ext A
  rw [Finset.mem_image]
  constructor
  · intro hA
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (w A hA)
    exact ⟨x, cf_s h hA (by rw [hx]; exact Finset.mem_singleton_self x), hx.symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨B, hB, y⟩ := cf_x h hx
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (w B hB)
    rw [hz, Finset.mem_singleton] at y
    rw [y, ← hz]
    exact hB


theorem radialFull (a : 2 ≤ k) (b : k ≤ S.card) (g : Gn S p) (u : Uf d k) :
    (Gp S k p).Connected := by
  rcases b.eq_or_lt with e|l
  · obtain ⟨Q,q,r,_⟩ := psc d S S p g (Rc.gns (by omega) g) (Finset.Subset.refl _)
      (Finset.card_pos.1 (by omega))
    rw [← e] at q
    have : Nonempty {P : Vx S k | Rd p P.1} := ⟨⟨⟨Q,q⟩,r⟩⟩
    refine ⟨fun x y => ?_⟩
    have z : x = y := Subtype.ext (Subtype.ext ((uniqueFull e x.val.property).trans
      (uniqueFull e y.val.property).symm))
    subst y
    exact .rfl
  · exact u S p l g

theorem radialEdge (a : 2 ≤ k) (b : k < S.card) (g : Gn S p) (u : (Gp S k p).Connected) :
    ∃ x y, (Gp S k p).Adj x y := by
  obtain ⟨X⟩ := u.nonempty
  let P := X.val.val
  have h : Cf S k P := X.val.property
  obtain ⟨A,hA,m⟩ : ∃ A ∈ P, 1 < A.card := by
    by_contra! n
    have z := Finset.card_biUnion_le (s := P) (t := id)
    rw [h.c] at z
    have z' := z.trans (Finset.sum_le_sum (g := fun _ => 1) n)
    simp [h.d] at z'
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.1 m
  have s : ({x,y} : Finset (E d)) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.1 hz with r|r
    · exact r.symm ▸ cf_s h hA hx
    · exact (Finset.mem_singleton.1 r).symm ▸ cf_s h hA hy
  obtain ⟨T,t1,t2,t3⟩ := Finset.exists_subsuperset_card_eq (n := k) s
    (by rw [Finset.card_pair ne]; exact a) b.le
  obtain ⟨Q,q,r,v⟩ := psc d S T p g (Rc.gns (by omega) g) t2 ⟨x,t1 (by simp)⟩
  rw [t3] at q
  let Y : {P : Vx S k | Rd p P.1} := ⟨⟨Q,q⟩,r⟩
  have n : X ≠ Y := by
    intro e
    have f : P = Q := congrArg (fun Z => Z.val.val) e
    rw [f] at hA
    exact ne (v _ hA x (t1 (by simp)) y (t1 (by simp)) hx hy)
  by_contra! z
  exact nc (H := Gp S k p) (P := X) (fun w => z X w) n u

theorem w84Full (S : Finset (E 2)) (p : E 2) (a : 2 ≤ k) (b : k ≤ S.card) (g : Gn S p) :
    (Gp S k p).Connected ∧ (k < S.card → ∃ x y, (Gp S k p).Adj x y) :=
  ⟨Pl.cn8 S p k a b g,fun h => radialEdge a h g (Pl.cn8 S p k a b g)⟩

theorem w85Full (S : Finset (E 3)) (p : E 3) (a : 2 ≤ k) (b : k ≤ S.card) (g : Gn S p) :
    (Gp S k p).Connected := radialFull a b g (w85 k a)

end PG
