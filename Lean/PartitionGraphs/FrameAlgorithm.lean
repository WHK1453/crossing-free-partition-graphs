import PartitionGraphs.PowerCheck
import PartitionGraphs.SortedWords
import PartitionGraphs.CircuitFilter
import PartitionGraphs.Proposition101
namespace PG.Arith
open Finset Te
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
theorem wordSize (r n : ℕ) : Fintype.card (SmallWord r n) = 3 ^ (n.choose (r+1)) := by
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_bool,familySize]

def goodWord (r q k : ℕ) (w : SmallWord r (r+1+q)) : Prop :=
  screen (expandWord w) ∧ supportFilter (expandWord w) ∧
  matrixFail (indexGraph (matroidPattern (expandWord w)) k) ∧ 0 < testValue w

theorem failure_iff (r q k : ℕ) (a : 1 ≤ k) (b : k ≤ r+1+q) :
    (∃ w, goodWord r q k w) ↔
    ∃ y : Fin q × Fin r → ℝ, Function.Injective (chartPoints y) ∧
      ¬(G (univ.image (chartPoints y)) k).Connected := by
  have e (y : Fin q × Fin r → ℝ) (j : Function.Injective (chartPoints y)) :
      matrixFail (indexGraph (matroidPattern (signs (chartPoints y))) k) ↔
      ¬(G (univ.image (chartPoints y)) k).Connected := by
    have z : (Hm (chartPoints y) (Fin.castAdd q)).det ≠ 0 := by
      rw [frameDet]; exact pow_ne_zero _ (by norm_num)
    obtain ⟨g⟩ := iso k (realizesPattern _ z j)
    obtain ⟨v⟩ := PG.ex (univ.image (chartPoints y)) k a (by
      rw [card_image_of_injective _ j,card_univ,Fintype.card_fin];exact b)
    rw [matrixFail_iff _ ⟨g.symm v⟩,g.connected_iff]
  constructor
  · rintro ⟨w,h,_,t,p⟩
    obtain ⟨y,rfl⟩ := (testValue_iff w).mp p
    rw [expandSigns,screenExact] at h
    rw [expandSigns] at t
    exact ⟨y,h,(e y h).mp t⟩
  · rintro ⟨y,j,h⟩
    refine ⟨smallSigns (chartPoints y),?_⟩
    rw [goodWord,expandSigns,screenExact]
    exact ⟨j,filterSound _,(e y j).mpr h,(testValue_iff _).mpr ⟨y,rfl⟩⟩

theorem firstFull {d n k : ℕ} (pos : 0 < n) (h : Al (d-1) n k) {S : Finset (E d)}
    (s : S.card = n) (bad : ¬(G S k).Connected) : affineSpan ℝ (S : Set (E d)) = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (E d) (E d) (Finset.coe_nonempty.mpr (card_pos.mp (by omega)))]
  by_contra ne
  have z : Module.finrank ℝ (vectorSpan ℝ (S : Set (E d))) ≤ d-1 := by
    have u := lt_of_le_of_ne (vectorSpan ℝ (S : Set (E d))).finrank_le (fun e => ne (Submodule.eq_top_of_finrank_eq e))
    rw [Module.finrank_fin_fun] at u
    omega
  apply bad
  obtain ⟨L, j⟩ := li z
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
    (vectorSpan ℝ (S : Set (E d))).subtype (Submodule.ker_subtype _)
  have hp' : ∀ v ∈ vectorSpan ℝ (S : Set (E d)), L (p v) = 0 → v = 0 := by
    intro v hv e
    have t : p v = ⟨v, hv⟩ := LinearMap.congr_fun hp ⟨v, hv⟩
    rw [t] at e
    have := j (e.trans (map_zero L).symm)
    exact congrArg Subtype.val this
  have w : ∀ A ⊆ S, ∀ x ∈ hu A, x ∈ affineSpan ℝ (S : Set (E d)) := fun A a x hx =>
    convexHull_subset_affineSpan _ (hu_mono a hx)
  have i : ∀ A ⊆ S, ∀ B ⊆ S, ∀ x ∈ hu A, ∀ y ∈ hu B, L.comp p x = L.comp p y → x = y := by
    intro A a B b x hx y hy e
    have t := AffineSubspace.vsub_mem_direction (w A a x hx) (w B b y hy)
    rw [direction_affineSpan] at t
    refine sub_eq_zero.1 (hp' _ t ?_)
    show L.comp p (x - y) = 0
    rw [map_sub, e, sub_self]
  have i' : ∀ x ∈ S, ∀ y ∈ S, L.comp p x = L.comp p y → x = y := fun x hx y hy =>
    i S (Finset.Subset.refl _) S (Finset.Subset.refl _) x (hu_sub hx) y (hu_sub hy)
  obtain ⟨e⟩ := ig (φ := L.comp p) k i' (fun A B a b g => by
    rw [hl, hl]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    rw [i B b A a y hy x hx e] at hy
    exact Set.disjoint_left.1 g hx hy) fun A B _ _ => ba _
  refine e.connected_iff.mpr (h _ ?_)
  rw [Finset.card_image_of_injOn fun x hx y hy e => i' x hx y hy e]
  exact s

def frameRho (n k : ℕ) : WithTop ℕ :=
  ((ranks n k).filter fun r => ∃ w, goodWord r (n-(r+1)) k w).inf fun r => (r : WithTop ℕ)

theorem fixed101 {n k : ℕ} (a : 2 ≤ k) (b : k < n) (d : ℕ) :
    Al d n k ↔ (d : WithTop ℕ) < frameRho n k := by
  rw [frameRho,Finset.lt_inf_iff (show (d : WithTop ℕ) < ⊤ from WithTop.coe_lt_top d)]
  simp only [ranks,mem_filter,mem_Icc]
  constructor
  · rintro h r ⟨⟨l,u⟩,w⟩
    obtain ⟨y,j,z⟩ := (failure_iff r (n-(r+1)) k (by omega) (by omega)).mp w
    by_contra! g
    apply z
    apply t1 (WithTop.coe_le_coe.mp g) h
    rw [card_image_of_injective _ j,card_univ,Fintype.card_fin]
    omega
  · intro h
    rcases t3 a b with all | ⟨r,lo,hi,q⟩
    · exact all d
    · apply (q d).mpr
      apply WithTop.coe_lt_coe.mp
      apply h r
      have f : ¬Al r n k := fun g => (lt_irrefl r) ((q r).mp g)
      unfold Al at f
      push Not at f
      obtain ⟨S,s,bad⟩ := f
      have full := firstFull (by omega : 0 < n) ((q (r-1)).mpr (by omega)) s bad
      obtain ⟨y,j,⟨e⟩⟩ := normalizeChart (q := n-(r+1)) k S (by omega) full
      refine ⟨⟨lo,hi⟩,(failure_iff r (n-(r+1)) k (by omega) (by omega)).mpr ?_⟩
      exact ⟨y,j,fun c => bad (e.connected_iff.mpr c)⟩

theorem fixedBand (d k : ℕ) (a : 2 ≤ k) :
    (∀ n, k < n → n < 3 * 2^(d-2) - 1 → Al d n k) ↔
    (d : WithTop ℕ) < (band d k).inf (fun n => frameRho n k) := by
  rw [Finset.lt_inf_iff (show (d : WithTop ℕ) < ⊤ from WithTop.coe_lt_top d)]
  simp only [band,mem_Ico]
  exact ⟨fun h n t => (fixed101 a t.1 d).mp (h n t.1 t.2),
    fun h n b c => (fixed101 a b d).mpr (h n ⟨b,c⟩)⟩
end
end PG.Arith
