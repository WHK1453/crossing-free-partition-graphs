import PartitionGraphs.Screen
import PartitionGraphs.GraphDecision
namespace PG.Arith
open Te Finset
noncomputable section
variable {n m r : ℕ}
theorem fundamental {X : Fin n → E m} {J : Fin m → Fin n}
    (j : (Md X J).det ≠ 0) {c : Fin n → ℝ} (c0 : c ≠ 0) (cX : ∑ i, c i • X i = 0) :
    ∃ (I : Fin m → Fin n) (a : Fin n) (w : Fin n → ℝ), (Md X I).det ≠ 0 ∧
    w a ≠ 0 ∧ Dm w c ∧ ∀ i, w a * (Md X (Function.update I i a)).det +
      (Md X I).det * w (I i) = 0 := by
  obtain ⟨c1, d1, c1X, a, ha, r⟩ := mi X _ c rfl c0 cX
  let T : Finset (Fin n) := Finset.univ.filter fun i => c1 i ≠ 0 ∧ i ≠ a
  have mT : ∀ i, i ∈ T ↔ c1 i ≠ 0 ∧ i ≠ a := fun i => by simp [T]
  have li : LinearIndepOn ℝ X (T : Set (Fin n)) := by
    rw [linearIndepOn_finset_iff]
    intro g hg i hi
    have u := r (fun i => if i ∈ T then g i else 0) (fun i hi => by
      refine ite_eq_right fun q => ?_
      rcases hi with p | p
      · exact ((mT i).1 q).1 p
      · exact ((mT i).1 q).2 p) (by
      rw [← hg, ← Finset.sum_subset (Finset.subset_univ T)]
      · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
      · intro i _ hi
        rw [ite_eq_right hi, zero_smul])
    have v : (if i ∈ T then g i else 0) = 0 := congrFun u i
    rwa [ite_eq_left hi] at v
  obtain ⟨I, i1, i2⟩ := bx j li
  have gl := Te.dl.1 i1
  have ij : Function.Injective I := fun p q e => gl.injective (by
    show X (I p) = X (I q)
    rw [e])
  have sr : ∀ f : Fin n → ℝ, (∀ i, i ∉ Set.range I → f i = 0) →
      ∑ i, f i • X i = ∑ i, f (I i) • X (I i) := fun f hf =>
    (Fintype.sum_of_injective I ij (fun i => f (I i) • X (I i)) (fun i => f i • X i)
      (fun i hi => by rw [hf i hi, zero_smul]) fun _ => rfl).symm
  have nr : ∀ i, i ∉ Set.range I → i ≠ a → c1 i = 0 := by
    intro i hi q
    by_contra z
    exact hi (i2 (Finset.mem_coe.2 ((mT i).2 ⟨z, q⟩)))
  have lz := Fintype.linearIndependent_iff.1 gl
  have aI : ∀ i, I i ≠ a := by
    intro p e
    have u := sr c1 fun i hi => nr i hi fun q => hi ⟨p, by rw [e, q]⟩
    rw [c1X] at u
    have v := lz (fun i => c1 (I i)) u.symm p
    exact ha (by rw [← e]; exact v)
  let D := (Md X I).det
  let s : Fin m → ℝ := fun i => (Md X (Function.update I i a)).det
  have hD : D ≠ 0 := i1
  have rl : ∀ i, c1 a * s i + D * c1 (I i) = 0 := by
    apply lz
    have u := sr (fun i => if i = a then 0 else c1 i) fun i hi => by
      by_cases q : i = a
      · exact ite_eq_left q
      · rw [ite_eq_right q]
        exact nr i hi q
    have v : ∑ i, (if i = a then 0 else c1 i) • X i = -(c1 a • X a) := by
      have w : ∀ i, (if i = a then (0 : ℝ) else c1 i) • X i =
          c1 i • X i - if i = a then c1 a • X a else 0 := by
        intro i
        split_ifs with q
        · rw [q, zero_smul, sub_self]
        · rw [sub_zero]
      rw [Finset.sum_congr rfl fun i _ => w i, Finset.sum_sub_distrib, c1X, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ a), zero_sub]
    have v' : ∑ i, (if I i = a then 0 else c1 (I i)) • X (I i) = ∑ i, c1 (I i) • X (I i) :=
      Finset.sum_congr rfl fun i _ => by rw [ite_eq_right (aI i)]
    have x := cr X I a
    have y : ∑ i, (c1 a * s i + D * c1 (I i)) • X (I i) =
        c1 a • ∑ i, s i • X (I i) + D • ∑ i, c1 (I i) • X (I i) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by module
    rw [y, ← x, ← v', ← u, v]
    module
  exact ⟨I,a,c1,i1,ha,d1,rl⟩

def blocks (w : Word r n) (A B : Block n) : Prop :=
  ∃ I : Row r n, w I ≠ none ∧ ∃ a ∈ A, ∀ i,
    (w (Function.update I i a) = w I → I i ∈ B) ∧
    (w (Function.update I i a) ≠ none → w (Function.update I i a) ≠ w I → I i ∈ A)

instance blocksDec (w : Word r n) (A B : Block n) : Decidable (blocks w A B) := by
  unfold blocks;infer_instance

theorem sameDir {x y : ℝ} (u : x ≠ 0) : dir y = dir x ↔ 0 < x*y := by
  rw [mul_pos_iff]
  unfold dir
  rcases lt_or_gt_of_ne u with h|h <;> rcases lt_trichotomy y 0 with v|v|v <;>
    split_ifs <;> simp_all <;> grind

theorem fromDep (x : Fin n → E r) {J : Row r n} (z : (Hm x J).det ≠ 0)
    (A B : Block n) (d : Dd x A B) : blocks (signs x) A B ∨ blocks (signs x) B A := by
  obtain ⟨c,n,s,h⟩ := d
  obtain ⟨I,a,w,b,u,v,t⟩ := fundamental (X := hm x) (J := J) z n h
  change (Hm x I).det ≠ 0 at b
  have aux (i) : w a * ((Hm x I).det * (Hm x (Function.update I i a)).det) =
      - ((Hm x I).det ^ 2) * w (I i) := by
    have g : w a * (Hm x (Function.update I i a)).det + (Hm x I).det * w (I i) = 0 := t i
    linear_combination (Hm x I).det * g
  have q := neg_neg_of_pos (sq_pos_of_ne_zero b)
  have f (i) (g : signs x (Function.update I i a) ≠ none)
      (k : signs x (Function.update I i a) ≠ signs x I) :
      (Hm x I).det * (Hm x (Function.update I i a)).det < 0 :=
    lt_of_le_of_ne (not_lt.mp (fun h => k ((sameDir b).mpr h)))
      (mul_ne_zero b ((active _).mp g))
  rcases lt_or_gt_of_ne u with e|e
  · right
    refine ⟨I,(active _).mpr b,a,(s a).2 ((v a).2 e),fun i => ⟨fun h => ?_,fun g k => ?_⟩⟩
    · have j := mul_neg_of_neg_of_pos e ((sameDir b).mp h)
      rw [aux] at j
      exact (s _).1 ((v _).1 (pos_of_mul_neg_right j q.le))
    · have j := mul_pos_of_neg_of_neg e (f i g k)
      rw [aux] at j
      exact (s _).2 ((v _).2 (neg_of_mul_pos_right j q.le))
  · left
    refine ⟨I,(active _).mpr b,a,(s a).1 ((v a).1 e),fun i => ⟨fun h => ?_,fun g k => ?_⟩⟩
    · have j := mul_pos e ((sameDir b).mp h)
      rw [aux] at j
      exact (s _).2 ((v _).2 (neg_of_mul_pos_right j q.le))
    · have j := mul_neg_of_pos_of_neg e (f i g k)
      rw [aux] at j
      exact (s _).1 ((v _).1 (pos_of_mul_neg_right j q.le))

theorem blocked {x : Fin n → E r} {A B : Block n} (u : blocks (signs x) A B) :
    ¬ apart x A B := by
  intro h
  obtain ⟨f,c,p,q⟩ := hb h
  obtain ⟨I,b,a,v,w⟩ := u
  let T : E (r+1) →ₗ[ℝ] ℝ :=
    f.comp (LinearMap.pi fun j : Fin r => LinearMap.proj j.castSucc) -
      c • LinearMap.proj (Fin.last r)
  have t (i) : T (hm x i) = f (x i) - c := by
    have e : (fun j : Fin r => hm x i j.castSucc) = x i := by ext j;simp [hm]
    change f (fun j : Fin r => hm x i j.castSucc) - c * hm x i (Fin.last r) = _
    rw [e];simp [hm]
  have y := congrArg T (cr (hm x) I a)
  simp only [map_smul,map_sum,t,smul_eq_mul] at y
  let D := (Hm x I).det
  let s (i) := (Hm x (Function.update I i a)).det
  have nz : D ≠ 0 := (active _).mp b
  have e : D * (f (x a) - c) = ∑ i, s i * (f (x (I i)) - c) := y
  have g : 0 ≤ ∑ i, D * (s i * (f (x (I i)) - c)) := by
    apply sum_nonneg
    intro i _
    rw [← mul_assoc]
    rcases lt_trichotomy (D*s i) 0 with l|l|l
    · have m := (w i).2 ((active _).mpr (right_ne_zero_of_mul l.ne))
        (fun k => l.not_gt ((sameDir nz).mp k))
      exact mul_nonneg_of_nonpos_of_nonpos l.le (sub_nonpos.mpr (p _ (mem_image_of_mem x m)).le)
    · rw [l,zero_mul]
    · have m := (w i).1 ((sameDir nz).mpr l)
      exact mul_nonneg l.le (sub_nonneg.mpr (q _ (mem_image_of_mem x m)).le)
  rw [← mul_sum,← e,← mul_assoc] at g
  exact g.not_gt (mul_neg_of_pos_of_neg (mul_self_pos.mpr nz)
    (sub_neg.mpr (p _ (mem_image_of_mem x v))))

def matroidPattern (w : Word r n) : Pattern n := fun A B =>
  decide (Disjoint A B ∧ ¬ blocks w A B ∧ ¬ blocks w B A)

theorem realizesPattern (x : Fin n → E r) {J : Row r n} (z : (Hm x J).det ≠ 0)
    (j : Function.Injective x) : represents (matroidPattern (signs x)) x := by
  refine ⟨j,fun A B => ?_⟩
  rw [matroidPattern,decide_eq_true_eq]
  constructor
  · rintro ⟨d,f,g⟩
    by_contra h
    exact (fromDep x z A B (d2 j d h)).elim f g
  · intro h
    exact ⟨disjoint_left.mpr fun i a b => Set.disjoint_left.mp h
      (hu_sub (mem_image_of_mem x a)) (hu_sub (mem_image_of_mem x b)),
      fun u => blocked u h, fun u => blocked u (Disjoint.symm h)⟩
end
end PG.Arith
