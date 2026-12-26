import PartitionGraphs.CircuitFilter
import PartitionGraphs.SortedWords
namespace PG.Arith
open Finset Te
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n r : ℕ}
def extendsAt (w : Word r n) (T : Block n) (a : Fin n) (I : Row r n) :=
  w I ≠ none ∧ (∀ j, I j ≠ a) ∧ ∀ x ∈ T.erase a, ∃ j, I j = x

def firstOf (T : Block n) (a : Fin n) := a ∈ T ∧ ∀ y ∈ T, a ≤ y

def chosen (w : Word r n) (T : Block n) (a : Fin n) (I : Row r n) :=
  ∃ h : ∃ J, extendsAt w T a J, h.choose = I

theorem chosen_unique {w : Word r n} {T a I J} (u : chosen w T a I)
    (v : chosen w T a J) : I = J := by
  obtain ⟨h,rfl⟩ := u
  obtain ⟨g,rfl⟩ := v
  rfl

theorem chosen_ext {w : Word r n} {T a I} (u : chosen w T a I) : extendsAt w T a I := by
  obtain ⟨h,rfl⟩ := u
  exact h.choose_spec

theorem choose_ext {w : Word r n} {T a} (t : minimalSupport w T) (h : a ∈ T) :
    ∃ I, chosen w T a I := by
  obtain ⟨I,b,e⟩ := t.2 a h
  have u (i) : I i ≠ a := by
    intro g
    apply t.1
    refine ⟨I,b,fun y hy => ?_⟩
    by_cases p : y = a
    · exact ⟨i,g.trans p.symm⟩
    exact e _ (mem_erase.mpr ⟨p,hy⟩)
  have ex : ∃ J, extendsAt w T a J := ⟨I,b,u,e⟩
  exact ⟨ex.choose,ex,rfl⟩

theorem allExtensions (x : Fin n → E r) {T a I} (t : minimalSupport (signs x) T)
    (h : a ∈ T) (ext : extendsAt (signs x) T a I) :
    (∀ j, signs x (Function.update I j a) ≠ none ↔ I j ∈ T) ∧
    ∃ i, signs x (Function.update I i a) = signs x I := by
  obtain ⟨b,u,e⟩ := ext
  have d : (Hm x I).det ≠ 0 := (active _).mp b
  obtain ⟨i,y⟩ := exchangeSign x I a d
  refine ⟨?_,i,(sameDir d).mpr y⟩
  intro j
  constructor
  · intro g
    by_contra no
    apply t.1
    refine ⟨_,g,fun v hv => ?_⟩
    by_cases p : v = a
    · exact ⟨j,by rw [Function.update_self,p]⟩
    obtain ⟨k,f⟩ := e v (mem_erase.mpr ⟨p,hv⟩)
    exact ⟨k,by rw [Function.update_of_ne (show k ≠ j from fun eq => no (by rw [← eq,f];exact hv)),f]⟩
  · intro g
    obtain ⟨K,c,m⟩ := t.2 (I j) g
    have nz : (Hm x K).det ≠ 0 := (active _).mp c
    have li := (Te.dl (I := K) (X := hm x)).mp nz
    have inj : Function.Injective I := fun a b w =>
      ((Te.dl (I := I) (X := hm x)).mp d).injective (by rw [w])
    have bad (k) (n : I k ∉ T) : (Hm x (Function.update I k a)).det = 0 := by
      by_contra v
      apply t.1
      refine ⟨_,(active _).mpr v,fun b hb => ?_⟩
      by_cases p : b = a
      · exact ⟨k,by rw [Function.update_self,p]⟩
      obtain ⟨l,f⟩ := e b (mem_erase.mpr ⟨p,hb⟩)
      exact ⟨l,by rw [Function.update_of_ne (show l ≠ k from fun eq => n (by rw [← eq,f];exact hb)),f]⟩
    let B := Module.Basis.mk li (li.span_eq_top_of_card_eq_finrank (by simp)).ge
    obtain ⟨k,rk⟩ := m a (mem_erase.mpr ⟨(u j).symm,h⟩)
    let F : E (r+1) →ₗ[ℝ] ℝ := B.constr ℝ (fun t => if t = k then 1 else 0)
    have ev (l) : F (hm x (K l)) = if l = k then 1 else 0 := by
      have z : B l = hm x (K l) := Module.Basis.mk_apply _ _ _
      rw [← z];exact B.constr_basis _ _ _
    have one : F (hm x a) = 1 := by rw [← rk,ev,ite_eq_left rfl]
    intro z
    have v : (Hm x (Function.update I j a)).det = 0 := of_not_not fun q => (active _).mpr q z
    have r := congrArg F (cr (hm x) I a)
    rw [map_smul,one,smul_eq_mul,mul_one,map_sum] at r
    apply d
    refine r.trans (sum_eq_zero fun l _ => ?_)
    rw [map_smul,smul_eq_mul]
    change (Hm x (Function.update I l a)).det * _ = _
    by_cases q : l = j
    · rw [q,v,zero_mul]
    by_cases o : I l ∈ T
    · obtain ⟨t,p⟩ := m _ (mem_erase.mpr ⟨fun r => q (inj r),o⟩)
      have ne : t ≠ k := fun w => u l (p.symm.trans (w ▸ rk))
      rw [← p,ev,ite_eq_right ne,mul_zero]
    rw [bad l o,zero_mul]

def cofactorCheck (w : Word r n) :=
  ∀ T, minimalSupport w T → ∀ a, firstOf T a →
    ∃ I, chosen w T a I ∧ (∀ j, I j ∈ T → w (Function.update I j a) ≠ none) ∧
      ∃ i, I i ∈ T ∧ w (Function.update I i a) = w I

theorem cofactorSound (x : Fin n → E r) : cofactorCheck (signs x) := by
  intro T t a h
  obtain ⟨I,v⟩ := choose_ext t h.1
  have u := chosen_ext v
  obtain ⟨g,i,k⟩ := allExtensions x t h.1 u
  exact ⟨I,v,fun j => (g j).mpr,i,(g i).mp (k ▸ u.1),k⟩

def circuitBlocks (w : Word r n) (A B : Block n) :=
  ∃ T, minimalSupport w T ∧ ∃ a, firstOf T a ∧ a ∈ A ∧
    ∃ I, chosen w T a I ∧ ∀ i, I i ∈ T →
      (w (Function.update I i a) = w I → I i ∈ B) ∧
      (w (Function.update I i a) ≠ none → w (Function.update I i a) ≠ w I → I i ∈ A)

theorem circuit_sub {w : Word r n} {A B : Block n} (h : circuitBlocks w A B) : blocks w A B := by
  obtain ⟨T,t,a,ha,b,I,qI,u⟩ := h
  obtain ⟨d,_,k⟩ := chosen_ext qI
  refine ⟨I,d,a,b,fun i => ?_⟩
  have l (g : w (Function.update I i a) ≠ none) : I i ∈ T := by
    by_contra no
    apply t.1
    refine ⟨_,g,fun v hv => ?_⟩
    by_cases p : v = a
    · exact ⟨i,by rw [Function.update_self,p]⟩
    obtain ⟨j,f⟩ := k v (mem_erase.mpr ⟨p,hv⟩)
    exact ⟨j,by rw [Function.update_of_ne (show j ≠ i from fun eq => no (by rw [← eq,f];exact hv)),f]⟩
  exact ⟨fun e => (u i (l (e ▸ d))).1 e,fun e => (u i (l e)).2 e⟩

theorem circuitDep (x : Fin n → E r) {J : Row r n} (z : (Hm x J).det ≠ 0)
    (A B : Block n) (d : Dd x A B) :
    circuitBlocks (signs x) A B ∨ circuitBlocks (signs x) B A := by
  obtain ⟨c,nz,s0,h⟩ := d
  let X := hm x
  obtain ⟨c1,d1,c1X,a0,ha0,r0⟩ := mi X _ c rfl nz h
  let U := univ.filter fun i => c1 i ≠ 0
  have mU (i) : i ∈ U ↔ c1 i ≠ 0 := by simp [U]
  have mn : minimalSupport (signs x) U := by
    constructor
    · rintro ⟨I,b,f⟩
      have j : (Hm x I).det ≠ 0 := (active _).mp b
      have gl := (Te.dl (X := X) (I := I)).mp j
      have ij : Function.Injective I := fun p q e => gl.injective (congrArg X e)
      have sr := Fintype.sum_of_injective I ij (fun i => c1 (I i) • X (I i)) (fun i => c1 i • X i)
        (fun i hi => by rw [show c1 i = 0 from of_not_not fun ne => hi (f i ((mU i).mpr ne)),zero_smul]) (fun _ => rfl)
      obtain ⟨i,e⟩ := f a0 ((mU a0).mpr ha0)
      exact ha0 (e ▸ (Fintype.linearIndependent_iff.mp gl _ (sr.trans c1X) i))
    intro a ma
    have ha := (mU a).mp ma
    have r (e : Fin n → ℝ) (he : ∀ i, c1 i = 0 ∨ i = a → e i = 0)
        (es : ∑ i, e i • X i = 0) : e = 0 := by
      have v := r0 (fun i => c1 a0 * e i - e a0 * c1 i) (by
        rintro i (u|rfl)
        · rw [he i (.inl u),u];ring
        · ring) (by
          simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum,es,c1X,smul_zero,sub_zero])
      have b := congrFun v a
      simp only [he a (.inr rfl),mul_zero,zero_sub,Pi.zero_apply,neg_eq_zero,mul_eq_zero] at b
      have g := b.resolve_right ha
      funext i
      have u := congrFun v i
      simpa [g,ha0] using u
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
    obtain ⟨I, i1, i2⟩ := bx (X := X) (J := J) z li
    refine ⟨I,(active _).mpr i1,fun y hy => i2 ?_⟩
    exact (mT y).mpr ⟨(mU y).mp (mem_erase.mp hy).2,(mem_erase.mp hy).1⟩
  let a := U.min' ⟨a0,(mU _).mpr ha0⟩
  have fa : firstOf U a := ⟨min'_mem _ _,fun i hi => min'_le _ _ hi⟩
  have ha := (mU _).mp fa.1
  obtain ⟨I,extI⟩ := choose_ext mn fa.1
  obtain ⟨i0,aI0,k0⟩ := chosen_ext extI
  have i1 : (Md X I).det ≠ 0 := (active _).mp i0
  have i2 (i) (hi : c1 i ≠ 0 ∧ i ≠ a) : i ∈ Set.range I :=
    k0 i (mem_erase.mpr ⟨hi.2,(mU i).mpr hi.1⟩)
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
    exact hi (i2 i ⟨z,q⟩)
  have lz := Fintype.linearIndependent_iff.1 gl
  have aI : ∀ i, I i ≠ a := by
    intro p e
    have u := sr c1 fun i hi => nr i hi fun q => hi ⟨p, by rw [e, q]⟩
    rw [c1X] at u
    have v := lz (fun i => c1 (I i)) u.symm p
    exact ha (by rw [← e]; exact v)
  let D := (Md X I).det
  let s : Fin (r+1) → ℝ := fun i => (Md X (Function.update I i a)).det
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

  have b : (Hm x I).det ≠ 0 := i1
  let w := c1
  have v := d1
  have t := rl
  have u := ha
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
    refine ⟨U,mn,a,fa,(s0 a).2 ((v a).2 e),I,extI,fun i _ => ⟨fun h => ?_,fun g k => ?_⟩⟩
    · have j := mul_neg_of_neg_of_pos e ((sameDir b).mp h)
      rw [aux] at j
      exact (s0 _).1 ((v _).1 (pos_of_mul_neg_right j q.le))
    · have j := mul_pos_of_neg_of_neg e (f i g k)
      rw [aux] at j
      exact (s0 _).2 ((v _).2 (neg_of_mul_pos_right j q.le))
  · left
    refine ⟨U,mn,a,fa,(s0 a).1 ((v a).1 e),I,extI,fun i _ => ⟨fun h => ?_,fun g k => ?_⟩⟩
    · have j := mul_pos e ((sameDir b).mp h)
      rw [aux] at j
      exact (s0 _).2 ((v _).2 (neg_of_mul_pos_right j q.le))
    · have j := mul_neg_of_pos_of_neg e (f i g k)
      rw [aux] at j
      exact (s0 _).1 ((v _).1 (pos_of_mul_neg_right j q.le))

def circuitPattern (w : Word r n) : Pattern n := fun A B =>
  decide (Disjoint A B ∧ ¬ circuitBlocks w A B ∧ ¬ circuitBlocks w B A)

theorem circuitRealizes (x : Fin n → E r) {J : Row r n} (z : (Hm x J).det ≠ 0)
    (j : Function.Injective x) : represents (circuitPattern (signs x)) x := by
  refine ⟨j,fun A B => ?_⟩
  rw [circuitPattern,decide_eq_true_eq]
  constructor
  · rintro ⟨d,f,g⟩
    by_contra h
    exact (circuitDep x z A B (d2 j d h)).elim f g
  · intro h
    exact ⟨disjoint_left.mpr fun i a b => Set.disjoint_left.mp h
      (hu_sub (mem_image_of_mem x a)) (hu_sub (mem_image_of_mem x b)),
      fun u => blocked (circuit_sub u) h, fun u => blocked (circuit_sub u) (Disjoint.symm h)⟩
end
end PG.Arith
