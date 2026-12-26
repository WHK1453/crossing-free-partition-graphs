import PartitionGraphs.ContactFamily
namespace PG.Contact
open Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000

def mass : X →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2 + x 3
  map_add' x y := by simp; ring
  map_smul' r x := by simp;ring

theorem lin (t : ℝ) (i j : I) (x y : X) (a : ℝ) :
    L t i j (x + a • y) = L t i j x + a * L t i j y := by
  fin_cases i <;> fin_cases j <;> norm_num [L,F,D] <;> ring

def form (t : ℝ) (i j : I) : X →ₗ[ℝ] ℝ where
  toFun := L t i j
  map_add' x y := by simpa using lin t i j x y 1
  map_smul' r x := by
    have h : L t i j 0 = 0 := by
      have e := lin t i j 0 0 1
      simp only [smul_zero,add_zero,one_mul] at e
      linarith
    simpa [h] using lin t i j 0 x r

theorem indep {a b c d : X} (k : crossing a b c d) :
    LinearIndependent ℝ ![a-b,c-d] := by
  obtain ⟨i,j,h⟩ := k.2
  rw [Fintype.linearIndependent_iff]
  intro r e
  rw [Fin.sum_univ_two] at e
  change r 0 • (a-b) + r 1 • (c-d) = 0 at e
  have u := congrFun e i
  have v := congrFun e j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Pi.zero_apply] at u v
  intro l
  apply (mul_eq_zero.mp (show r l * ((a i-b i)*(c j-d j)-(a j-b j)*(c i-d i)) = 0 from ?_)).resolve_right (sub_ne_zero.mpr h)
  fin_cases l
  · change r 0 * _ = _
    linear_combination (c j-d j)*u - (c i-d i)*v
  · change r 1 * _ = _
    linear_combination (a i-b i)*v - (a j-b j)*u

theorem spanPlane {f : X →ₗ[ℝ] ℝ} {a b c d x y : X} (k : crossing a b c d)
    (ha : mass a = 1) (hb : mass b = 1) (hc : mass c = 1) (hd : mass d = 1)
    (fa : f a = 0) (fb : f b = 0) (fc : f c = 0) (fd : f d = 0)
    (hx : mass x = 1) (hy : mass y = 1) (n : f x ≠ f y) :
    ∀ z, mass z = 0 → f z = 0 → ∃ s t : ℝ, z = s • (a-b) + t • (c-d) := by
  let B : Fin 4 → X := ![a-b,c-d,x-y,a]
  have aux (r : Fin 4 → ℝ) (z : X) (m : mass z = 0) (g : f z = 0)
      (e : ∑ i, r i • B i = z) : r 2 = 0 ∧ r 3 = 0 ∧ r 0 • (a-b) + r 1 • (c-d) = z := by
    rw [Fin.sum_univ_four] at e
    change r 0 • (a-b) + r 1 • (c-d) + r 2 • (x-y) + r 3 • a = z at e
    have u := congrArg mass e
    have v := congrArg f e
    simp [ha,hb,hc,hd,hx,hy,m] at u
    simp [fa,fb,fc,fd,g,sub_ne_zero.mpr n] at v
    exact ⟨v,u,by simpa [v,u] using e⟩
  have i : LinearIndependent ℝ B := by
    rw [Fintype.linearIndependent_iff]
    intro r e
    obtain ⟨p,q,g⟩ := aux r _ (map_zero _) (map_zero _) e
    have h := Fintype.linearIndependent_iff.mp (indep k) ![r 0,r 1] (by rw [Fin.sum_univ_two];exact g)
    intro l
    fin_cases l
    · exact h 0
    · exact h 1
    · exact p
    · exact q
  intro z m g
  have b' : z ∈ Submodule.span ℝ (Set.range B) := by
    rw [i.span_eq_top_of_card_eq_finrank (by simp)];trivial
  obtain ⟨r,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp b'
  exact ⟨_,_,(aux r z m g e).2.2.symm⟩

def joint (t : ℝ) (i j : I) (a b c d : X) :=
  (∃ x y, H x ∧ H y ∧ L t i j x ≠ L t i j y) ∧
  tip t i j a ∧ tip t i j b ∧ tip t j i c ∧ tip t j i d ∧
  crossing a b c d ∧ LinearIndependent ℝ ![a-b,c-d] ∧
  ∀ z, mass z = 0 → L t i j z = 0 → ∃ s u : ℝ, z = s • (a-b) + u • (c-d)

theorem complete {t : ℝ} {i j} {a b c d : X}
    (n : ∃ x y, H x ∧ H y ∧ L t i j x ≠ L t i j y)
    (u : tip t i j a) (v : tip t i j b) (p : tip t j i c) (q : tip t j i d)
    (e : crossing a b c d) : joint t i j a b c d := by
  refine ⟨n,u,v,p,q,e,indep e,?_⟩
  obtain ⟨x,y,h,k,l⟩ := n
  exact spanPlane (f := form t i j) e u.1 v.1 p.1 q.1 u.2.1 v.2.1
    (by change L t i j c = 0; rw [anti,p.2.1,neg_zero])
    (by change L t i j d = 0; rw [anti,q.2.1,neg_zero]) (x := x) (y := y) h k l

theorem swap {t : ℝ} {i j} {a b c d : X} (z : joint t i j a b c d) :
    joint t j i c d a b := by
  obtain ⟨⟨x,y,h,k,l⟩,u,v,p,q,⟨⟨m,n,r,s,o,g,e⟩,i',j',w⟩,_⟩ := z
  refine complete ⟨x,y,h,k,?_⟩ p q u v ⟨⟨n,m,o,g,r,s,fun i => (e i).symm⟩,i',j',?_⟩
  · rw [anti,anti t j i y]; exact fun e => l (neg_injective e)
  · rw [mul_comm,mul_comm (c j'-d j')];exact w.symm

def Family (t : ℝ) := ∃ E : I → I → X × X, ∀ i j, i ≠ j →
  joint t i j (E i j).1 (E i j).2 (E j i).1 (E j i).2

theorem family {t : ℝ} (h : 0 < t) (s : t < 1/100000) : Family t := by
  have q (i j : I) : ∃ a b c d, i < j → joint t i j a b c d := by
    by_cases r : i < j
    · obtain ⟨n,a,b,c,d,u,v,p,q,e⟩ := lemma62 h s i j r
      exact ⟨_,_,_,_,fun _ => complete n u v p q e⟩
    exact ⟨0,0,0,0,fun z => (r z).elim⟩
  choose a b c d f using q
  refine ⟨fun i j => if i < j then (a i j,b i j) else (c j i,d j i),?_⟩
  intro i j n
  rcases lt_or_gt_of_ne n with u|u
  · simpa only [u,u.not_gt,ite_true,ite_false] using f i j u
  · simpa only [u,u.not_gt,ite_true,ite_false] using swap (f j i u)

theorem lemma62_full : ∀ᶠ t in 𝓝[>] (0:ℝ), Family t := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100000))] with t h s
  exact family h s
end
end PG.Contact
