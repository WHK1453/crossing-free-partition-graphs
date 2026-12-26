import PartitionGraphs.PerturbFour
namespace PG.Fa
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V W : Type} [DecidableEq V] [AddCommGroup W] [Module ℝ W]
variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {L : Fin 4 → Fin 4 → W} {c : V → Fin 4}
  {i j k l : Fin 4} {p q r s A B C H : ℝ}

theorem few5 (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H) (hp : 0 < p)
    (hs : s < 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (low : ¬ Hy.Nn p q r s) :
    Gl e S (S.card - 4 + (S.card - 4 + (S.card - 4))) c := by
  rcases lt_or_gt_of_ne q0 with hq | hq
  · rcases lt_or_gt_of_ne r0 with hr | hr
    · refine (op (f := 1) (p := p) (q := -q) (r := -r) (s := -s) h1 h t.d zero_le_one hp
        (by linarith) (by linarith) (by linarith) ?_).w (by omega)
      rw [t.x]
      module
    · exact w3 h1 h t hp hq.le hr hs.le
  · rcases lt_or_gt_of_ne r0 with hr | hr
    · exact (w1 h1 h t hp hq hr hs).w (by omega)
    · exact (low (Or.inr (Or.inl ⟨hp,hq,hr⟩))).elim

theorem few6 (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H) (p0 : p ≠ 0)
    (q0 : q ≠ 0) (r0 : r ≠ 0) (s0 : s ≠ 0) (low : ¬ Hy.Nn p q r s) :
    Gl e S (S.card - 4 + (S.card - 4 + (S.card - 4))) c := by
  have n : ¬(0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s) := by unfold Hy.Nn at low; tauto
  have n' : ¬(p < 0 ∧ q < 0 ∧ r < 0 ∧ s < 0) := by
    rintro ⟨a,b,c,d⟩
    exact low (Or.inl ⟨a.not_gt,b.not_gt,c.not_gt,d.not_gt⟩)
  have a := h.a
  rcases lt_or_gt_of_ne p0 with hp | hp
  · rcases lt_or_gt_of_ne s0 with hs | hs
    · rcases lt_or_gt_of_ne q0 with hq | hq
      · rcases lt_or_gt_of_ne r0 with hr | hr
        · exact absurd ⟨hp, hq, hr, hs⟩ n'
        · exact few5 h1 h (t.v a) hr hq s0 p0 (by clear * - low; unfold Hy.Nn at low ⊢; grind only)
      · rcases lt_or_gt_of_ne r0 with hr | hr
        · exact few5 h1 h (t.u a) hq hr p0 s0 (by clear * - low; unfold Hy.Nn at low ⊢; grind only)
        · exact (w2 h1 h (t.u a) hq hp hs hr).w (by omega)
    · exact few5 h1 h ((t.u a).v a) hs hp r0 q0 (by clear * - low; unfold Hy.Nn at low ⊢; grind only)
  · rcases lt_or_gt_of_ne s0 with hs | hs
    · exact few5 h1 h t hp hs q0 r0 (by clear * - low; unfold Hy.Nn at low ⊢; grind only)
    · rcases lt_or_gt_of_ne q0 with hq | hq
      · rcases lt_or_gt_of_ne r0 with hr | hr
        · exact (w2 h1 h t hp hq hr hs).w (by omega)
        · exact few5 h1 h (t.v a) hr hq s0 p0 (by clear * - low; unfold Hy.Nn at low ⊢; grind only)
      · rcases lt_or_gt_of_ne r0 with hr | hr
        · exact few5 h1 h (t.u a) hq hr p0 s0 (by clear * - low; unfold Hy.Nn at low ⊢; grind only)
        · exact absurd ⟨hp, hq, hr, hs⟩ n

def shut (e : W →ₗ[ℝ] (V → ℝ)) (S : Finset V) (c : V → Fin 4) :=
  ∀ m, ¬ Gl e S m c

theorem three (d : Module.finrank ℝ W = 4) (h1 : H1 e S) (h : Hs e S L c) (g : Gd L)
    (no : shut e S c) (o : Dq i j k l) (v : Fin 4 → ℝ)
    (w : L i j = v 0 • L i k + v 1 • L i l + v 2 • L k j + v 3 • L l j) :
    (Finset.univ.filter fun a => 0 < v a).card = 3 := by
  let F (i j : Fin 4) := if i = j then (0:W) else L i j
  have a (i j) : F j i = - F i j := by
    by_cases eq : i = j
    · simp [F,eq]
    · simp only [F,ite_eq_right eq,ite_eq_right (Ne.symm eq),h.a _ _ eq]
  have z (u : Fin 4 → Fin 4 × Fin 4) (y : ∀ t, (u t).1 < (u t).2) (b : Function.Injective u) :
      LinearIndependent ℝ fun t => F (u t).1 (u t).2 := by
    have r (t) : pp (ed (u t).1 (u t).2) = u t :=
      ((pp1 _ _ (y t).ne).resolve_right (fun f => f.1 (y t))).2
    simp only [F,ite_eq_right (y _).ne]
    apply g (fun t => (u t).1) (fun t => (u t).2)
    intro i j eq
    apply b
    exact (r i).symm.trans ((congrArg pp eq).trans (r j))
  have low : ∀ i j k l : Fin 4, i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → k ≠ l →
      ∀ v : Fin 4 → ℝ, F i j = v 0 • F i k + v 1 • F i l + v 2 • F k j + v 3 • F l j →
      (Finset.univ.filter fun t => 0 < v t).card ≠ 1 ∧
      (Finset.univ.filter fun t => 0 < v t).card ≠ 2 := by
    intro i j k l ij ki kj li lj kl u e'
    simp only [F,ite_eq_right ij,ite_eq_right ki.symm,ite_eq_right li.symm,ite_eq_right kj,ite_eq_right lj] at e'
    have dq : Dq i j k l := ⟨ij,ki.symm,li.symm,kj.symm,lj.symm,kl⟩
    obtain ⟨p,q,r,s,A,B,C,H,t,n⟩ := mxm d g dq
    obtain ⟨_,_,_,_,_,_,_,_,_,b1,b2,b3,b4,b5,b6⟩ := nd _ _ _ _ dq
    have b := f4 g (a1 := i) (b1 := k) (a2 := i) (b2 := l) (a3 := k) (b3 := j)
      (a4 := l) (b4 := j) ⟨b1,b2,b3,b4,b5,b6⟩
    obtain ⟨a1,a2,a3,a4⟩ := f5 b (x := u 0 - p) (y := u 1 - q) (z := u 2 - r) (w := u 3 - s)
      (by linear_combination (norm := module) t.x - e')
    rw [Hy.cd,sub_eq_zero.mp a1,sub_eq_zero.mp a2,sub_eq_zero.mp a3,sub_eq_zero.mp a4]
    have nn : Hy.Nn p q r s := by
      by_contra bad
      exact no _ (few6 h1 h t n.1 n.2.1 n.2.2.1 n.2.2.2 bad)
    unfold Hy.Nn at nn
    clear * - nn
    split_ifs <;> grind only
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := o
  apply p41 W _ _ F d a z low i j k l ij ik.symm jk.symm il.symm jl.symm kl v
  simpa only [F,ite_eq_right ij,ite_eq_right ik,ite_eq_right il,ite_eq_right jk.symm,ite_eq_right jl.symm] using w
end
end PG.Fa
