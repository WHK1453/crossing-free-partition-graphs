import PartitionGraphs.Extremal
namespace PG.Fa
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V W : Type} [DecidableEq V] [AddCommGroup W] [Module ℝ W]
variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {L : Fin 4 → Fin 4 → W} {c : V → Fin 4}
  {i j k l : Fin 4} {p q r s A B C H : ℝ}

theorem impossible (d : Module.finrank ℝ W = 4) (g : Gd L) (no : shut e S c)
    (h1 : H1 e S) (h : Hs e S L c) (t : Mx L i j k l p q r s A B C H)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : s < 0) : False := by
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := t.d
  obtain ⟨U, hU⟩ : ∃ U, U = p • L i k + q • L i l + r • L k j := ⟨_, rfl⟩
  have xU : U = L i j + (-s) • L l j := by rw [hU, t.x]; module
  have U0 : U ≠ 0 := by
    obtain ⟨T, g⟩ := h.t
    obtain ⟨x, hx, y⟩ := h.s j
    intro z
    have a := h.m g hx y n1
    have b := mul_neg_of_pos_of_neg (show 0 < -s by linarith) (h.m g hx y n5.symm)
    have w : e (T U) x = 0 := by rw [z]; simp
    rw [xU, map_add, map_smul, adx, smx] at w
    linarith
  obtain ⟨T, _, m, lm, z⟩ := rp (f := 1) (U := U) (p0 := p) (p1 := q) (p2 := r) (p3 := 0)
    (q0 := 0) (q1 := 0) (q2 := 0) (q3 := -s) h1 h t.d zero_le_one ⟨hp.le, hq.le, hr.le, le_rfl⟩
    ⟨le_rfl, le_rfl, le_rfl, by linarith⟩
    ⟨mul_zero _, mul_zero _, mul_zero _, zero_mul _⟩ (by rw [hU]; module)
    (by rw [xU]; module) U0

  rcases z with ⟨c',P,f⟩ | ⟨c',P,hg,_⟩
  · exact no m ⟨m,le_rfl,c',P,Or.inl f⟩
  have shut' : shut e S c' := fun _ u => no _ (Gl.t P u)
  obtain ⟨v,hv,gv,rv⟩ := pushFour d g h.a n1
    (show L i j = U + s • L l j by rw [xU]; module) T hg
  have hh : Hs e S (up L i j (U + v • L l j)) c' :=
    ⟨upa h.a _ n1,P.b.1,T,rv⟩
  have eq := three d h1 hh gv shut' t.d ![p,q,r,v] (by
    rw [up1,up3 (a := i) (b := k),up3 (a := i) (b := l),
      up3 (a := k) (b := j),up3 (a := l) (b := j),hU]
    · rfl
    all_goals tauto)
  rw [Hy.cd] at eq
  change (if 0 < p then 1 else 0) + (if 0 < q then 1 else 0) +
    (if 0 < r then 1 else 0) + (if 0 < v then 1 else 0) = (3:ℕ) at eq
  norm_num [hp,hq,hr,hv] at eq

theorem escape (d : Module.finrank ℝ W = 4) (h1 : H1 e S) (o : Ok e S c) :
    ∃ n, Gl e S n c := by
  by_contra! no
  obtain ⟨L,h,g⟩ := ge d o
  have dq : Dq 0 1 2 3 := by decide
  obtain ⟨p,q,r,s,A,B,C,H,t,n⟩ := mxm d g dq
  have eq := three d h1 h g no dq ![p,q,r,s] t.x
  rw [Hy.cd] at eq
  change (if 0 < p then 1 else 0) + (if 0 < q then 1 else 0) +
    (if 0 < r then 1 else 0) + (if 0 < s then 1 else 0) = (3:ℕ) at eq
  obtain ⟨p0,q0,r0,s0⟩ := n
  rcases lt_or_gt_of_ne p0 with hp|hp
  · simp only [ite_eq_right hp.not_gt] at eq
    exact impossible d g no h1 h ((t.u h.a).v h.a) (by split_ifs at eq <;> first | assumption | omega)
      (by split_ifs at eq <;> first | assumption | omega) (by split_ifs at eq <;> first | assumption | omega) hp
  rcases lt_or_gt_of_ne q0 with hq|hq
  · simp only [ite_eq_right hq.not_gt,ite_eq_left hp] at eq
    exact impossible d g no h1 h (t.v h.a) (by split_ifs at eq <;> first | assumption | omega)
      (by split_ifs at eq <;> first | assumption | omega) hp hq
  rcases lt_or_gt_of_ne r0 with hr|hr
  · simp only [ite_eq_right hr.not_gt,ite_eq_left hp,ite_eq_left hq] at eq
    exact impossible d g no h1 h (t.u h.a) hq hp (by split_ifs at eq <;> first | assumption | omega) hr
  exact impossible d g no h1 h t hp hq hr (s0.lt_or_gt.resolve_right fun hs => by
    norm_num [hp,hq,hr,hs] at eq)
end
end PG.Fa
namespace PG
open Fa
noncomputable section
theorem qualitative : P33 := by
  intro S P p
  obtain ⟨c, rfl, o⟩ := gcp (e := ea) p fun A hA B hB n => by
    obtain ⟨F, ⟨f, r, h⟩, a, b⟩ := sp_o (cf_p p hA hB n)
    refine ⟨(f, -r), fun x hx => ?_, fun x hx => ?_⟩
    · have := a x hx
      rw [h] at this
      exact this
    · have := b x hx
      rw [h] at this
      exact this
  have d : Module.finrank ℝ (Module.Dual ℝ (E 3) × ℝ) = 4 := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq]
    simp
  obtain ⟨_, m, hm, c', w, f⟩ := escape d (ea2 S) o
  have r := prl ea1 w
  have q := pcf ea1 w.b
  rcases f with f | f | f
  · obtain ⟨x, hx⟩ := f1s f
    exact ⟨_, r.b, sed q hx⟩
  · obtain ⟨i, j, k, n1, n2, n3, F, hF⟩ := f
    refine ⟨_, r.b, cz S c' i, mfb.2 ⟨i, rfl⟩, cz S c' j, mfb.2 ⟨j, rfl⟩, cz S c' k,
      mfb.2 ⟨k, rfl⟩, cz1 w.b.1 n1, cz1 w.b.1 n2, cz1 w.b.1 n3,
      sp_i _ (ea1 F) (fun x hx => ?_) fun x hx => ?_⟩
    · obtain ⟨u, v⟩ := mce.1 hx
      exact (hF x u).1 v
    · rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨u, v⟩ := mce.1 hx
        exact (hF x u).2.1 v
      · obtain ⟨u, v⟩ := mce.1 hx
        exact (hF x u).2.2 v
  · obtain ⟨g, hg⟩ := fi S
    obtain ⟨m', hm', c2, w', f'⟩ := rb (e := ea) (H := (g, 0)) (o := (0, 1))
      (fun x hx y hy q => hg x hx y hy (by simpa [eax] using q)) (fun x _ => by simp [eax])
      w.b.1 f
    obtain ⟨x, hx⟩ := f1s f'
    exact ⟨_, (r.t (prl ea1 w')).b, sed (pcf ea1 w'.b) hx⟩


theorem independent42 (S : Finset (E 3)) (P : Vx S 4) :
    ∃ Q : Vx S 4, (G S 4).Reachable P Q ∧ Ed Q.val := by
  obtain ⟨Q,⟨_,q,w⟩,e⟩ := qualitative S P.val P.property
  exact ⟨⟨Q,q⟩,w,e⟩
theorem qualitativeConnected : Un 3 4 := p34 qualitative
end
end PG
