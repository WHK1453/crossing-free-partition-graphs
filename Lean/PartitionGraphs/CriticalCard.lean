import PartitionGraphs.PaperCount
namespace PG.Arith
noncomputable section
open MvPolynomial Filter Topology
open scoped Classical
set_option maxHeartbeats 2200000
variable {m L : ℕ} {ι : Type} [Fintype ι]

def Crit (P : Space m → ℝ) (D : ι → Space m → ℝ) (B : ℝ) :=
  {x : Space m // fderiv ℝ P x = 0 ∧ P x < B ∧ ∀ i, 0 < D i x}

theorem fixedCard (p : Poly m ℚ) (D : ι → Poly m ℚ) (h : p.totalDegree < L) (l : 1 < L)
    (b : Setup (val (toReal p)) (fun i => val (toReal (D i))) L)
    (B : ℝ) (hb : (bound p h l : ℝ) ≤ B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), fixedCount p D h l =
      (Nat.card (Crit (deform (val (toReal p)) L t) (fun i => val (toReal (D i))) B) : ℚ) := by
  classical
  filter_upwards [fixedEvent p D h l,clear p h l,small (bound p h l) zero_lt_one,away _ (elim_ne p h l) B] with t e w ht aw
  let c : ℝ := bound p h l
  let R := sys p h l t
  let _ := IsArtinianRing.of_finite ℝ R.Alg
  let _ := Fintype.ofFinite (Pt R.Alg)
  let d (i : ι) := R.proj (toReal (D i))
  let H := gap p h l c t
  have hd (a : Pt R.Alg) (g : 0 < ev a H) (i : ι) : ev a (d i) ≠ 0 := by
    obtain ⟨x,f⟩ := R.point a
    change 0 < ev a (R.proj (C c - polynomial (toReal p) L t)) at g
    rw [f] at g
    have z : deform (val (toReal p)) L t x < c := by
      rw [← poly_val]; simpa [val] using g
    intro k
    have q := (b.lower ht.1 x).2.trans_lt ((mul_lt_mul_of_pos_right z ht.1).trans ht.2)
    exact q.not_ge (b.wall x i ((f _).symm.trans k))
  have j := e.trans (original d H w hd)

  let T := Crit (deform (val (toReal p)) L t) (fun i => val (toReal (D i))) B
  let F := Finset.univ.filter (good d H)
  choose x hx using R.point
  have hit (a : Pt R.Alg) : 0 < ev a H ↔ deform (val (toReal p)) L t (x a) < B := by
    let g := polynomial (toReal p) L t
    have root := eval_root p h l t a
    change specialize (ev a (R.proj g)) t _ = 0 at root
    change 0 < ev a (R.proj (C c - g)) ↔ _
    rw [map_sub,map_sub,hx a,hx a,← poly_val]
    rw [hx a] at root
    have z : val (C c) (x a) = c := by simp [val]
    rw [z,sub_pos]
    refine ⟨fun u => u.trans_le hb,fun u => ?_⟩
    exact lt_of_not_ge fun v => aw _ v u.le root
  let f : F → T := fun a => ⟨x a.val,by
    have k := (Finset.mem_filter.mp a.property).2
    refine ⟨(system_zero _ ((realDeg p).trans_lt h) l t _).mpr
      ((R.root _).mpr ⟨a.val,hx a.val⟩),(hit a.val).mp k.1,?_⟩
    intro i
    change 0 < val (toReal (D i)) (x a.val)
    rw [← hx a.val]
    exact k.2 i⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      have y : x a.val = x b.val := congrArg Subtype.val eq
      apply Subtype.ext
      apply evBij.injective
      apply AlgHom.ext
      intro z
      obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective z
      change ev a.val (R.proj q) = ev b.val (R.proj q)
      rw [hx,hx,y]
    · rintro ⟨y,u,v,o⟩
      obtain ⟨a,g⟩ := (R.root y).mp ((system_zero _ ((realDeg p).trans_lt h) l t _).mp u)
      have xy : x a = y := by
        funext i
        have t' := (hx a (X i)).symm.trans (g (X i))
        simpa [val] using t'
      have af : a ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hit a).mpr (by rwa [xy]),fun i => ?_⟩
        change 0 < ev a (R.proj (toReal (D i)))
        rw [g]; exact o i
      exact ⟨⟨a,af⟩,Subtype.ext xy⟩
  have eq : Nat.card T = F.card := by
    rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_coe]
  change fixedCount p D h l = (Nat.card T : ℚ)
  unfold fixedCount
  rw [eq,j,div_eq_iff (by positivity)]
  push_cast
  unfold F
  ring

theorem compZero (P Q : Space m → ℝ) (J : Space m →L[ℝ] Space m)
    (e : P = Q ∘ J) (d : Differentiable ℝ Q) {x}
    (h : fderiv ℝ Q (J x) = 0) : fderiv ℝ P x = 0 := by
  rw [e,fderiv_comp x (d _) J.differentiableAt,h];rfl

omit [Fintype ι] in
theorem cardChange (P Q : Space m → ℝ) (D : ι → Space m → ℝ) (B : ℝ)
    (J : Space m →L[ℝ] Space m) (jj : Function.Involutive J)
    (e : P = Q ∘ J) (d : Differentiable ℝ Q) (u : ∀ i x, D i (J x) = D i x) :
    Nat.card (Crit P D B) = Nat.card (Crit Q D B) := by
  have p : Differentiable ℝ P := e.symm ▸ d.comp J.differentiable
  have r : Q = P ∘ J := by ext x; simp [e,jj x]
  apply Nat.card_congr
  exact {
    toFun := fun ⟨x,a,b,c⟩ => ⟨J x,compZero _ _ _ r p (by rwa [jj x]),by rw [e] at b;exact b,
      fun i => by rw [u]; exact c i⟩
    invFun := fun ⟨x,a,b,c⟩ => ⟨J x,compZero _ _ _ e d (by rwa [jj x]),by rw [r] at b;exact b,
      fun i => by rw [u]; exact c i⟩
    left_inv := fun x => Subtype.ext (jj x.val)
    right_inv := fun x => Subtype.ext (jj x.val) }
end
end PG.Arith
