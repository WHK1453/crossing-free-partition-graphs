import PartitionGraphs.Fa9
import PartitionGraphs.Hy5
namespace PG.Fa
noncomputable section
variable {V W : Type} [DecidableEq V] [AddCommGroup W] [Module ℝ W]
variable {e : W →ₗ[ℝ] (V → ℝ)} {S : Finset V} {L : Fin 4 → Fin 4 → W} {c : V → Fin 4}
  {i j k l : Fin 4} {p q r s A B C H : ℝ}

theorem rankOne (d : Module.finrank ℝ W = 4) (v : Fin 4 → W)
    (g : LinearIndependent ℝ v) (f : Fin 4 → ℝ) (u : W) (s : ℝ) :
    ∃ bad : ℝ, ∀ t : ℝ, t ≠ bad →
      LinearIndependent ℝ fun i => v i + ((t-s)*f i) • u := by
  let b := Module.Basis.mk g (g.span_eq_top_of_card_eq_finrank (by rw [d]; rfl)).ge
  let F : W →ₗ[ℝ] ℝ := b.constr ℝ f
  have y (i) : F (v i) = f i := by
    have z : b i = v i := Module.Basis.mk_apply _ _ _
    rw [← z]; exact b.constr_basis ℝ f i
  refine ⟨s - (F u)⁻¹, fun t ht => ?_⟩
  have z : 1 + (t-s)*F u ≠ 0 := by
    intro h
    have a : F u ≠ 0 := by intro a; rw [a] at h; norm_num at h
    apply ht
    field_simp
    linarith
  let T := LinearMap.id (R := ℝ) (M := W) + F.smulRight ((t-s) • u)
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x a
    change x + F x • (t-s) • u = 0 at a
    have w := congrArg F a
    rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at w
    have o := (mul_eq_zero.mp (show F x * (1 + (t-s)*F u) = 0 by linarith)).resolve_right z
    simpa [o] using a
  convert g.map' T (LinearMap.ker_eq_bot.mpr inj) using 1
  funext i
  change _ = v i + F (v i) • (t-s) • u
  rw [y,smul_smul,mul_comm]

theorem pushFour (d : Module.finrank ℝ W = 4) (g : Gd L) (a : An L) (n : i ≠ j)
    {U D : W} (z : L i j = U + s • D) (T : W →ₗ[ℝ] W)
    (h : Re e S (fun a b => T (up L i j U a b)) c) :
    ∃ t : ℝ, 0 < t ∧ Gd (up L i j (U + t • D)) ∧
      Re e S (fun a b => T (up L i j (U + t • D) a b)) c := by
  classical
  let f (x y : Fin 4) : ℝ := if x = i ∧ y = j then 1 else if x = j ∧ y = i then -1 else 0
  have w (x y : Fin 4) (t : ℝ) :
      up L i j (U + t • D) x y = L x y + ((t-s)*f x y) • D := by
    unfold up f
    split_ifs with h1 h2
    · rw [h1.1,h1.2,z]; module
    · rw [h2.1,h2.2,a _ _ n,z]; module
    · module
  let I := {u : (Fin 4 → Fin 4) × (Fin 4 → Fin 4) //
    Function.Injective (fun t => ed (u.1 t) (u.2 t))}
  let _ : Fintype I := Fintype.ofFinite I
  have b (u : I) := rankOne d _ (g _ _ u.2) (fun t => f (u.val.1 t) (u.val.2 t)) D s
  let A := (S ×ˢ (Finset.univ : Finset (Fin 4))).filter fun x => x.2 ≠ c x.1
  obtain ⟨t,ht,bt,et⟩ := sm A
    (fun x => e (T (up L i j U (c x.1) x.2)) x.1)
    (fun x => f (c x.1) x.2 * e (T D) x.1)
    (fun x hx => h _ (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1 _
      (Finset.mem_filter.mp hx).2) (Finset.univ.image fun u => (b u).choose)
  refine ⟨t,ht,?_,?_⟩
  · intro x y hz
    let u : I := ⟨(x,y),hz⟩
    simp only [w]
    apply (b u).choose_spec t
    intro q
    apply bt
    rw [q]
    exact Finset.mem_image_of_mem (fun v => (b v).choose) (Finset.mem_univ u)
  · intro x hx y hy
    have v := et (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,hy⟩)
    have q : up L i j (U + t • D) (c x) y =
        up L i j U (c x) y + (t*f (c x) y) • D := by
      have m := w (c x) y 0
      rw [zero_smul,add_zero] at m
      rw [w,m]; module
    dsimp only
    rw [q,map_add,map_smul,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact v
end
end PG.Fa
