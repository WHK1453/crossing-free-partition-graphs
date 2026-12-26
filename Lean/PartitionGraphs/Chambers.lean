import PartitionGraphs.DirectionData
import PartitionGraphs.Fa1
namespace PG.Ap.Dir
noncomputable section
open Finset
abbrev V := E 5
abbrev F := V →ₗ[ℝ] ℝ
abbrev U := I6.image Yp

theorem basis5 (T : Finset V) (hT : T ⊆ U) (cT : T.card = 5) :
    ∃ b : Module.Basis T ℝ V, ∀ i, b i = i.val := by
  have ex : ∀ x : T, ∃ i ∈ I6, Yp i = x.1 := fun x => Finset.mem_image.1 (hT x.2)
  choose g g1 g2 using ex
  have gi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    rw [← g2 x, ← g2 y, h]
  have c1 : (Finset.univ.image g).card = 5 := by
    rw [Finset.card_image_of_injective _ gi, Finset.card_univ, Fintype.card_coe,cT]
  have s : Finset.univ.image g ⊆ I6 := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact g1 x
  have a := (independent s c1).comp
    (fun x : T => (⟨g x,Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ : Finset.univ.image g))
    (fun x y h => gi (congrArg Subtype.val h))
  have z : LinearIndependent ℝ (fun x : T => x.val) := by simpa [Function.comp_def,g2] using a
  exact ⟨Module.Basis.mk z (z.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_coe,cT,Module.finrank_fin_fun])).ge,fun _ => Module.Basis.mk_apply _ _ _⟩

def vanish (Z : Finset V) (f : F) := ∀ x ∈ Z, f x = 0
theorem unitAt {Z : Finset V} {x : V} (s : Z ⊆ U) (z : Z.card < 5) (h : x ∈ U) (a : x ∉ Z) :
    ∃ f : F, vanish Z f ∧ f x = 1 := by
  obtain ⟨T,r,b,d⟩ := exists_subsuperset_card_eq (insert_subset h s)
    (n := 5) (by rw [card_insert_of_notMem a]; omega) (by rw [show U.card = 26 from a2.1]; decide)
  obtain ⟨B,w⟩ := basis5 T b d
  let v (i : T) : ℝ := if i.val = x then 1 else 0
  let f : F := B.constr ℝ v
  have e (y : V) (hy : y ∈ T) : f y = if y = x then 1 else 0 := by
    have g := B.constr_basis ℝ v ⟨y,hy⟩
    rw [w] at g; exact g
  refine ⟨f,fun y hy => ?_,by rw [e x (r (mem_insert_self _ _)),ite_eq_left rfl]⟩
  rw [e y (r (mem_insert_of_mem hy)),ite_eq_right (show y ≠ x from fun q => a (q ▸ hy))]

def side (A : Finset V) (f : F) (x : V) := if x ∈ A then f x else -f x
def fits (S Z A : Finset V) (f : F) := vanish Z f ∧ ∀ x ∈ S, 0 < side A f x

variable {S Z A : Finset V} {x o : V}
theorem splitAt (h : ∃ f : F, vanish Z f ∧ f x = 1) :
    (∃ f, fits S (insert x Z) A f) ↔
    (∃ f, fits S Z A f ∧ 0 < f x) ∧ (∃ f, fits S Z A f ∧ f x < 0) := by
  constructor
  · rintro ⟨f,z,a⟩
    obtain ⟨g,v,b⟩ := h
    have m (u : F) (hu : vanish Z u) : ∃ t : ℝ, 0 < t ∧ fits S Z A (f+t • u) := by
      obtain ⟨t,ht,_,w⟩ := Fa.sm S (side A f) (side A u) a ∅
      refine ⟨t,ht,fun y hy => ?_,fun y hy => ?_⟩
      · simp [z y (mem_insert_of_mem hy),hu y hy]
      · have l := w y hy
        by_cases k : y ∈ A <;> simp [side,k] at l ⊢ <;> linarith
    obtain ⟨t,ht,r⟩ := m g v
    obtain ⟨s,hs,u⟩ := m (-g) (by intro y hy; simp [v _ hy])
    have e := z x (mem_insert_self _ _)
    exact ⟨⟨_,r,by simp [e,b,ht]⟩,_,u,by simp [e,b,hs]⟩
  · rintro ⟨⟨f,⟨z,a⟩,p⟩,g,⟨w,b⟩,n⟩
    refine ⟨(-g x) • f + f x • g,fun y hy => ?_,fun y hy => ?_⟩
    · rcases mem_insert.mp hy with rfl|h'
      · simp; ring
      · simp [z y h',w y h']
    · have k := add_pos (mul_pos (neg_pos.mpr n) (a y hy)) (mul_pos p (b y hy))
      by_cases i : y ∈ A <;> simpa [side,i,neg_add] using k
end
end PG.Ap.Dir
