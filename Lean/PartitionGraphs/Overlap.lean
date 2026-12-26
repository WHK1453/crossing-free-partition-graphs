import PartitionGraphs.Te1
namespace PG.Ra
noncomputable section
open scoped Classical
open Finset
set_option maxHeartbeats 1500000
variable {d k : ℕ} {S : Finset (E d)} {p : E d} {P Q : Finset (Finset (E d))}
abbrev Form (d : ℕ) := E d →ₗ[ℝ] ℝ

def Fits {m : ℕ} (p : E d) (P : Finset (Finset (E d))) (L : E d →ₗ[ℝ] E m) :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∃ f : Form m,
    (∀ x ∈ A, 0 < f (L (x-p))) ∧ ∀ x ∈ B, f (L (x-p)) < 0

def RankThree (p : E d) (P : Finset (Finset (E d))) :=
  ∃ U : Submodule ℝ (Form d), Module.finrank ℝ U ≤ 3 ∧
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∃ f ∈ U,
      (∀ x ∈ A, 0 < f (x-p)) ∧ ∀ x ∈ B, f (x-p) < 0

theorem factorThree (h : RankThree p P) : ∃ L : E d →ₗ[ℝ] E 3, Fits p P L := by
  obtain ⟨U,u,w⟩ := h
  let D : E d →ₗ[ℝ] Module.Dual ℝ U := U.subtype.dualMap.comp (Module.Dual.eval ℝ (E d))
  obtain ⟨j,ij⟩ := Te.li (V := Module.Dual ℝ U) (m := 3) (by exact le_trans (le_of_eq (Subspace.dual_finrank_eq (K := ℝ) (V := U))) u)
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.mpr ij)
  refine ⟨j.comp D,fun A a B b n => ?_⟩
  obtain ⟨f,v,l,r⟩ := w A a B b n
  let g := (Module.Dual.eval ℝ U ⟨f,v⟩).comp q
  have e (x) : g ((j.comp D) x) = f x := by
    have t : q (j (D x)) = D x := LinearMap.congr_fun hq _
    change q (j (D x)) ⟨f,v⟩ = _
    rw [t]; rfl
  exact ⟨g,fun x y => by rw [e]; exact l x y,fun x y => by rw [e];exact r x y⟩

def PairOK (S : Finset (E d)) (p : E d) (a b : Form d) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a (x-p)*b (y-p) ≠ a (y-p)*b (x-p)

def triple (a b c : Form d) : E d →ₗ[ℝ] E 3 := LinearMap.pi ![a,b,c]

theorem adjust {L : E d →ₗ[ℝ] E 3} (w : Fits p P L) (f : Form d) (v : E 3) :
    ∃ M : Finset (E d × ℝ), ∀ g : Form d,
    (∀ m ∈ M, (m.2 < f m.1 → m.2 < g m.1) ∧ (f m.1 < m.2 → g m.1 < m.2)) →
    Fits p P (L + (g-f).smulRight v) := by
  let I := {i : P × P // i.1 ≠ i.2}
  have u (i : I) := w _ i.val.1.property _ i.val.2.property (fun e => i.property (Subtype.ext e))
  choose F a b using u
  let T (i : I) (x : E d) := (F i v • (x-p), f (F i v • (x-p)) - F i (L (x-p)))
  refine ⟨univ.biUnion fun i : I => (i.val.1.val ∪ i.val.2.val).image (T i),?_⟩
  intro g h A ha B hb n
  let i : I := ⟨(⟨A,ha⟩,⟨B,hb⟩),fun e => n (congrArg Subtype.val e)⟩
  have e (x) : F i ((L + (g-f).smulRight v) (x-p)) = g (T i x).1 - (T i x).2 := by
    simp [T,LinearMap.smulRight_apply];ring
  have t (x) (hx : x ∈ A ∪ B) := h (T i x)
    (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hx⟩)
  refine ⟨F i,fun x hx => ?_,fun x hx => ?_⟩
  · rw [e,sub_pos]
    exact (t x (mem_union_left _ hx)).1 (sub_lt_self _ (a i x hx))
  · rw [e,sub_neg]
    exact (t x (mem_union_right _ hx)).2 (by dsimp [T]; linarith [b i x hx])

theorem genericThree (h : RankThree p P) (g : Gn S p) (s : 1 < S.card) :
    ∃ a b c, PairOK S p a b ∧ (∀ x ∈ S, a (x-p) ≠ 0) ∧ Fits p P (triple a b c) := by
  obtain ⟨L,w⟩ := factorThree h
  let f := (pj 0).comp L
  let j := (pj 1).comp L
  obtain ⟨M,m⟩ := adjust w f ![1,0,0]
  obtain ⟨a,u,z⟩ := pt M (S.image fun x => x-p) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact sub_ne_zero.mpr (ob g s y hy)) f
  have za : ∀ x ∈ S, a (x-p) ≠ 0 := fun _ hx => z _ (mem_image_of_mem _ hx)
  obtain ⟨N,t⟩ := adjust (m a u) j ![0,1,0]
  obtain ⟨b,l,r⟩ := pq S p N g a j za
  refine ⟨a,b,(pj 2).comp L,r,za,?_⟩
  convert t b l using 1
  ext x i
  fin_cases i <;> simp [triple,f,j,pj] <;> ring!

theorem plane (hk : 2 ≤ k) (hs : k < S.card) {a b} (z : PairOK S p a b) :
    ∃ R, Cf S k R ∧ Fits p R (L2 a b) := by
  obtain ⟨i,G⟩ := gt (L := L2 a b) (c := pj 0) (c' := pj 1) (S := S) (p := p) z
  obtain ⟨σ,l⟩ := iv i
  obtain ⟨⟨⟨R,r⟩,r'⟩⟩ := (w84 k hk _ 0 (by
    rw [card_image_of_injOn fun x hx y hy e => i x hx y hy e];exact hs) G).nonempty
  have y := vr (p := p) (iv_j l) r fun A h B t n =>
    sq l A B (cf_s r h) (cf_s r t) (r' A h B t n)
  rw [iv_i l] at y
  refine ⟨_,y.1,?_⟩
  intro X hx Y hy n
  obtain ⟨A,h,rfl⟩ := im_m hx
  obtain ⟨B,t,rfl⟩ := im_m hy
  obtain ⟨f,u,v⟩ := r' A h B t (fun e => n (by rw [e]))
  simp only [sub_zero] at u v
  refine ⟨f,?_,?_⟩
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨x,hh,rfl⟩ := mem_image.mp (cf_s r h hw)
    rw [l x hh]; exact u _ hw
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨x,hh,rfl⟩ := mem_image.mp (cf_s r t hw)
    rw [l x hh]; exact v _ hw

theorem Fits.lift {L : E d →ₗ[ℝ] E 3} {a b} (u : Fits p P (L2 a b))
    (i j : Fin 3) (e : ∀ x, L x i = a x) (f : ∀ x, L x j = b x) : Fits p P L := by
  let M : E 3 →ₗ[ℝ] E 2 := L2 (pj i) (pj j)
  have m (x) : M (L x) = L2 a b x := by
    funext k
    fin_cases k
    · exact e x
    · exact f x
  intro A h B t n
  obtain ⟨g,w,v⟩ := u A h B t n
  exact ⟨g.comp M,fun x hx => by rw [LinearMap.comp_apply,m]; exact w x hx,
    fun x hx => by rw [LinearMap.comp_apply,m];exact v x hx⟩

theorem via (hk : 2 ≤ k) (hs : k < S.card) (c : Cf S k P) (d' : Cf S k Q)
    {a b c'} (z : PairOK S p a b) (u : Fits p P (triple a b c'))
    (v : Fits p Q (triple a b c')) : Rp S k p P Q := by
  let L := triple a b c'
  obtain ⟨i,G⟩ := gt (L := L) (c := pj 0) (c' := pj 1) (S := S) (p := p) z
  obtain ⟨σ,l⟩ := iv i
  have aux {R} (r : Cf S k R) (w : Fits p R L) := vr (p := 0) i r (by
    intro A h B t n
    obtain ⟨f,o,y⟩ := w A h B t n
    refine ⟨f,?_,?_⟩
    · intro x hx
      obtain ⟨x,hh,rfl⟩ := mem_image.mp hx
      rw [sub_zero]; exact o x hh
    · intro x hx
      obtain ⟨x,hh,rfl⟩ := mem_image.mp hx
      rw [sub_zero]; exact y x hh)
  have h := aux c u
  have t := aux d' v
  have r : Rp (S.image fun x => L (x-p)) k 0 (im (fun x => L (x-p)) P)
      (im (fun x => L (x-p)) Q) :=
    ⟨h.1,t.1,h.2,t.2,(w85 k hk _ 0 (by
      rw [card_image_of_injOn fun x hx y hy e => i x hx y hy e];exact hs) G).preconnected _ _⟩
  have y := lr (p := p) (iv_j l) (sq l) r
  rw [iv_i l,im_c l fun A => cf_s c,im_c l fun A => cf_s d'] at y
  exact y

theorem bridge (g : Gn S p) {a u : Form d} (z : ∀ x ∈ S, a (x-p) ≠ 0)
    (y : ∀ x ∈ S, u (x-p) ≠ 0) : ∃ h, PairOK S p a h ∧ PairOK S p u h := by
  obtain ⟨b,_,q⟩ := pq S p ∅ g a 0 z
  let T (i : E d × E d) := (a (i.1-p) • (i.2-p) - a (i.2-p) • (i.1-p), (0:ℝ))
  obtain ⟨h,m,r⟩ := pq S p ((S ×ˢ S).image T) g u b y
  refine ⟨h,?_,r⟩
  intro x hx w hw n
  have t := m _ (mem_image_of_mem T (mem_product.mpr ⟨hx,hw⟩ : (x,w) ∈ S ×ˢ S))
  simp only [T,map_sub,map_smul,smul_eq_mul] at t
  simp only [map_sub] at q ⊢
  rcases lt_or_gt_of_ne (q x hx w hw n) with l|l
  · exact (sub_neg.mp (t.2 (sub_neg.mpr l))).ne
  · exact (sub_pos.mp (t.1 (sub_pos.mpr l))).ne'

theorem lemma87 (_hd : 3 ≤ d) (hk : 2 ≤ k) (hs : k < S.card) (g : Gn S p)
    (c : Cf S k P) (c' : Cf S k Q) (u : RankThree p P) (v : RankThree p Q) :
    Rp S k p P Q := by
  obtain ⟨a,b,x,ab,z,f⟩ := genericThree u g (by omega)
  obtain ⟨e,j,y,ej,w,t⟩ := genericThree v g (by omega)
  obtain ⟨h,ah,eh⟩ := bridge g z w
  obtain ⟨A,r,A'⟩ := plane hk hs ab
  obtain ⟨B,s,B'⟩ := plane hk hs ah
  obtain ⟨C,l,C'⟩ := plane hk hs eh
  obtain ⟨D,m,D'⟩ := plane hk hs ej
  have i := via hk hs c r ab f (A'.lift 0 1 (fun _ => rfl) (fun _ => rfl))
  have ii := via hk hs r s (c' := h) ab (A'.lift 0 1 (fun _ => rfl) (fun _ => rfl))
    (B'.lift 0 2 (fun _ => rfl) (fun _ => rfl))
  have iii := via hk hs s l (c' := e) ah (B'.lift 0 1 (fun _ => rfl) (fun _ => rfl))
    (C'.lift 2 1 (fun _ => rfl) (fun _ => rfl))
  have iv' := via hk hs m l (c' := h) ej (D'.lift 0 1 (fun _ => rfl) (fun _ => rfl))
    (C'.lift 0 2 (fun _ => rfl) (fun _ => rfl))
  have v' := via hk hs c' m ej t (D'.lift 0 1 (fun _ => rfl) (fun _ => rfl))
  exact (((i.t ii).t iii).t iv'.s).t v'.s
end
end PG.Ra
