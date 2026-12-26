import PartitionGraphs.Touch
namespace PG.Visible
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem nested {C : Set V} {x w : V} (h : x ∈ R C w) : R C x ⊆ R C w :=
  convexHull_min (insert_subset h (fun _ hx => subset_convexHull ℝ _ (mem_insert_of_mem _ hx)))
    (convex_convexHull _ _)

theorem lemma81 {m : ℕ} (hm : 1 ≤ m) (C : Set V) (D : Fin m → Set V)
    (nc : C.Nonempty) (cc : IsCompact C) (vc : Convex ℝ C)
    (nd : ∀ i, (D i).Nonempty) (cd : ∀ i, IsClosed (D i))
    (vd : ∀ i, Convex ℝ (D i)) (pd : ∀ i, Pointed (D i))
    (sep : ∀ i, Disjoint C (D i)) (pw : Pairwise (fun i j => Disjoint (D i) (D j))) :
    ∃ i, ∃ x ∈ (D i).extremePoints ℝ, convexHull ℝ (insert x C) ∩ (⋃ j, D j) = {x} := by
  let M := ⋃ j, D j
  have dc : Disjoint C M := Set.disjoint_left.mpr fun _ h y => by
    obtain ⟨i,b⟩ := mem_iUnion.mp y
    exact Set.disjoint_left.mp (sep i) h b
  have nn : M.Nonempty := (nd ⟨0,hm⟩).mono (subset_iUnion D _)
  obtain ⟨u,hu,alone,sup⟩ := start cc nc vc (isClosed_iUnion_of_finite cd) nn dc
  obtain ⟨i,di⟩ := mem_iUnion.mp hu
  obtain ⟨f,h,b⟩ := sup (D i) (subset_iUnion D i) di (vd i)
  let a := nc.choose
  have ha := nc.choose_spec
  obtain ⟨e,ee,fe⟩ := endpoint (cd i) (vd i) (pd i) di h (b a ha)
  have de := extremePoints_subset ee
  let N := ⋃ j ∈ (Finset.univ.erase i), D j
  have cn : IsClosed N := isClosed_biUnion_finset fun j _ => cd j
  have splits {x} (hx : x ∈ M) : x ∈ D i ∨ x ∈ N := by
    obtain ⟨j,t⟩ := mem_iUnion.mp hx
    by_cases r : j = i
    · left; rwa [← r]
    exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨r,Finset.mem_univ _⟩) t)
  have ns : N ⊆ M := by
    intro x hx
    obtain ⟨j,_,y⟩ := Set.mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨j,y⟩
  have dj : Disjoint (D i) N := disjoint_left.mpr fun _ hx hy => by
    obtain ⟨j,r,t⟩ := Set.mem_iUnion₂.mp hy
    exact disjoint_left.mp (pw (Finset.mem_erase.mp r).1) t hx
  have finish (j) (x : V) (vx : x ∈ (D j).extremePoints ℝ) (z : ∀ y ∈ M, y ∈ R C x → y = x) :
      R C x ∩ M = {x} := by
    ext y
    exact ⟨fun t => z y t.2 t.1,fun e' => by
      rw [mem_singleton_iff] at e'
      subst y
      exact ⟨subset_convexHull ℝ _ (mem_insert _ _),mem_iUnion.mpr ⟨j,extremePoints_subset vx⟩⟩⟩
  have own {w} (fw : f w = f u) {y} (dy : y ∈ D i) (r : y ∈ R C w) : y = w :=
    onlyFace nc vc (fun z hz => fw.trans_le (h z hz)) (fun z hz => (b z hz).trans_eq fw.symm) dy r
  by_cases hit : ∃ q ∈ N, q ∈ R C e
  · obtain ⟨t,⟨⟨t0,t1⟩,q,nq,rq⟩,mt⟩ := (compactTimes cc nc vc cn u e).exists_isLeast
      ⟨1,⟨zero_le_one,le_rfl⟩,by rw [line1];exact hit⟩
    have un : ∀ y ∈ N, y ∉ R C u := fun y ny ry =>
      disjoint_left.mp dj di ((alone y (ns ny) ry) ▸ ny)
    have tp := t0.lt_of_ne fun z => un q nq (by rw [← z,line0] at rq;exact rq)
    let w := line u e t
    have dw : w ∈ D i := vd i di de (sub_nonneg.mpr t1) t0 (by ring)
    have fw : f w = f u := by simp only [w,line,map_add,map_smul,smul_eq_mul,fe];ring
    have uw : u ≠ w := fun z => un q nq (by change q ∈ R C w at rq; rwa [← z] at rq)
    have early : ∀ l ∈ Ico (0:ℝ) 1, ∀ y ∈ N, y ∉ R C (line u w l) := by
      rintro l ⟨l0,l1⟩ y ny ry
      have a' : line u w l = line u e (l*t) := by unfold w line;module
      rw [a'] at ry
      have lt := mul_lt_of_lt_one_left tp l1
      exact lt.not_ge (mt ⟨⟨mul_nonneg l0 t0,lt.le.trans t1⟩,y,ny,ry⟩)
    obtain ⟨x,⟨rx,nx⟩,mx⟩ := ((compactR cc nc vc w).inter_right cn).exists_isMinOn
      ⟨q,rq,nq⟩ (Metric.continuous_infDist_pt (s := C)).continuousOn
    have ox : x ∉ C := fun hx => disjoint_left.mp dc hx (ns nx)
    have clear : ∀ y ∈ M, y ∈ R C x → y = x := by
      intro y hy ry
      have rw' := nested rx ry
      rcases splits hy with d|n
      · have yw := own fw d rw'
        have xw : x ≠ w := fun z => disjoint_left.mp dj dw (z ▸ nx)
        have a1 := closer cc nc vc rx (fun l => disjoint_left.mp dc l (mem_iUnion.mpr ⟨i,dw⟩)) xw
        rw [yw] at ry
        exact False.elim (a1.not_ge (closer cc nc vc ry ox xw.symm).le)
      by_contra no
      exact (closer cc nc vc ry ox no).not_ge (mx ⟨rw',n⟩)
    obtain ⟨j,hj,dx⟩ := Set.mem_iUnion₂.mp nx
    have sub : D j ⊆ N := fun _ h' => Set.mem_biUnion hj h'
    obtain ⟨c,hc,s,⟨s0,s1⟩,ex⟩ := (memR nc vc).mp rx
    have sp := s0.lt_of_ne fun z => ox (by rw [← z,line0] at ex;rwa [← ex])
    have sl := s1.lt_of_ne fun z => disjoint_left.mp dj dw (by rw [z,line1] at ex;rwa [ex])
    have vx := firstExtreme hc ((b c hc).trans_eq fw.symm) fw.symm uw sp sl ex.symm dx (vd j)
      (fun l hl y hy => early l hl y (sub hy)) (fun y hy => clear y (ns (sub hy)))
    exact ⟨j,x,vx,finish j x vx clear⟩
  · refine ⟨i,e,ee,finish i e ee ?_⟩
    intro y hy ry
    exact (splits hy).elim (fun d => own fe d ry) fun n => False.elim (hit ⟨y,n,ry⟩)
end
end PG.Visible
