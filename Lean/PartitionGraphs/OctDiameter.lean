import PartitionGraphs.OctIso
import Mathlib.Combinatorics.SimpleGraph.Diam
namespace PG.Oct
open Eight SimpleGraph
noncomputable section
set_option maxHeartbeats 1800000
theorem upper (P Q : Node) : within P Q 6 := by
  obtain ⟨x,rfl⟩ := everyName Q
  obtain ⟨y,rfl⟩ := everyName P
  apply (walkT x 6 (dl y.val) (unpack y) rfl).mp
  change bt (dec y.val) (six x.val)
  rw [reaches _ ((names_iff _).mp x.property),validT (dl _)]
  exact (decode_name y).1
def firstName : Name := ⟨58368,(names_iff _).mpr (by decide +kernel)⟩
def lastName : Name := ⟨22372,(names_iff _).mpr (by decide +kernel)⟩
theorem lower : ¬within (unpack lastName) (unpack firstName) 5 := by
  intro t
  have p := (walkT firstName 5 (dl lastName.val) (unpack lastName) rfl).mpr t
  have u := (orbitT lastName (dl lastName.val)).mpr rfl
  have w : bt (dec lastName.val) (Nat.land (five 58368) (orbit 22372)) :=
    (ta _ _).mpr ⟨p,u⟩
  rw [far] at w
  simp [bt] at w
theorem connected : graph.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun P Q => ?_,⟨unpack firstName⟩⟩
  obtain ⟨p,_⟩ := upper P Q
  exact ⟨p⟩
theorem endpoints : graph.dist (unpack lastName) (unpack firstName) = 6 := by
  obtain ⟨p,h⟩ := connected.exists_walk_length_eq_dist (unpack lastName) (unpack firstName)
  obtain ⟨q,l⟩ := upper (unpack lastName) (unpack firstName)
  exact le_antisymm ((dist_le q).trans l) (by
    by_contra! e
    exact lower ⟨p,by omega⟩)
theorem diameter : (G S 4).diam = 6 := by
  have u : graph.ediam ≤ 6 := by
    apply ediam_le_of_edist_le
    intro P Q
    obtain ⟨p,h⟩ := upper P Q
    exact (edist_le p).trans (by exact_mod_cast h)
  have ne : graph.ediam ≠ ⊤ := ne_of_lt (u.trans_lt (ENat.natCast_lt_top 6))
  apply le_antisymm
  · have a := ENat.toNat_le_toNat u (ENat.natCast_lt_top 6).ne
    exact a
  · rw [← endpoints]
    exact dist_le_diam ne
end
end PG.Oct
