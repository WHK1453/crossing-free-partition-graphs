import PartitionGraphs.Common
import PartitionGraphs.Boundary
import PartitionGraphs.Replace
import PartitionGraphs.Sections
import PartitionGraphs.Cage
import PartitionGraphs.Apex

set_option Elab.async false
namespace PG

theorem w810Full (d k : ℕ) (h : (4 ≤ d ∧ 5 ≤ k) ∨ (5 ≤ d ∧ k = 4)) :
    ∃ (S : Finset (E d)) (p : E d), k+2 ≤ S.card ∧ Gq S ∧ Gn S p ∧
      ∃ (P : Vx S k) (r : Rd p P.val), (Gp S k p).IsIsolated ⟨P,r⟩ ∧
      (Gr S k).IsIsolated ⟨P,p,r⟩ ∧ ¬(Gp S k p).Connected ∧ ¬(Gr S k).Connected :=
  qBoth (pgBoth psc) pc4 pc5 pc6 d k h

theorem component42 (S : Finset (E 3)) (P : Vx S 4) :
    ∃ Q : Vx S 4, (G S 4).Reachable P Q ∧ Ed Q.val := by
  obtain ⟨Q,r,e⟩ := p33 S P.val P.property
  obtain ⟨_,q,w⟩ := r
  exact ⟨⟨Q,q⟩,w,e⟩

namespace Numbers

def sizes (d k : ℕ) := ((List.range (3*2^(d-2)-1)).filter fun n =>
  decide (k+5 ≤ n) && (if k = 4 then decide (4 ≤ d ∧ n < 26) else
  if k = 5 then decide (n < 40) else decide (6 ≤ k ∧ n < min (2*k) (k+12)))).length

def counts (d : ℕ) : List ℕ :=
  let a := sizes d 4
  let b := sizes d 5
  let c := ((List.range 7).map fun j => sizes d (6+j)).sum
  let e := ((List.range (3*2^(d-2)-1-13)).map fun j => sizes d (13+j)).sum
  [a,b,c,e,a+b+c+e]
theorem table : [3,4,5,6].map counts =
    [[0,0,0,0,0],[2,1,0,0,3],[14,13,27,15,69],[17,30,28,182,257]] := by decide +kernel

def edges : List (ℕ × ℕ) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def eps (i j : ℕ × ℕ) : ℤ :=
  if i.1 = j.1 ∨ i.2 = j.2 then 1 else if i.1 = j.2 ∨ i.2 = j.1 then -1 else 0
def det (a b : ℤ × ℤ) := a.1*b.2 - a.2*b.1
def vec (r : Bool) (l : List ℤ) (s i : ℕ) : ℤ × ℤ :=
  if i = 0 then (1,0) else
  if r then
    let z : ℤ := if i = 1 ∨ s.testBit (i-2) then 1 else -1
    (z*l.getD (i-1) 0,z)
  else if i = 5 then (0,1) else
    let z : ℤ := (if s.testBit (i-1) then 1 else -1) * (if i ≤ 2 then -1 else 1)
    (z,z*(l.getD (i-1) 0 - l.getD 4 0))
def hist (r : Bool) (l : List ℤ) (s : ℕ) :=
  let z := vec r l s
  (List.range 6).map fun i =>
    let t := z (5-i)
    ((List.range 6).filter fun j => decide
      (0 < -eps (edges.getD i (0,0)) (edges.getD j (0,0)) * det t (z i) * det t (z j))).length

def histograms (r : Bool) (s : ℕ) :=
  ([0,1,2,3,4] : List ℤ).permutations'.map (fun l => hist r l s)
def tally (r : Bool) (s : ℕ) :=
  let a := histograms r s
  (a.length, (a.filter fun h => h.contains 1 || h.contains 2).length,
    (a.filter fun h => h == [3,3,3,3,3,3]).length)
def result (r : Bool) :=
  ((List.range 16).map (tally r)).foldr (fun a b =>
    (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)) (0,0,0)
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem chkfalse0 : tally false 0 = (120,120,0) := by decide +kernel
theorem chkfalse1 : tally false 1 = (120,120,0) := by decide +kernel
theorem chkfalse2 : tally false 2 = (120,120,0) := by decide +kernel
theorem chkfalse3 : tally false 3 = (120,120,0) := by decide +kernel
theorem chkfalse4 : tally false 4 = (120,120,0) := by decide +kernel
theorem chkfalse5 : tally false 5 = (120,120,0) := by decide +kernel
theorem chkfalse6 : tally false 6 = (120,120,0) := by decide +kernel
theorem chkfalse7 : tally false 7 = (120,118,2) := by decide +kernel
theorem chkfalse8 : tally false 8 = (120,120,0) := by decide +kernel
theorem chkfalse9 : tally false 9 = (120,120,0) := by decide +kernel
theorem chkfalse10 : tally false 10 = (120,120,0) := by decide +kernel
theorem chkfalse11 : tally false 11 = (120,118,2) := by decide +kernel
theorem chkfalse12 : tally false 12 = (120,120,0) := by decide +kernel
theorem chkfalse13 : tally false 13 = (120,118,2) := by decide +kernel
theorem chkfalse14 : tally false 14 = (120,118,2) := by decide +kernel
theorem chkfalse15 : tally false 15 = (120,120,0) := by decide +kernel
theorem primal : result false = (1920,1912,8) := by
  unfold result
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide]
  simp only [List.map_cons,List.map_nil,chkfalse0,chkfalse1,chkfalse2,chkfalse3,chkfalse4,chkfalse5,chkfalse6,chkfalse7,chkfalse8,chkfalse9,chkfalse10,chkfalse11,chkfalse12,chkfalse13,chkfalse14,chkfalse15]
  rfl
theorem chktrue0 : tally true 0 = (120,120,0) := by decide +kernel
theorem chktrue1 : tally true 1 = (120,120,0) := by decide +kernel
theorem chktrue2 : tally true 2 = (120,120,0) := by decide +kernel
theorem chktrue3 : tally true 3 = (120,120,0) := by decide +kernel
theorem chktrue4 : tally true 4 = (120,120,0) := by decide +kernel
theorem chktrue5 : tally true 5 = (120,118,2) := by decide +kernel
theorem chktrue6 : tally true 6 = (120,120,0) := by decide +kernel
theorem chktrue7 : tally true 7 = (120,120,0) := by decide +kernel
theorem chktrue8 : tally true 8 = (120,118,2) := by decide +kernel
theorem chktrue9 : tally true 9 = (120,120,0) := by decide +kernel
theorem chktrue10 : tally true 10 = (120,120,0) := by decide +kernel
theorem chktrue11 : tally true 11 = (120,118,2) := by decide +kernel
theorem chktrue12 : tally true 12 = (120,120,0) := by decide +kernel
theorem chktrue13 : tally true 13 = (120,120,0) := by decide +kernel
theorem chktrue14 : tally true 14 = (120,118,2) := by decide +kernel
theorem chktrue15 : tally true 15 = (120,120,0) := by decide +kernel
theorem dual : result true = (1920,1912,8) := by
  unfold result
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide]
  simp only [List.map_cons,List.map_nil,chktrue0,chktrue1,chktrue2,chktrue3,chktrue4,chktrue5,chktrue6,chktrue7,chktrue8,chktrue9,chktrue10,chktrue11,chktrue12,chktrue13,chktrue14,chktrue15]
  rfl
end Numbers
end PG
