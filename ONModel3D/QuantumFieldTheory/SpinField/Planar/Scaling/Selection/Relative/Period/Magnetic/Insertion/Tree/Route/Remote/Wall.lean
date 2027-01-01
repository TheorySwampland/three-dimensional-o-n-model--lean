module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Remote.Cut
import Mathlib.Tactic.Linarith

/-! Deleting the sphere and closing either half strictly decreases the number of remaining marks. The half containing the unit ball is still an exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Remote

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (Clear Surround nodes mem_nodes nodes_join)
open Network.Flow.Room (Ratio Fragment triangle of_fit)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {O Y : Flow.Family} {u : ℝ}
    {g : Flow.Sphere} {n : ℕ} {a : Fin O.1}


open Network.Flow.Room (upper_template lower_template)

variable (hc : Room.Cut F.protect F.ratio.val O g n a)

include hc

theorem count_drop :
    count (unmark F.ratio.val F.ratio.property g O).2 < count O.2 := by
  rw [unmark,count_join]
  exact Nat.lt_of_succ_le hc.count.le

theorem count_left (i : Fin F.ends.count) :
    count (join (innerPart F.ratio.val g O) ((F.ends.outer i).at F.ends.unit g)).2 < count O.2 := by
  rw [count_join,Pattern.count_at,add_zero]
  exact lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_le hc.count.le)

theorem count_right (i : Fin F.ends.count) :
    count (join (outerPart F.ratio.val F.ratio.property g O) ((F.ends.inner i).at F.ends.unit g)).2 <
      count O.2 := by
  rw [count_join,Pattern.count_at,add_zero]
  exact lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_le hc.count.le)

variable (ho : Mark.Book.Remote F O) (hf : Fit F) (hp : Slot.Placement F (1/3))

include ho hf hp

theorem left (hh : hit 0 g = true) (i : Fin F.ends.count) :
    Mark.Book.Remote F (join (innerPart F.ratio.val g O) ((F.ends.outer i).at F.ends.unit g)) := by
  have ht := hc.proper_left ho.tuned hf hp i
  have hs := surrounds hc ((hit_iff hc ho).mp hh)
  refine ⟨ht.legal,ht.tuned,fun j => ?_⟩
  cases j using Fin.addCases with
  | left j =>
    obtain ⟨l,_,_,hl,_⟩ := hc.left j
    simpa only [join,Fin.append_left] using inherit_clear hc.ratio hl (ho.clear l)
  | right j =>
    simp only [join,Fin.append_right]
    left
    let z := ((F.ends.outer i).at F.ends.unit g).2 j
    have hz : 7/4*g.2.val + F.protect*z.last F.ratio.val < radius (z.center-g.1) :=
      (upper_template hf g i j).1
    have hu := triangle z.center 0 g.1
    rw [sub_zero,radius_flip 0,sub_zero] at hu
    have hr : 0 < g.2.val := g.2.property
    change 1 + F.protect*z.last F.ratio.val < radius z.center
    linarith only [hu,hs,hr,hz]

theorem right (hh : hit 0 g = false) (i : Fin F.ends.count) :
    Mark.Book.Remote F (join (outerPart F.ratio.val F.ratio.property g O)
      ((F.ends.inner i).at F.ends.unit g)) := by
  have ht := hc.proper_right ho.tuned hf hp i
  have hs := far hc ((ho.clear a).resolve_right
    (fun h => Bool.false_ne_true (hh.symm.trans ((hit_iff hc ho).mpr h))))
  refine ⟨ht.legal,ht.tuned,fun j => ?_⟩
  cases j using Fin.addCases with
  | left j =>
    obtain ⟨l,_,_,hl,_⟩ := hc.right j
    simpa only [join,Fin.append_left] using inherit_clear hc.ratio hl (ho.clear l)
  | right j =>
    simp only [join,Fin.append_right]
    left
    let z := ((F.ends.inner i).at F.ends.unit g).2 j
    have hz : radius (z.center-g.1) + F.protect*z.last F.ratio.val < 3/4*g.2.val :=
      lower_template hf g i j
    have hu := triangle g.1 z.center 0
    rw [sub_zero,sub_zero,radius_flip g.1 z.center] at hu
    have hr : 0 < g.2.val := g.2.property
    change 1 + F.protect*z.last F.ratio.val < radius z.center
    linarith only [hu,hs,hr,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Remote
end
