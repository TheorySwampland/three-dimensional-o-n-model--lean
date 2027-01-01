module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Recursion
import Mathlib.Tactic.Tauto

/-! A branch keeps the side containing the new center. For deletion both fragments remain on that side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond

open Network Network.Flow Network.Flow.Room Finset
open QFTInfra.Foundation (radius)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical

variable {κ : Type} {F : Frame κ} {X : Finset Site} {u r A B : ℝ}
    {q s t : Flow.Sphere} {i j x : Item} {k l m n : ℕ}
    {w v : Flow.Family}
variable {g h : Gate F q}

abbrev Branch (F : Frame κ) := Option (Transfer.Pair F)

namespace Gate

def inside (g : Gate F q) (a : Transfer.Pair F) (w : Flow.Family) :=
  Flow.join (innerPart F.ratio.val g.ball w) ((F.ends.outer a.1).at F.ends.unit g.ball)

def outside (g : Gate F q) (a : Transfer.Pair F) (w : Flow.Family) :=
  Flow.join (outerPart F.ratio.val F.ratio.property g.ball w)
    ((F.ends.inner a.2).at F.ends.unit g.ball)

def follow (g : Gate F q) : Branch F → Flow.Family → Flow.Family
  | none, w => unmark F.ratio.val F.ratio.property g.ball w
  | some a, w => if g.enters then g.inside a w else g.outside a w

def shelf (g : Gate F q) (a : Transfer.Pair F) (w : Flow.Family) :=
  if g.enters then g.outside a w else g.inside a w

def accepts (g : Gate F q) : Branch F → Item → Prop
  | none, x => x ≠ g.item
  | some _, x => g.keeps x

def adds (g : Gate F q) : Branch F → Item → Prop
  | none, x => g.lower x ∨ g.upper x
  | some a, x =>
    if g.enters then g.lower x ∨ x ∈ nodes ((F.ends.outer a.1).at F.ends.unit g.ball)
    else g.upper x ∨ x ∈ nodes ((F.ends.inner a.2).at F.ends.unit g.ball)

def leaves (g : Gate F q) (a : Transfer.Pair F) (x : Item) : Prop :=
  if g.enters then g.upper x ∨ x ∈ nodes ((F.ends.inner a.2).at F.ends.unit g.ball)
  else g.lower x ∨ x ∈ nodes ((F.ends.outer a.1).at F.ends.unit g.ball)

theorem accepts_of_keeps (hx : g.keeps x) (b : Branch F) : g.accepts b x := by
  cases b
  · exact hx.1
  · exact hx

theorem aside_excludes (hx : g.setsAside x) (hy : g.keeps x) : False := hx.2 hy.2

variable (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) (hg : g.item ∈ nodes w)
include hf hw hg

theorem follow_mem (b : Branch F) :
    x ∈ nodes (g.follow b w) ↔ (x ∈ nodes w ∧ g.accepts b x) ∨ g.adds b x := by
  cases b with
  | none => exact removed hf hw hg
  | some a =>
    rw [follow,accepts,keeps,adds]
    by_cases he : g.enters
    · rw [ite_eq_left he,ite_eq_left he,inside,nodes_join,mem_union,inner_mem hf hw hg]
      tauto
    rw [ite_eq_right he,ite_eq_right he,outside,nodes_join,mem_union,outer_mem hf hw hg]
    tauto

theorem shelf_mem (a : Transfer.Pair F) :
    x ∈ nodes (g.shelf a w) ↔ (x ∈ nodes w ∧ g.setsAside x) ∨ g.leaves a x := by
  rw [shelf,setsAside,leaves]
  by_cases he : g.enters
  · rw [ite_eq_left he,ite_eq_left he,outside,nodes_join,mem_union,outer_mem hf hw hg]
    tauto
  rw [ite_eq_right he,ite_eq_right he,inside,nodes_join,mem_union,inner_mem hf hw hg]
  tauto

end Gate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
