module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Survival
import Mathlib.Tactic.Tauto

/-! Describe both fragments of a marked item by membership. This description treats concentric chains without identifying them. -/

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

namespace Gate

def lower (g : Gate F q) (x : Item) : Prop :=
  (g.ball,g.item) ∈ lowSet ∧ lowItem F.ratio.val g.ball g.item = x

def upper (g : Gate F q) (x : Item) : Prop :=
  (g.ball,g.item) ∈ highSet F.ratio.val ∧
    highItem F.ratio.val F.ratio.property g.ball g.item = x

theorem lower_fragment (hf : Fit F) (hx : g.lower x) :
    Fragment F.protect F.ratio.val x g.item := by
  obtain ⟨hm,rfl⟩ := hx
  exact (g.mark.low (of_fit hf) hm).1

theorem upper_fragment (hf : Fit F) (hx : g.upper x) :
    Fragment F.protect F.ratio.val x g.item := by
  obtain ⟨hm,rfl⟩ := hx
  exact (g.mark.high (of_fit hf) hm).1

variable (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) (hg : g.item ∈ nodes w)
include hf hw hg

theorem inner_mem :
    x ∈ nodes (innerPart F.ratio.val g.ball w) ↔
    (x ∈ nodes w ∧ x ≠ g.item ∧ Within F.protect F.ratio.val x g.item) ∨ g.lower x := by
  obtain ⟨a,hc,ha⟩ := Gate.cut hf hw hg
  rw [mem_nodes,hc.iff_left,ha]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨mem_nodes.mpr ⟨b,rfl⟩,?_,hb⟩
    intro he
    rw [he] at hb
    exact within_excludes (of_fit hf) hb hb
  rintro ⟨hx,_,hb⟩
  obtain ⟨b,rfl⟩ := mem_nodes.mp hx
  exact ⟨b,hb,rfl⟩

theorem outer_mem :
    x ∈ nodes (outerPart F.ratio.val F.ratio.property g.ball w) ↔
    (x ∈ nodes w ∧ x ≠ g.item ∧ ¬Within F.protect F.ratio.val x g.item) ∨ g.upper x := by
  obtain ⟨a,hc,ha⟩ := Gate.cut hf hw hg
  rw [mem_nodes,hc.iff_right,ha]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨b,hba,hb,rfl⟩
    exact ⟨mem_nodes.mpr ⟨b,rfl⟩,
      fun e => hba (Network.Flow.Mark.Tree.injective hf.one F.ratio_ge hw (e.trans ha.symm)),hb⟩
  rintro ⟨hx,hne,hb⟩
  obtain ⟨b,rfl⟩ := mem_nodes.mp hx
  exact ⟨b,fun e => hne ((congrArg w.2 e).trans ha),hb,rfl⟩

theorem removed :
    x ∈ nodes (unmark F.ratio.val F.ratio.property g.ball w) ↔
      (x ∈ nodes w ∧ x ≠ g.item) ∨ g.lower x ∨ g.upper x := by
  rw [unmark,nodes_join,mem_union,inner_mem hf hw hg,outer_mem hf hw hg]
  tauto

end Gate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
