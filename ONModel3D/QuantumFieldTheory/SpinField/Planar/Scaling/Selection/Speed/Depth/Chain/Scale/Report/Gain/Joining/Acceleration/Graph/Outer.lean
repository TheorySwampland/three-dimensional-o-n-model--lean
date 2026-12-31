module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Arm

/-! A remote plain word pairs with the entire inner table.
Concentric chains acting on an already marked tree process
its value as one input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

theorem outside (h : Fit F) (p : Slot.Placement F u) (hu : u < 1/2)
    (hw : ValidLocal F u w) (i : Fin F.ends.count) :
    Flow.reference K Δ k F.protect F.ratio.val (join (F.topWord i Frame.unit.2) w) =
      Mobius.Table.value K ((F.ends.outer i).product Δ F.ends.unit * table K Δ k F w) := by
  have ho := Book.top_remote h p i
  have hp := F.topWord_plain i Frame.unit.2
  have hj := ho.join h hu hw
  have he := evaluates (K := K) (Δ := Δ) (k := k) h hj
  rw [Tree.nodes_join] at he
  have hg := (ho.insert h hu hw).graft h.one F.ratio_ge he (evaluates h hw.1)
  have hc := (evaluates (K := K) (Δ := Δ) (k := k) h ho.legal).clear
    (Tree.plain_clear F.protect hp) (table K Δ k F w)
  rw [reference h hj,hg.unique hc h.one F.ratio_ge,plain h ho.legal hp]
  have hm : allLegs (fieldAt Δ) (F.topWord i Frame.unit.2) =
      (F.ends.outer i).product Δ F.ends.unit := Pattern.allLegs_unit _ _ _
  rw [hm]

theorem wrap (h : Fit F) (hu : u < 1/2) (hw : ValidLocal F u w) (n : ℕ) :
    table K Δ k F (Slot.arm F n w) =
      Mobius.Table.run K Δ k F.ratio.val 0 (Slot.scale F n).val n
        (table K Δ k F (Slot.shrinkBy (Slot.scale F (n+1)) w)) := by
  have hv := evaluates (K := K) (Δ := Δ) (k := k) h (Slot.legal_arm h hu hw n)
  have hi := evaluates (K := K) (Δ := Δ) (k := k) h (w := Slot.shrinkBy (Slot.scale F (n+1)) w)
    ((legal_scale _ _).mpr hw.1)
  rw [Slot.arm,Tree.nodes_join] at hv
  cases n with
  | zero =>
    rw [Tree.nodes_ring_zero,empty_union] at hv
    exact hv.unique hi h.one F.ratio_ge
  | succ n =>
    rw [Tree.nodes_ring_succ] at hv
    exact Tree.wrapped h.one F.ratio_ge (Book.enclosed h hu hw n) hi hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
