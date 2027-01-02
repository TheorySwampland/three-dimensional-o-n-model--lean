module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pane

/-! Both the source diagram and its outer template move in the physical frame. Repeated representatives give exactly the same reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}

structure Sides (M : Motor F T d o) (W : Flow.Family → ℝ) : Prop where
  moved : ∀ (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere},
    Room.Pane F true w q → Room.Pane F true v (R.sphere q) →
    (nodes w).image R.item = nodes v → ∀ i i' j,
    (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn) =
      nodes (F.topWord i' Frame.unit.2) →
    (M.side true i).form W ((w,q),j) = polarity R.turn.2 w *
      polarity R.turn.2 (F.topWord i Frame.unit.2) *
        (M.side true i').form W ((v,R.sphere q),j)
  same : ∀ {w : Flow.Family} {q : Flow.Sphere}, Room.Pane F true w q → ∀ i i' j,
    nodes (F.topWord i Frame.unit.2) = nodes (F.topWord i' Frame.unit.2) →
    (M.side true i).form W ((w,q),j) = (M.side true i').form W ((w,q),j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
