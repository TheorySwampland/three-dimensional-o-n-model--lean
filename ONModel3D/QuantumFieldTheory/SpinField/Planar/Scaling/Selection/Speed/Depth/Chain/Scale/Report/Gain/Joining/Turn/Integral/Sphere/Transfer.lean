module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Clearance

/-! Carry an admissible shell from one diagram to another under a signed rigid symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere

open Network Network.Flow MeasureTheory
open QFTInfra.Foundation (Point radius)
open Joint.Density (covered cover_form ChargedAt)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {W : Flow.Family → ℝ}
    {o : F.Tables} {P : Type} [MeasurableSpace P] {d : ℕ}
    (E : F.Quantity o (Frame.Place d)) (he : E.weight = F.placed d)
    (σ : P → Flow.Family) (hσ : Measurable σ)
    (Z : Set (P × Point 2)) (hZ : MeasurableSet Z)
    (τ : P → Flow.Family) (hτ : Measurable τ)

local notation "price" => F.diagram.pull τ hτ

variable (σ' : P → Flow.Family) (hσ' : Measurable σ')
    (τ' : P → Flow.Family) (hτ' : Measurable τ')

local notation "charge" => F.diagram.pull τ' hτ'

open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic (populated)

theorem transfer {a b : P} (j : Fin d) (R : Rigid)
    (hw : (σ a).1 ≠ 0) (hn : (nodes (σ a)).image R.item = nodes (σ' b))
    (hr : Room.Region F T F.bound (σ a) (τ a) {y | (a,y) ∈ Z} 1)
    (hr' : Room.Region F T F.bound (σ' b) (τ' b) {y | (b,y) ∈ Z} 1)
    (hz : ∀ y, (a,y) ∈ Z ↔ (b,R.point y) ∈ Z)
    (hy : ∀ y, (a,y) ∈ Z → Room.Avoids F T (σ a) y)
    (hd : ∀ y, Room.Avoids F T (σ a) y →
      E.form W (σ a,F.around T.fine (σ a) y,j) =
        polarity R.turn.2 (σ a) * E.form W (σ' b,F.around T.fine (σ' b) (R.point y),j)) :
    (read E he σ hσ Z hZ τ hτ T.fine).form W (a,j) =
      polarity R.turn.2 (σ a) * (read E he σ' hσ' Z hZ τ' hτ' T.fine).form W (b,j) := by
  have hv := populated ((R.node_image _).trans hn) hw
  refine compare E he σ hσ Z hZ τ hτ σ' hσ' τ' hτ' j R.point _ R.transform_volume
    hw hv hr hr' hz (fun y => ?_) (fun y h => hd y (hy y h))
  rw [R.around F T.fine hn]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere
end
