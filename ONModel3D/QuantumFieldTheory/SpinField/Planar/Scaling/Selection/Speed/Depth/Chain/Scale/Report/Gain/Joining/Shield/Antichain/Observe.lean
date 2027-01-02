module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder.Measured

/-! The finite corrected reading of a cylinder is precisely the single-level stopped test in the actual physical valuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset Filter
open scoped Classical Topology
open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open Precision.Chart (valuation represents exposed pull)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B : Type} {m i j n N R : ℕ} {S : Finset Site}

variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {T : Tilt (Word B m)} {s : ℝ}
    {D : ↥(box R) → Type} [∀ y, NormedAddCommGroup (D y)] [∀ y, NormedSpace ℝ (D y)]
    (O : ContinuousMultilinearMap ℝ D ℝ)
    (J : Word B m → Law B) (U : ∀ y, Word B m → D y) (G : ∀ y, B → D y)

theorem observe (q : Law B) (h : ∀ z ∈ S, (i,z) ∈ (charts T R n).nodes)
    (hs : S ⊆ box N) (hz : T.zone ⊆ box R) (hv : box (Precision.window m N i) ⊆ box R)
    (hp : Positive T s)
    (hr : represents O J U (fun y => Precision.Chart.price T s y.val) G)
    (hu : ∀ w : ↥(box R) → Word B m, O (fun y => U y (w y)) = exposed T s (box R) w)
    (K : Rules B m) (g : (↥S → B) → ℝ) :
    Precision.Circuit.Cylinder.mean T s J (Precision.Circuit.Cylinder.read K (Precision.inside hs g) i) =
      valuation O G (central K (single_node h) (testAt h g)) / valuation O G (fun _ => 1) := by
  rw [central_fixed h q K g hs Experiment.Layout.regular_forest (interior_chart hz _) hv]
  exact Precision.Circuit.Cylinder.ratio J O U G hp hr hu hv _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
