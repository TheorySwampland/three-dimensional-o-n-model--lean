module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Domain

/-! A rigid reparametrization preserves the entire Lebesgue integral on physical three-dimensional points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open MeasureTheory

theorem transform_volume (f : Point 2 → ℝ) :
    (∫ z, f (R.point z)) = ∫ z, f z := by
  have ht (g : Point 2 → ℝ) :
      (∫ y : Network.Volume.Space, g (WithLp.ofLp y)) = ∫ z, g z :=
    (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Point 2)).symm.measurableEmbedding g
  rw [← ht]
  have h := (Cube.spin R.turn.1).measurePreserving.integral_comp
    (Cube.spin R.turn.1).toHomeomorph.measurableEmbedding
      (fun y => f (WithLp.ofLp y + R.offset))
  exact h.trans ((ht (fun z => f (z+R.offset))).trans
    (integral_add_right_eq_self f R.offset))

theorem measured (f g : Point 2 → ℝ) (c : ℝ)
    (he : ∀ z, f z = c * g (R.point z)) :
    (∫ z, f z) = c * ∫ z, g z := by
  rw [funext he,integral_const_mul,R.transform_volume]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
