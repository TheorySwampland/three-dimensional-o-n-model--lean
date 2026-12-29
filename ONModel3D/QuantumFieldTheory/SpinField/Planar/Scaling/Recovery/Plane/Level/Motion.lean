module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Motion

/-! Move a bounded magnetic cylinder pointwise by translating its finitely many scalar Schwartz coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Level

open Critical Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Scaling.Selection.Letter.Packet.Field
open Strong.Exterior (Cylinder)
open Annulus (move)
open scoped Topology

variable {μ : FieldLaw 2} {x : ℕ → Point 2}

theorem cylinder_motion (μ : FieldLaw 2) {Y : Field 2 → ℝ}
    (hY : Cylinder Set.univ Y) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (Y (move (x n) ω) - Y ω)^2 ∂μ.toMeasure)
      atTop (𝓝 0) := by
  refine hY.converges (fun n => Annulus.measurable_move (x n)) measurable_id (fun f => ?_)
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (ae_of_all _ fun ω => ?_)
  · exact ((continuous_eval_const f).measurable.comp (Annulus.measurable_move (x n))).aestronglyMeasurable
  have he : Tendsto (fun i => move (x i) ω) atTop (𝓝 (move 0 ω)) :=
    (Scaling.Thermal.Heated.Exterior.Joint.continuous_transport.tendsto (0,ω)).comp
      (hx.prodMk_nhds tendsto_const_nhds)
  rw [Annulus.move_zero] at he
  exact (continuous_eval_const f).continuousAt.tendsto.comp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Level
end
