module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Jacobian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Change

/-! The two chord distance formulas determine the volume factor
throughout the common chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point)
open Filter MeasureTheory
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology

variable {z w : Space} {x y : Point 2}

theorem change_radius (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hx : x ∈ openDomain z w) (hy : y ∈ openDomain z w) :
    QFTInfra.Foundation.radius (change z w y - change z w x) =
      Real.sqrt (unit y * unit x) / Real.sqrt (unit (change z w y) * unit (change z w x)) *
        QFTInfra.Foundation.radius (y-x) := by
  have hp := Real.sqrt_pos.2 (mul_pos (unit_pos (change z w y)) (unit_pos (change z w x)))
  rw [div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm,← chart_dist w,chart_change hz hw hy,
    chart_change hz hw hx,chart_dist]

theorem change_jacobian (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hx : x ∈ openDomain z w) :
    |(fderiv ℝ (change z w) x).det| = (unit x / unit (change z w x))^3 := by
  let g := fun y => Real.sqrt (unit y * unit x) /
    Real.sqrt (unit (change z w y) * unit (change z w x))
  have hg : g x = unit x / unit (change z w x) := by
    unfold g
    rw [Real.sqrt_mul_self (unit_pos _).le,Real.sqrt_mul_self (unit_pos _).le]
  have hφ := change_diff hz hw hx
  have h₁ : ContinuousAt g x := by
    have h₂ : ContinuousAt (unit ∘ change z w) x :=
      unit_smooth.continuous.continuousAt.comp hφ.continuousAt
    exact (unit_smooth.continuous.continuousAt.mul continuousAt_const).sqrt.div
      (h₂.mul continuousAt_const).sqrt
      (Real.sqrt_pos.2 (mul_pos (unit_pos _) (unit_pos _))).ne'
  rw [← hg]
  refine jacobian_of_distance hφ h₁ (by rw [hg]; exact div_pos (unit_pos _) (unit_pos _)) ?_
  filter_upwards [(domain_open z w).mem_nhds hx] with y hy using change_radius hz hw hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
