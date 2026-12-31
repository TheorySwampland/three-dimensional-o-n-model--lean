module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Scale
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A two-point scaling identity at a center determines the norm
of every directional derivative, hence the local volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point)
open Filter MeasureTheory
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology

theorem jacobian_of_distance {φ : Point 2 → Point 2} {x : Point 2} {g : Point 2 → ℝ}
    (hd : DifferentiableAt ℝ φ x) (hg : ContinuousAt g x) (hp : 0 < g x)
    (he : ∀ᶠ y in 𝓝 x, QFTInfra.Foundation.radius (φ y - φ x) = g y * QFTInfra.Foundation.radius (y-x)) :
    |(fderiv ℝ φ x).det| = (g x)^3 := by
  apply radius_det _ hp
  intro v
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hv : HasDerivAt (fun t : ℝ => φ (x+t • v)) (fderiv ℝ φ x v) 0 :=
    hd.hasFDerivAt.hasLineDerivAt v
  have hr : Tendsto (fun t : ℝ => t⁻¹ • (φ (x + t • v) - φ x))
      (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ φ x v)) := by
    simpa only [zero_add,zero_smul,add_zero] using hv.tendsto_slope_zero_right
  apply tendsto_nhds_unique ((continuous_radius.tendsto _).comp hr)
  refine ((hg.tendsto.comp ht).mul_const (QFTInfra.Foundation.radius v)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually he] with t ht' he'
  have ht₀ : 0 < t := ht'
  change g (x + t • v) * QFTInfra.Foundation.radius v = QFTInfra.Foundation.radius (t⁻¹ • (φ (x + t • v) - φ x))
  rw [radius_smul (inv_pos.mpr ht₀).le,he',add_sub_cancel_left,radius_smul ht₀.le,
    mul_left_comm (g (x+t • v)) t,inv_mul_cancel_left₀ ht₀.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
