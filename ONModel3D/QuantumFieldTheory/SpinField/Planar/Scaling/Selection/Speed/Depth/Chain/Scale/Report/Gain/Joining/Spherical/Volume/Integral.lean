module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Change
import Mathlib.MeasureTheory.Function.Jacobian

/-! Volume substitution on arbitrary measurable pieces avoiding the
opposite pole. The formulas retain the same chart and target set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation Filter MeasureTheory
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology

open Set
open scoped ENNReal

variable {z w : Space} {E : Set (Point 2)} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hE : MeasurableSet E) (h : E ⊆ openDomain z w)

include hz hw h in
private theorem change_within : ∀ x ∈ E,
    HasFDerivWithinAt (change z w) (fderiv ℝ (change z w) x) E x :=
  fun _ hx => (change_diff hz hw (h hx)).hasFDerivAt.hasFDerivWithinAt

include hz hw hE h

theorem lintegral_change (f : Point 2 → ℝ≥0∞) :
    (∫⁻ y in change z w '' E, f y) =
      ∫⁻ x in E, ENNReal.ofReal ((unit x / unit (change z w x))^3) * f (change z w x) := by
  refine (lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Point 2)) hE
    (change_within hz hw h) ((change_injOn hz hw).mono h) f).trans ?_
  refine setLIntegral_congr_fun hE fun x hx => ?_
  rw [change_jacobian hz hw (h hx)]

theorem integral_change (f : Point 2 → ℝ) :
    (∫ y in change z w '' E, f y) =
      ∫ x in E, (unit x / unit (change z w x))^3 * f (change z w x) := by
  refine (integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Point 2)) hE
    (change_within hz hw h) ((change_injOn hz hw).mono h) f).trans ?_
  refine setIntegral_congr_fun hE fun x hx => ?_
  rw [change_jacobian hz hw (h hx),smul_eq_mul]

theorem integrableOn_change (f : Point 2 → ℝ) :
    IntegrableOn f (change z w '' E) ↔
      IntegrableOn (fun x => (unit x / unit (change z w x))^3 * f (change z w x)) E := by
  refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure (Point 2)) hE
    (change_within hz hw h) ((change_injOn hz hw).mono h) f).trans ?_
  refine integrableOn_congr_fun (fun x hx => ?_) hE
  rw [change_jacobian hz hw (h hx),smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
