module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Point

/-! In the integral of the comparison the entire leading conformal factor becomes the surface measure. Only one radial tail remains in a chart of arbitrary diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (center dist_center balls unitVolume unitVolume_pos)
variable {x : ι → Point 2} {t : ι → ℝ} {y : Point 2} {R : ℝ}

theorem jac_measurable : Measurable jac :=
  (unit_smooth.continuous.measurable.pow_const 3).ennreal_ofReal

theorem surface_integral (hz : ‖z‖ = 1) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, jac y * f (chart z y)) = ∫⁻ y, f y ∂area := by
  rw [area,surface_eq north_norm hz,surface,lintegral_map hf (chart_continuous z).measurable]
  exact (lintegral_withDensity_eq_lintegral_mul _ jac_measurable
    (hf.comp (chart_continuous z).measurable)).symm

theorem integral_bound [Nonempty ι] (hz : ‖z‖ = 1)
    (ha : ∀ i, 0 < a i) (ht : ∀ i, a i ≤ unit (x i) * t i)
    (hR : 0 < R) (hD : 0 ≤ D) :
    ENNReal.ofReal (3 * Network.Volume.omega x t D) ≤
      ENNReal.ofReal (8^3) * ENNReal.ofReal
        ((R^3)⁻¹ * area.real univ + 3*total (chart z ∘ x) a R) +
      ENNReal.ofReal (4^3) * ENNReal.ofReal
        (3*(unitVolume*Real.log ((4*D+2)/2)) + unitVolume) := by
  have he : ∀ i, 0 < t i := fun i =>
    pos_of_mul_pos_right ((ha i).trans_le (ht i)) (unit_pos _).le
  let f := potential (chart z ∘ x) a R
  have hf : Measurable f := potential_measurable ..
  have hm : Measurable fun y => jac y * f (chart z y) :=
    jac_measurable.mul (hf.comp (chart_continuous z).measurable)
  refine (plane_bound he x D).trans ((lintegral_mono (pointwise z ha ht hR D)).trans ?_)
  rw [lintegral_add_left (hm.const_mul _) _,lintegral_const_mul _ hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,surface_integral hz hf]
  exact add_le_add (mul_le_mul_right (reach_bound ha _ hR) _)
    (mul_le_mul_right (tail_bound (by linarith only [hD])) _)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
