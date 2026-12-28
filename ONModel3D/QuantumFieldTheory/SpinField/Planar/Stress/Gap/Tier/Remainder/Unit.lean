module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Ward

/-! # The scalar components of the radial unit vector -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

variable {z : Space}

theorem normal_length (hz : z ≠ 0) : ‖normal z‖ = 1 := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem normal_unit (hz : ‖z‖ = 1) : normal z = z := by simp [normal,hz]

theorem normal_scale (hz : ‖z‖ = 1) {t : ℝ} (ht : 0 < t) : normal (t • z) = z := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hz,mul_one,smul_smul,
    inv_mul_cancel₀ ht.ne',one_smul]

theorem normal_neg (z : Space) : normal (-z) = -normal z := by simp [normal]

private theorem inverse_norm (z : Space) : radial (-1/2) z = ‖z‖⁻¹ := by
  rw [radial, show (2:ℝ) * (-1/2) = -1 by norm_num,Real.rpow_neg_one]

theorem component (i : Fin 3) :
    (fun z => normal z i) = fun z => radial (-1/2) z * (EuclideanSpace.proj i : Space →L[ℝ] ℝ) z := by
  funext z
  rw [inverse_norm]
  rfl

theorem component_analytic (hz : z ≠ 0) (i : Fin 3) : AnalyticAt ℝ (fun w => normal w i) z := by
  rw [component]
  exact (radial_analytic _ hz).mul (ContinuousLinearMap.analyticAt _ _)

theorem component_deriv (hz : z ≠ 0) (i : Fin 3) (u : Space) :
    fderiv ℝ (fun w => normal w i) z u =
      ‖z‖⁻¹ * (u i - ⟪normal z,u⟫_ℝ * normal z i) := by
  let p : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [component, fderiv_fun_mul (radial_analytic _ hz).differentiableAt p.differentiableAt,
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    p.hasFDerivAt.fderiv, radial_deriv _ hz,inverse_norm]
  change ‖z‖⁻¹ * u i + z i * _ = _
  rw [normal, PiLp.smul_apply, smul_eq_mul]
  ring

end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
