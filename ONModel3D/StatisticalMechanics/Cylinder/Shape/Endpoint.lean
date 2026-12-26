module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Radial
import Mathlib.Tactic

/-! First absolute moments of the squared torus magnetization control logarithmic tilts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [Fintype T]

variable {m : ℝ}

def radialError (ν : Measure (PeriodicConfig N T)) (m : ℝ) :=
  ∫ σ, |‖torusMean σ‖^2 - m^2| ∂ν

theorem radial_test (ν : Measure (PeriodicConfig N T)) [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Continuous f) (hn : (∫ σ, f ‖torusMean σ‖ ∂ν) = 1)
    {a b : ℝ} (ha : ∀ x : ℝ, 0 ≤ x → a + 1 ≤ f x + b * |x^2 - m^2|) :
    a ≤ b * radialError ν m := by
  have hc := (continuous_torusMean N T).norm
  have hi : Integrable (fun σ => f ‖torusMean σ‖) ν :=
    FixedCenter.Large.Charge.integrable_of_continuous _ (hf.comp hc)
  have hj : Integrable (fun σ => |‖torusMean σ‖^2 - m^2|) ν :=
    FixedCenter.Large.Charge.integrable_of_continuous _ (((hc.pow 2).sub continuous_const).abs)
  have h := integral_mono (integrable_const (a + 1)) (hi.fun_add (hj.const_mul b))
    (fun σ => ha _ (norm_nonneg _))
  rw [integral_const, probReal_univ, one_smul, integral_add hi (hj.const_mul _), hn,
    integral_const_mul] at h
  unfold radialError
  linarith only [h]

theorem radial_difference (hm : 0 < m) (H : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |H * x - H * m| ≤ |H| / m * |x^2 - m^2| := by
  rw [← mul_sub, abs_mul, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hm.le),
    ← mul_assoc, div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀ hm).mpr ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (abs_nonneg _)

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ x/y - 1 := by
  rw [← Real.log_div hx.ne' hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
