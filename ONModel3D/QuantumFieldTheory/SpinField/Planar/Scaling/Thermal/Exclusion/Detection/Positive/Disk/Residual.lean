module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Inverse

/-! A pointwise error estimate for reversal of a scalar reading
using any truncated comparison vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

theorem inverse_estimate {K δ x r u : ℝ} (hk : 0 ≤ K) (hd : 0 < δ)
    (hu : |u| ≤ K * |r|) (t : ℝ) :
    |x - inverse δ t * r| ≤ |x-u| + (K+δ⁻¹) * |r-t*x| + (K*δ) * |x| := by
  let g := inverse δ t
  let e := 1-g*t
  have he : |e| ≤ 1 ∧ |e| * |t| ≤ δ := inverse_residual hd t
  have h₁ : |e * (x-u)| ≤ |x-u| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) he.1
  have h₂ : |e * r| ≤ |r-t*x| + δ * |x| := by
    rw [show e*r = e*(r-t*x) + e*t*x by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) he.1
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right he.2 (abs_nonneg _)
  have h₃ : |e * u| ≤ K * (|r-t*x| + δ * |x|) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ?_
    rw [mul_left_comm,← abs_mul]
    exact mul_le_mul_of_nonneg_left h₂ hk
  have h₄ : |g * (r-t*x)| ≤ δ⁻¹ * |r-t*x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (inverse_bound hd _) (abs_nonneg _)
  rw [show x - inverse δ t * r = (e*(x-u) + e*u) - g*(r-t*x) by unfold e g; ring]
  refine (abs_sub ..).trans ?_
  exact (add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₃)) h₄).trans_eq (by ring)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
