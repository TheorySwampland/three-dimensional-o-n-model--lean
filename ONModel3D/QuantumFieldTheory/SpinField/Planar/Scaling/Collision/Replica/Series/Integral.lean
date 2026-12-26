module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Expand one interaction block under any continuous angular weight.
The underlying space may contain additional independent layers.
Absolute summability uses both orientations at the absolute dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory StatisticalMechanics.PhaseDiagram
open XY.Current (monomial)
open Collision.Group (Counts)

variable {I X : Type} [Fintype I] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] (v : I → ℝ)
    {F : X → ℝ} {z : X → I → Circle} {c : X → Circle}

theorem hasSum_integral_mix (hF : Continuous F) (hz : Continuous z) (hc : Continuous c) :
    HasSum (fun m : Counts I => Group.rate v m *
      ∫ x, XY.re (c x * (monomial XY.evaluation m.1 / monomial XY.evaluation m.2) (z x)) *
        F x ∂ρ)
      (∫ x, XY.re (c x) * Real.exp (∑ i, v i * (2 * XY.re (z x i))) * F x ∂ρ) := by
  classical
  let M (m : Counts I) := monomial XY.evaluation m.1 / monomial XY.evaluation m.2
  let T (m : Counts I) (x : X) := Group.rate v m * XY.re (c x * M m (z x)) * F x
  have ht (m) : Continuous (T m) :=
    (continuous_const.mul (XY.continuous_re.comp (hc.mul ((map_continuous (M m)).comp hz)))).mul hF
  have hi : HasSum (fun m => ∫ x, T m x ∂ρ)
      (∫ x, XY.re (c x) * Real.exp (∑ i, v i * (2 * XY.re (z x i))) * F x ∂ρ) := by
    refine hasSum_integral_of_dominated_convergence
      (fun m x => |Group.rate v m| * ‖F x‖) (fun m => (ht m).aestronglyMeasurable)
      (fun m => .of_forall fun x => ?_)
      (.of_forall fun x => (Group.summable_rate v).abs.mul_right _) ?_
      (.of_forall fun x => (hasSum_angle v (z x) (c x)).mul_right (F x))
    · simp only [T,norm_mul,Real.norm_eq_abs]
      have h (u : Circle) : |XY.re u| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (h _)) (abs_nonneg _)
    · simp only [tsum_mul_right]
      exact (continuous_const.mul hF.norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine hi.congr_fun fun m => ?_
  simp only [T,M,mul_assoc,integral_const_mul]

theorem integral_mix (hF : Continuous F) (hz : Continuous z) (hc : Continuous c) :
    (∫ x, XY.re (c x) * Real.exp (∑ i, v i * (2 * XY.re (z x i))) * F x ∂ρ) =
      Group.mix v (fun a b =>
        ∫ x, XY.re (c x * (monomial XY.evaluation a / monomial XY.evaluation b) (z x)) *
          F x ∂ρ) :=
  (hasSum_integral_mix ρ v hF hz hc).tsum_eq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
