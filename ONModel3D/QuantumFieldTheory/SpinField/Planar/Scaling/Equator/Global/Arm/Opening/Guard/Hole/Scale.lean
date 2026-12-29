module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp

/-! # Leaving a large cube is rare at every pair of nearby sites -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole

open StatisticalMechanics
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (axial boxDensity boxSum_pos boxSum_mono)
open Critical (pointDecayConstant pointDecayConstant_pos slidingConstant slidingConstant_pos)

variable {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem near_lower (hμ : IsFreeBoundaryState betaChi μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, 1 ≤ r → ∀ d ∈ box (2*r),
      boxSum μ r ≤ K * (r:ℝ)^3 * twoPoint μ d := by
  obtain ⟨α,C,h⟩ := Window.Ramp.Budget.Plan.Scale.growth_of_contact hμ Current.bounded_twist
    (Current.Twist.contact_bounds hμ)
  have hC := zero_lt_one.trans_le h.constant
  refine ⟨216 * C,by positivity,fun r hr d hd => ?_⟩
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h₁ := (h.density (3*(2*r)) (by omega)).2
  have h₂ : axial μ (3*(2*r)) ≤ twoPoint μ d :=
    NonGaussian.Charge.twoPoint_axis_le hμ (NonGaussian.Charge.Cube.l1_le hd)
  have h₃ := boxSum_mono hμ (show r ≤ 3*(2*r) by omega)
  unfold boxDensity at h₁
  rw [div_le_iff₀ (by positivity)] at h₁
  push_cast at h₁
  calc
    boxSum μ r ≤ boxSum μ (3*(2*r)) := h₃
    _ ≤ C * axial μ (3*(2*r)) * (3*(2*(r:ℝ)))^3 := h₁
    _ ≤ C * twoPoint μ d * (3*(2*(r:ℝ)))^3 := by gcongr
    _ = _ := by ring

theorem leave (hμ : IsFreeBoundaryState betaChi μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ r : ℕ, 1 ≤ r → ∀ d ∈ box (2*r),
      12 * axial μ (N*r) ≤ δ * twoPoint μ d := by
  obtain ⟨K,hK,h⟩ := near_lower hμ
  have hp := pointDecayConstant_pos
  have hs := slidingConstant_pos
  obtain ⟨N,hN⟩ := exists_nat_ge (12 * (pointDecayConstant * slidingConstant * K) / δ)
  have hN' : 12 * (pointDecayConstant * slidingConstant * K) ≤ δ * ((N:ℝ)+2) := by
    rw [div_le_iff₀ hδ] at hN
    linarith only [hN,hδ]
  refine ⟨N+2,by omega,fun r hr d hd => ?_⟩
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hg : 0 ≤ twoPoint μ d := (NonGaussian.Threshold.twoPoint_pos hμ d).le
  have h₁ := Planar.Recovery.Separation.axial_scale hμ (show 0 < N+2 by omega) hr
  push_cast at h₁
  calc
    12 * axial μ ((N+2)*r) ≤ 12 * (pointDecayConstant * slidingConstant * boxSum μ r /
        (((N:ℝ)+2) * (r:ℝ)^3)) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
    _ ≤ 12 * (pointDecayConstant * slidingConstant * (K * (r:ℝ)^3 * twoPoint μ d) /
        (((N:ℝ)+2) * (r:ℝ)^3)) := by
      have := h r hr d hd
      gcongr
    _ = 12 * (pointDecayConstant * slidingConstant * K) / ((N:ℝ)+2) * twoPoint μ d := by
      field_simp
    _ ≤ δ * twoPoint μ d :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hN') hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole
