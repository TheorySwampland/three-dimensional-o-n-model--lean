module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.FieldSimp

/-! A shell panel recorded in the unit of its covering cubes has
bounded physical precision on a box of bounded relative radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

open Critical MeasureTheory NonGaussian StatisticalMechanics
open NonGaussian.Threshold (boxSum_mono boxSum_pos boxSum_scale)

theorem precision {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 ≤ H)
    {r R C : ℕ} (hr : 0 < r) (hC : 1 ≤ C) (hR : R ≤ C*r) :
    H / boxSum ν r ≤ (H * (slidingConstant * (C:ℝ)^2)) / boxSum ν R := by
  have hs : r ≤ C*r := by simpa only [one_mul] using Nat.mul_le_mul_right r hC
  have hn : 0 < ((C*r:ℕ):ℝ)^2 := pow_pos (Nat.cast_pos.mpr (hr.trans_le hs)) 2
  have hunit : boxSum ν R ≤ (slidingConstant * (C:ℝ)^2) * boxSum ν r := calc
    _ ≤ boxSum ν (C*r) := boxSum_mono hν hR
    _ ≤ (slidingConstant * (boxSum ν r / (r:ℝ)^2)) * ((C*r:ℕ):ℝ)^2 :=
      (div_le_iff₀ hn).mp (boxSum_scale hν hr hs)
    _ = _ := by
      have h : (r:ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
      push_cast
      field_simp [h]
  apply (div_le_div_iff₀ (boxSum_pos hν r) (boxSum_pos hν R)).mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hunit hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
end
