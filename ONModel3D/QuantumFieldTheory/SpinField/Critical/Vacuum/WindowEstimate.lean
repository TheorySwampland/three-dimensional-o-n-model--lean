module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeRate

/-! Polynomial form of the fixed-spacing estimate at spacing δ/12.
The two squared factors contribute three and one inverse-distance
powers, respectively, before taking the square root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterVI MeasureTheory Filter
open scoped Topology

variable {k : ℕ} [NeZero k] {C D : ℝ} {z : OSIITimeGapSpace k}

theorem window_base_bound (hC : 1 ≤ C) (hD : 1 ≤ D) (hz : z ∈ osiiTimeRightHalfPlane k) :
    Real.sqrt (C * (1 + ((osiiTimeBoundaryDistance k z / 12)⁻¹)^3)) *
        (2 * Real.sqrt (2 * timeQ D z)) ≤
      Real.sqrt (69160*C*D) * 3^k * (1+‖z‖) * (1+(osiiTimeBoundaryDistance k z)⁻¹)^2 := by
  let δ := osiiTimeBoundaryDistance k z
  let A := 1 + ‖z‖
  let B := 1 + δ⁻¹
  have hδ : 0 < δ := gap_pos hz
  have hC' := zero_lt_one.trans_le hC
  have hD' := zero_lt_one.trans_le hD
  have hA : 1 ≤ A := le_add_of_nonneg_right (norm_nonneg _)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB' := zero_lt_one.trans_le hB
  have hQ := zero_lt_one.trans_le (timeQ_ge_one hD hz)
  have h₁ : C * (1 + ((δ/12)⁻¹)^3) ≤ 1729 * C * B^3 := by
    have h : 1 + ((δ/12)⁻¹)^3 ≤ 1729 * B^3 := by
      rw [inv_div,div_eq_mul_inv,mul_pow]
      have hr : δ⁻¹ ≤ B := le_add_of_nonneg_left zero_le_one
      linarith [pow_le_pow_left₀ (by positivity) hr 3,one_le_pow₀ hB (n := 3)]
    exact (mul_le_mul_of_nonneg_left h hC'.le).trans_eq (by ring)
  have h₂ : timeQ D z ≤ 5 * D * 3^k * A * B := timeQ_upper hD hz
  have hx : 3^k * A ≤ (3^k * A)^2 := by
    have h : 1 ≤ 3^k * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA
    nlinarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 1729 * C * B^3 * (2^2 * (2 * (5 * D * 3^k * A * B))) :=
      mul_le_mul h₁ (by gcongr) (by positivity) (by positivity)
    _ = 69160 * C * D * (3^k * A) * B^4 := by ring
    _ ≤ 69160 * C * D * (3^k * A)^2 * B^4 := by gcongr
    _ = (Real.sqrt (69160*C*D) * 3^k * A * B^2)^2 := by
      simp only [mul_pow,Real.sq_sqrt (show 0 ≤ 69160*C*D by positivity)]
      ring

theorem window_bound (hC : 1 ≤ C) (hD : 1 ≤ D) (hz : z ∈ osiiTimeRightHalfPlane k) :
    (Real.sqrt (C * (1 + ((osiiTimeBoundaryDistance k z / 12)⁻¹)^3)))^(k+1) *
      ((Real.sqrt (2 * timeQ D z))^(k+1) + 1) ≤
      3^(windowRate C D*k*k) * (1+‖z‖)^(k+1) * (1+(osiiTimeBoundaryDistance k z)⁻¹)^(2*(k+1)) := by
  let a := Real.sqrt (C * (1 + ((osiiTimeBoundaryDistance k z / 12)⁻¹)^3))
  let b := Real.sqrt (2 * timeQ D z)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 1 ≤ b := Real.one_le_sqrt.mpr (by linarith [timeQ_ge_one hD hz])
  have hpow : b^(k+1) + 1 ≤ (2*b)^(k+1) := by
    have hv : (2 : ℝ) ≤ 2^(k+1) := by
      rw [pow_succ]
      linarith [show (1 : ℝ) ≤ 2^k from one_le_pow₀ (by norm_num)]
    rw [mul_pow]
    exact (show b^(k+1) + 1 ≤ 2*b^(k+1) by linarith [one_le_pow₀ hb (n := k+1)]).trans
      (mul_le_mul_of_nonneg_right hv (by positivity))
  have hδ := gap_pos hz
  calc
    _ ≤ a^(k+1) * (2*b)^(k+1) := mul_le_mul_of_nonneg_left hpow (pow_nonneg ha _)
    _ = (a * (2*b))^(k+1) := (mul_pow _ _ _).symm
    _ ≤ (Real.sqrt (69160*C*D) * 3^k * (1+‖z‖) *
        (1+(osiiTimeBoundaryDistance k z)⁻¹)^2)^(k+1) :=
      pow_le_pow_left₀ (by positivity) (window_base_bound hC hD hz) _
    _ ≤ _ := by
      rw [mul_pow,mul_pow,← pow_mul]
      gcongr
      exact windowRate_bound C D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
